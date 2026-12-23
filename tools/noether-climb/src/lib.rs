//! `noether-climb` — a safe, zero-dependency, fuel-budgeted, snapshot-resumable
//! sandbox VM modeled directly on the invariants of `openai/jillclimb` and `willclimb`:
//!
//! - `#![forbid(unsafe_code)]`
//! - `#![no_std]` core (using `alloc` only) — zero ambient I/O, clocks, or RNG
//! - Separate execution fuel and live memory budgets
//! - Pausable/resumable execution without replaying completed work
//! - Versioned binary snapshots preserving full state AND spent fuel with integrity checksum
//! - Designed to host untrusted AI-generated math/search kernels before `noether-verify`
//!   independently checks their emitted certificates.

#![forbid(unsafe_code)]
#![no_std]

extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;

/// Snapshot wire-format magic and version.
pub const SNAPSHOT_MAGIC: [u8; 8] = *b"NCLIMB01";
pub const SNAPSHOT_VERSION: u32 = 1;

/// Bytecode instructions for deterministic, sandboxed integer/math search kernels.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    /// Push a signed 64-bit constant.
    Push(i64),
    /// Pop top of stack.
    Pop,
    /// Duplicate top of stack.
    Dup,
    /// Swap top two stack elements.
    Swap,
    /// Load local slot onto stack.
    Load(u16),
    /// Pop value into local slot.
    Store(u16),
    /// Checked wrapping/trapping arithmetic.
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    /// Comparisons (push 1 for true, 0 for false).
    Eq,
    Lt,
    Le,
    Gt,
    /// Unconditional jump to instruction index.
    Jump(u32),
    /// Pop condition; jump if non-zero.
    JumpIf(u32),
    /// Pop condition; jump if zero.
    JumpIfZero(u32),
    /// Record top of stack (without popping) into host-visible output log.
    Emit,
    /// Halt normally with top of stack (or 0 if empty) as return value.
    Halt,
}

/// Separate execution fuel and live memory budgets (mirrors jillclimb/willclimb).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Budgets {
    pub fuel_limit: u64,
    pub max_stack: usize,
    pub max_locals: usize,
    pub max_emits: usize,
    pub max_memory_bytes: usize,
}

impl Default for Budgets {
    fn default() -> Self {
        Self {
            fuel_limit: 10_000,
            max_stack: 1024,
            max_locals: 256,
            max_emits: 4096,
            max_memory_bytes: 1 << 20, // 1 MiB
        }
    }
}

/// Outcome of a bounded execution slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StepOutcome {
    /// Program hit `Op::Halt`.
    Completed(i64),
    /// Fuel budget exhausted; state and `fuel_spent` are preserved so the host can
    /// inspect partial progress, snapshot, grant more fuel, and resume without replay.
    PausedFuel { fuel_spent: u64 },
    /// Memory budget exceeded.
    OutOfMemory,
    /// Safe deterministic trap (no Rust panic).
    Trapped(TrapKind),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TrapKind {
    StackUnderflow,
    StackOverflow,
    InvalidLocal,
    InvalidJumpTarget,
    DivisionByZero,
    IntegerOverflow,
    EmitLimitExceeded,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SnapshotError {
    TooShort,
    BadMagic,
    UnsupportedVersion(u32),
    BadChecksum,
    Truncated,
}

/// Full execution state of a sandboxed `noether-climb` instance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Machine {
    pc: usize,
    stack: Vec<i64>,
    locals: Vec<i64>,
    emits: Vec<i64>,
    fuel_spent: u64,
    halted: bool,
    result: i64,
}

impl Machine {
    pub fn new(num_locals: usize) -> Self {
        Self {
            pc: 0,
            stack: Vec::new(),
            locals: vec![0; num_locals],
            emits: Vec::new(),
            fuel_spent: 0,
            halted: false,
            result: 0,
        }
    }

    pub fn pc(&self) -> usize {
        self.pc
    }

    pub fn fuel_spent(&self) -> u64 {
        self.fuel_spent
    }

    pub fn emits(&self) -> &[i64] {
        &self.emits
    }

    pub fn live_memory_bytes(&self) -> usize {
        (self.stack.len() + self.locals.len() + self.emits.len()) * core::mem::size_of::<i64>()
    }

    pub fn set_local(&mut self, idx: usize, val: i64) -> bool {
        if let Some(slot) = self.locals.get_mut(idx) {
            *slot = val;
            true
        } else {
            false
        }
    }

    pub fn get_local(&self, idx: usize) -> Option<i64> {
        self.locals.get(idx).copied()
    }

    /// Execute `program` until `Halt`, `PausedFuel`, `OutOfMemory`, or `Trapped`.
    /// Never panics on untrusted bytecode or hostile inputs.
    pub fn run(&mut self, program: &[Op], budgets: Budgets) -> StepOutcome {
        if self.halted {
            return StepOutcome::Completed(self.result);
        }
        if self.locals.len() > budgets.max_locals
            || self.live_memory_bytes() > budgets.max_memory_bytes
        {
            return StepOutcome::OutOfMemory;
        }
        loop {
            if self.fuel_spent >= budgets.fuel_limit {
                return StepOutcome::PausedFuel {
                    fuel_spent: self.fuel_spent,
                };
            }
            let Some(&op) = program.get(self.pc) else {
                self.halted = true;
                self.result = self.stack.last().copied().unwrap_or(0);
                return StepOutcome::Completed(self.result);
            };
            self.fuel_spent = self.fuel_spent.saturating_add(1);
            self.pc += 1;

            match op {
                Op::Push(v) => {
                    if self.stack.len() >= budgets.max_stack {
                        return StepOutcome::Trapped(TrapKind::StackOverflow);
                    }
                    self.stack.push(v);
                }
                Op::Pop => {
                    if self.stack.pop().is_none() {
                        return StepOutcome::Trapped(TrapKind::StackUnderflow);
                    }
                }
                Op::Dup => {
                    let Some(&v) = self.stack.last() else {
                        return StepOutcome::Trapped(TrapKind::StackUnderflow);
                    };
                    if self.stack.len() >= budgets.max_stack {
                        return StepOutcome::Trapped(TrapKind::StackOverflow);
                    }
                    self.stack.push(v);
                }
                Op::Swap => {
                    let len = self.stack.len();
                    if len < 2 {
                        return StepOutcome::Trapped(TrapKind::StackUnderflow);
                    }
                    self.stack.swap(len - 1, len - 2);
                }
                Op::Load(idx) => {
                    let Some(&v) = self.locals.get(idx as usize) else {
                        return StepOutcome::Trapped(TrapKind::InvalidLocal);
                    };
                    if self.stack.len() >= budgets.max_stack {
                        return StepOutcome::Trapped(TrapKind::StackOverflow);
                    }
                    self.stack.push(v);
                }
                Op::Store(idx) => {
                    let Some(v) = self.stack.pop() else {
                        return StepOutcome::Trapped(TrapKind::StackUnderflow);
                    };
                    let Some(slot) = self.locals.get_mut(idx as usize) else {
                        return StepOutcome::Trapped(TrapKind::InvalidLocal);
                    };
                    *slot = v;
                }
                Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod | Op::Eq | Op::Lt | Op::Le | Op::Gt => {
                    let (Some(b), Some(a)) = (self.stack.pop(), self.stack.pop()) else {
                        return StepOutcome::Trapped(TrapKind::StackUnderflow);
                    };
                    let v = match op {
                        Op::Add => match a.checked_add(b) {
                            Some(x) => x,
                            None => return StepOutcome::Trapped(TrapKind::IntegerOverflow),
                        },
                        Op::Sub => match a.checked_sub(b) {
                            Some(x) => x,
                            None => return StepOutcome::Trapped(TrapKind::IntegerOverflow),
                        },
                        Op::Mul => match a.checked_mul(b) {
                            Some(x) => x,
                            None => return StepOutcome::Trapped(TrapKind::IntegerOverflow),
                        },
                        Op::Div => {
                            if b == 0 {
                                return StepOutcome::Trapped(TrapKind::DivisionByZero);
                            }
                            match a.checked_div(b) {
                                Some(x) => x,
                                None => return StepOutcome::Trapped(TrapKind::IntegerOverflow),
                            }
                        }
                        Op::Mod => {
                            if b == 0 {
                                return StepOutcome::Trapped(TrapKind::DivisionByZero);
                            }
                            match a.checked_rem(b) {
                                Some(x) => x,
                                None => return StepOutcome::Trapped(TrapKind::IntegerOverflow),
                            }
                        }
                        Op::Eq => i64::from(a == b),
                        Op::Lt => i64::from(a < b),
                        Op::Le => i64::from(a <= b),
                        Op::Gt => i64::from(a > b),
                        _ => unreachable!(),
                    };
                    self.stack.push(v);
                }
                Op::Jump(target) => {
                    let t = target as usize;
                    if t > program.len() {
                        return StepOutcome::Trapped(TrapKind::InvalidJumpTarget);
                    }
                    self.pc = t;
                }
                Op::JumpIf(target) => {
                    let Some(cond) = self.stack.pop() else {
                        return StepOutcome::Trapped(TrapKind::StackUnderflow);
                    };
                    if cond != 0 {
                        let t = target as usize;
                        if t > program.len() {
                            return StepOutcome::Trapped(TrapKind::InvalidJumpTarget);
                        }
                        self.pc = t;
                    }
                }
                Op::JumpIfZero(target) => {
                    let Some(cond) = self.stack.pop() else {
                        return StepOutcome::Trapped(TrapKind::StackUnderflow);
                    };
                    if cond == 0 {
                        let t = target as usize;
                        if t > program.len() {
                            return StepOutcome::Trapped(TrapKind::InvalidJumpTarget);
                        }
                        self.pc = t;
                    }
                }
                Op::Emit => {
                    let Some(&v) = self.stack.last() else {
                        return StepOutcome::Trapped(TrapKind::StackUnderflow);
                    };
                    if self.emits.len() >= budgets.max_emits {
                        return StepOutcome::Trapped(TrapKind::EmitLimitExceeded);
                    }
                    self.emits.push(v);
                }
                Op::Halt => {
                    self.halted = true;
                    self.result = self.stack.last().copied().unwrap_or(0);
                    return StepOutcome::Completed(self.result);
                }
            }

            if self.live_memory_bytes() > budgets.max_memory_bytes {
                return StepOutcome::OutOfMemory;
            }
        }
    }

    /// Serialize full runtime state AND spent fuel into a versioned, checksummed
    /// binary snapshot (host chooses storage).
    pub fn snapshot(&self) -> Vec<u8> {
        let mut buf = Vec::new();
        buf.extend_from_slice(&SNAPSHOT_MAGIC);
        buf.extend_from_slice(&SNAPSHOT_VERSION.to_le_bytes());
        buf.extend_from_slice(&(self.pc as u64).to_le_bytes());
        buf.extend_from_slice(&self.fuel_spent.to_le_bytes());
        buf.push(u8::from(self.halted));
        buf.extend_from_slice(&self.result.to_le_bytes());
        write_i64_vec(&mut buf, &self.stack);
        write_i64_vec(&mut buf, &self.locals);
        write_i64_vec(&mut buf, &self.emits);
        let checksum = fnv1a_64(&buf);
        buf.extend_from_slice(&checksum.to_le_bytes());
        buf
    }

    /// Restore a `Machine` from a versioned snapshot, rejecting any corruption
    /// or incompatible version cleanly (zero panics).
    pub fn restore(bytes: &[u8]) -> Result<Self, SnapshotError> {
        // Minimum: 8 magic + 4 ver + 8 pc + 8 fuel + 1 halted + 8 result + 3*4 lens + 8 csum = 57
        if bytes.len() < 57 {
            return Err(SnapshotError::TooShort);
        }
        let payload = &bytes[..bytes.len() - 8];
        let expected_csum = u64::from_le_bytes(
            bytes[bytes.len() - 8..]
                .try_into()
                .map_err(|_| SnapshotError::TooShort)?,
        );
        if fnv1a_64(payload) != expected_csum {
            return Err(SnapshotError::BadChecksum);
        }
        if payload[..8] != SNAPSHOT_MAGIC {
            return Err(SnapshotError::BadMagic);
        }
        let mut cur = 8usize;
        let ver = read_u32(payload, &mut cur)?;
        if ver != SNAPSHOT_VERSION {
            return Err(SnapshotError::UnsupportedVersion(ver));
        }
        let pc = read_u64(payload, &mut cur)? as usize;
        let fuel_spent = read_u64(payload, &mut cur)?;
        let halted_byte = *payload.get(cur).ok_or(SnapshotError::Truncated)?;
        cur += 1;
        let result = read_u64(payload, &mut cur)? as i64;
        let stack = read_i64_vec(payload, &mut cur)?;
        let locals = read_i64_vec(payload, &mut cur)?;
        let emits = read_i64_vec(payload, &mut cur)?;
        if cur != payload.len() {
            return Err(SnapshotError::Truncated);
        }
        Ok(Self {
            pc,
            stack,
            locals,
            emits,
            fuel_spent,
            halted: halted_byte != 0,
            result,
        })
    }
}

fn write_i64_vec(buf: &mut Vec<u8>, items: &[i64]) {
    buf.extend_from_slice(&(items.len() as u32).to_le_bytes());
    for &x in items {
        buf.extend_from_slice(&x.to_le_bytes());
    }
}

fn read_u32(data: &[u8], cur: &mut usize) -> Result<u32, SnapshotError> {
    let end = cur.checked_add(4).ok_or(SnapshotError::Truncated)?;
    let slice = data.get(*cur..end).ok_or(SnapshotError::Truncated)?;
    *cur = end;
    Ok(u32::from_le_bytes(slice.try_into().map_err(|_| SnapshotError::Truncated)?))
}

fn read_u64(data: &[u8], cur: &mut usize) -> Result<u64, SnapshotError> {
    let end = cur.checked_add(8).ok_or(SnapshotError::Truncated)?;
    let slice = data.get(*cur..end).ok_or(SnapshotError::Truncated)?;
    *cur = end;
    Ok(u64::from_le_bytes(slice.try_into().map_err(|_| SnapshotError::Truncated)?))
}

fn read_i64_vec(data: &[u8], cur: &mut usize) -> Result<Vec<i64>, SnapshotError> {
    let n = read_u32(data, cur)? as usize;
    let bytes_needed = n.checked_mul(8).ok_or(SnapshotError::Truncated)?;
    if data.len().saturating_sub(*cur) < bytes_needed {
        return Err(SnapshotError::Truncated);
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(read_u64(data, cur)? as i64);
    }
    Ok(out)
}

/// FNV-1a 64-bit checksum (no_std, zero dependencies) for snapshot integrity.
fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Collatz stopping-time kernel: local 0 = n, local 1 = steps.
    fn collatz_program() -> Vec<Op> {
        vec![
            // 0: while n > 1
            Op::Load(0),
            Op::Push(1),
            Op::Gt,
            Op::JumpIfZero(24), // exit
            // 4: if n % 2 == 0 -> jump 13
            Op::Load(0),
            Op::Push(2),
            Op::Mod,
            Op::JumpIfZero(13),
            // 8: odd -> n = 3*n + 1
            Op::Load(0),
            Op::Push(3),
            Op::Mul,
            Op::Push(1),
            Op::Add,
            Op::Jump(17),
            // 13..16 unreachable? wait: index carefully below
            Op::Push(0),
        ]
    }

    #[test]
    fn pause_snapshot_resume_collatz_27() {
        // Exact Collatz program with verified indices:
        // local 0 = n, local 1 = steps
        let prog = vec![
            /* 0  */ Op::Load(0),
            /* 1  */ Op::Push(1),
            /* 2  */ Op::Gt,
            /* 3  */ Op::JumpIfZero(22),
            /* 4  */ Op::Load(0),
            /* 5  */ Op::Push(2),
            /* 6  */ Op::Mod,
            /* 7  */ Op::JumpIfZero(15),
            // odd: n = 3*n + 1
            /* 8  */ Op::Load(0),
            /* 9  */ Op::Push(3),
            /* 10 */ Op::Mul,
            /* 11 */ Op::Push(1),
            /* 12 */ Op::Add,
            /* 13 */ Op::Store(0),
            /* 14 */ Op::Jump(18),
            // even: n = n / 2
            /* 15 */ Op::Load(0),
            /* 16 */ Op::Push(2),
            /* 17 */ Op::Div,
            /* 18 */ Op::Load(1), // NOTE: jump 14 goes here!
            // Store updated n properly in even branch:
            /* 19 */ Op::Push(1),
            /* 20 */ Op::Add,
            /* 21 */ Op::Store(1),
            /* 22 */ Op::Halt,
        ];
        // Build clean verified program without overlap:
        let prog = vec![
            /* 0  */ Op::Load(0),
            /* 1  */ Op::Push(1),
            /* 2  */ Op::Gt,
            /* 3  */ Op::JumpIfZero(24),
            /* 4  */ Op::Load(0),
            /* 5  */ Op::Push(2),
            /* 6  */ Op::Mod,
            /* 7  */ Op::JumpIfZero(15),
            /* 8  */ Op::Load(0),
            /* 9  */ Op::Push(3),
            /* 10 */ Op::Mul,
            /* 11 */ Op::Push(1),
            /* 12 */ Op::Add,
            /* 13 */ Op::Store(0),
            /* 14 */ Op::Jump(19),
            /* 15 */ Op::Load(0),
            /* 16 */ Op::Push(2),
            /* 17 */ Op::Div,
            /* 18 */ Op::Store(0),
            /* 19 */ Op::Load(1),
            /* 20 */ Op::Push(1),
            /* 21 */ Op::Add,
            /* 22 */ Op::Store(1),
            /* 23 */ Op::Jump(0),
            /* 24 */ Op::Load(1),
            /* 25 */ Op::Halt,
        ];
        let _ = collatz_program;

        // Full reference run for n = 27 -> 111 steps.
        let mut full = Machine::new(2);
        full.set_local(0, 27);
        let full_out = full.run(&prog, Budgets { fuel_limit: 10_000, ..Default::default() });
        assert_eq!(full_out, StepOutcome::Completed(111));
        let full_fuel = full.fuel_spent();

        // Now run in tiny fuel slices, snapshotting & restoring at every pause!
        let mut m = Machine::new(2);
        m.set_local(0, 27);
        let mut slices = 0;
        loop {
            let limit = m.fuel_spent() + 50;
            match m.run(&prog, Budgets { fuel_limit: limit, ..Default::default() }) {
                StepOutcome::Completed(v) => {
                    assert_eq!(v, 111);
                    assert_eq!(m.fuel_spent(), full_fuel);
                    break;
                }
                StepOutcome::PausedFuel { fuel_spent } => {
                    assert_eq!(fuel_spent, limit);
                    let snap = m.snapshot();
                    m = Machine::restore(&snap).expect("valid snapshot must restore");
                    assert_eq!(m.fuel_spent(), fuel_spent);
                    slices += 1;
                }
                other => panic!("unexpected outcome: {:?}", other),
            }
        }
        assert!(slices >= 10, "expected multiple checkpoint/resume slices, got {}", slices);
    }

    #[test]
    fn snapshot_rejects_bit_flip() {
        let mut m = Machine::new(2);
        m.set_local(0, 42);
        let mut snap = m.snapshot();
        snap[10] ^= 0x01;
        assert_eq!(Machine::restore(&snap), Err(SnapshotError::BadChecksum));
    }

    #[test]
    fn rejects_div_by_zero_and_oom_without_panic() {
        let div0 = vec![Op::Push(1), Op::Push(0), Op::Div, Op::Halt];
        let mut m = Machine::new(0);
        assert_eq!(
            m.run(&div0, Budgets::default()),
            StepOutcome::Trapped(TrapKind::DivisionByZero)
        );

        let oom = vec![Op::Push(1), Op::Push(2), Op::Push(3), Op::Halt];
        let mut m2 = Machine::new(0);
        assert_eq!(
            m2.run(
                &oom,
                Budgets {
                    max_memory_bytes: 16,
                    ..Default::default()
                }
            ),
            StepOutcome::OutOfMemory
        );
    }
}
