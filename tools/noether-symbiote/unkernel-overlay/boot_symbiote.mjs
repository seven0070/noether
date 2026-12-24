// Launches pithings/unkernel (Linux 7.x in WebAssembly, Alpine aarch64) with
// the Symbiote Noether guest overlay mounted over 9p at /mnt/noether.
//
// Prerequisites:
//   1. bash tools/noether-symbiote/unkernel-overlay/build_overlay.sh
//   2. npm install unkernel
//   3. Optional: SYMBIOTE_BRAIN_URL=http://127.0.0.1:8787 node boot_symbiote.mjs

import { existsSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = dirname(fileURLToPath(import.meta.url));
const overlayRoot = resolve(__dirname, "overlay-root");

if (!existsSync(resolve(overlayRoot, "usr/local/bin/noether"))) {
  console.error(
    "Missing overlay-root/usr/local/bin/noether.\n" +
      "Build it first with: bash tools/noether-symbiote/unkernel-overlay/build_overlay.sh"
  );
  process.exit(1);
}

let unkernel;
try {
  unkernel = await import("unkernel");
} catch {
  console.error(
    "Package `unkernel` is not installed.\n" +
      "Install it with: npm install unkernel\n" +
      "Upstream: https://github.com/pithings/unkernel"
  );
  process.exit(1);
}

const { createKernel, fetchDistro, nodeFs } = unkernel;
const distro = await fetchDistro(process.env.UNKERNEL_DISTRO || "alpine");
const brainUrl = process.env.SYMBIOTE_BRAIN_URL || "";

console.log(`==> Booting unkernel (${process.env.UNKERNEL_DISTRO || "alpine"} aarch64) with Symbiote Noether overlay...`);
const vm = await createKernel({
  distro,
  mounts: {
    "/mnt/noether": nodeFs(overlayRoot),
  },
});

vm.onOutput((bytes) => process.stdout.write(bytes));

const bootstrap = [
  "ln -sf /mnt/noether/usr/local/bin/noether /usr/local/bin/noether",
  "ln -sf /mnt/noether/usr/local/bin/noether-verify /usr/local/bin/noether-verify",
  "ln -sf /mnt/noether/usr/local/bin/noether-mutant /usr/local/bin/noether-mutant",
  "ln -sf /mnt/noether/usr/local/bin/noether-gate /usr/local/bin/noether-gate",
  "ln -sf /mnt/noether/usr/local/bin/super-linux /usr/local/bin/super-linux",
  "cp /mnt/noether/etc/profile.d/noether-symbiote.sh /etc/profile.d/noether-symbiote.sh",
  brainUrl ? `export SYMBIOTE_BRAIN_URL='${brainUrl.replace(/'/g, "'\\''")}'` : "",
  ". /etc/profile.d/noether-symbiote.sh",
  "noether-gate status",
  "super-linux boot",
]
  .filter(Boolean)
  .join("; ");

vm.write(`${bootstrap}\n`);

if (process.env.SYMBIOTE_AUTOHALT === "1") {
  vm.write("poweroff\n");
} else if (process.stdin.isTTY) {
  process.stdin.setRawMode(true);
  process.stdin.on("data", (chunk) => vm.write(chunk));
}

const { code, kind } = await vm.exited;
console.log(`\n==> unkernel exited (code=${code}, kind=${kind})`);
process.exit(code);
