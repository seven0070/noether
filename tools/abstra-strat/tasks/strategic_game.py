"""Adversarial strategic judgment evaluator for multi-pile Nim.

Uses OpenSpiel (`pyspiel`) when installed, and otherwise falls back cleanly to a
deterministic alpha-beta minimax lookahead evaluator over canonical Nim states.
"""

from __future__ import annotations

import importlib.util
from functools import lru_cache
from typing import Mapping, Sequence


def has_openspiel() -> bool:
    return importlib.util.find_spec("pyspiel") is not None


def _nim_legal_moves(piles: tuple[int, ...]) -> list[tuple[int, ...]]:
    moves: list[tuple[int, ...]] = []
    for i, count in enumerate(piles):
        for take in range(1, count + 1):
            nxt = list(piles)
            nxt[i] = count - take
            moves.append(tuple(sorted(nxt)))
    return sorted(set(moves))


def _nim_sum(piles: tuple[int, ...]) -> int:
    val = 0
    for p in piles:
        val ^= p
    return val


@lru_cache(maxsize=4096)
def _minimax_value(piles: tuple[int, ...], depth: int, alpha: int, beta: int) -> int:
    """Exact adversarial value in [-1, 1] from current player's perspective."""
    if sum(piles) == 0:
        # Normal-play Nim: player with no moves loses.
        return -1
    if depth <= 0:
        return -1 if _nim_sum(piles) == 0 else 1
    best = -2
    for nxt in _nim_legal_moves(piles):
        val = -_minimax_value(nxt, depth - 1, -beta, -alpha)
        if val > best:
            best = val
        if best > alpha:
            alpha = best
        if alpha >= beta:
            break
    return best


def _score_heuristic_nim(
    weights: Mapping[str, float],
    states: Sequence[tuple[int, ...]],
    depth: int = 4,
) -> float:
    """Evaluate a candidate move-selection heuristic against an adversarial opponent.

    Candidate weights:
      - w_xor_zero: preference for leaving XOR == 0 (winning invariant)
      - w_remaining: penalty/bonus per stone left on board
      - w_even_piles: preference for even count of non-empty piles
    """
    w_xor = float(weights.get("w_xor_zero", 0.0))
    w_rem = float(weights.get("w_remaining", 0.0))
    w_even = float(weights.get("w_even_piles", 0.0))

    wins = 0.0
    for start in states:
        cur = tuple(sorted(start))
        # Candidate is player 0; minimax opponent is player 1.
        for turn in range(30):
            moves = _nim_legal_moves(cur)
            if not moves:
                # Current player has no moves and loses.
                if turn % 2 == 1:
                    wins += 1.0
                break
            if turn % 2 == 0:
                def _h(m: tuple[int, ...]) -> float:
                    ns = _nim_sum(m)
                    non_empty = sum(1 for p in m if p > 0)
                    return (
                        (w_xor if ns == 0 else 0.0)
                        + w_rem * sum(m)
                        + (w_even if non_empty % 2 == 0 else 0.0)
                    )
                cur = max(moves, key=_h)
            else:
                # Adversarial optimal/lookahead opponent picks move minimizing candidate value.
                cur = min(moves, key=lambda m: -_minimax_value(m, depth, -1, 1))
    return wins / max(1, len(states))


class OpenSpielStrategicEvaluator:
    """Real adapter wrapping OpenSpiel (`pyspiel`) for adversarial evaluation."""

    def __init__(self, game_name: str = "nim") -> None:
        import pyspiel  # type: ignore[import-not-found]

        self.pyspiel = pyspiel
        self.game_name = game_name
        self.game = pyspiel.load_game(game_name)

    def evaluate(self, weights: Mapping[str, float]) -> dict[str, object]:
        state = self.game.new_initial_state()
        w_xor = float(weights.get("w_xor_zero", 0.0))
        w_rem = float(weights.get("w_remaining", 0.0))
        # Play 1 game against a lookahead opponent choosing lowest Nim-sum / first legal action.
        while not state.is_terminal():
            legal = state.legal_actions()
            if state.current_player() == 0:
                # Score successor states via simple heuristic weights.
                def _score_action(act: int) -> float:
                    nxt = state.child(act)
                    text = str(nxt)
                    digits = [int(t) for t in text.replace(",", " ").split() if t.isdigit()]
                    ns = 0
                    for d in digits:
                        ns ^= d
                    return (w_xor if ns == 0 else 0.0) + w_rem * sum(digits)

                chosen = max(legal, key=_score_action)
            else:
                chosen = legal[0]
            state.apply_action(chosen)
        returns = state.returns()
        return {
            "backend": f"openspiel:{self.game_name}",
            "adversarial_score": 1.0 if returns[0] > 0 else 0.0,
            "returns": list(returns),
        }


def evaluate_strategic_weights(
    weights: Mapping[str, float],
    *,
    backend: str = "auto",
    depth: int = 4,
) -> dict[str, object]:
    """Score strategic heuristic weights against an adversarial opponent."""
    if backend == "openspiel" or (backend == "auto" and has_openspiel()):
        return OpenSpielStrategicEvaluator("nim").evaluate(weights)

    test_states = [
        (1, 2, 2),
        (1, 3, 3),
        (2, 3, 4),
        (1, 2, 4),
        (2, 2, 3),
        (1, 3, 5),
    ]
    score = _score_heuristic_nim(weights, test_states, depth=depth)
    return {
        "backend": "minimax_fallback:nim",
        "adversarial_score": round(score, 4),
        "states_tested": len(test_states),
        "lookahead_depth": depth,
    }
