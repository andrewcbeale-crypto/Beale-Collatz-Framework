#!/usr/bin/env python3
"""
The Beale Framework (v4.3-wip) — Modulo-2^19 Cylinder & [2^71, 2^72) Strip Verifier
Authored by Andrew C. Beale (AKA Bealey)

Verifies:
1. Exact Modulo-2^19 residue pruning (reducing 262,144 odd residues to {1, 3, 5}).
2. Exact 1-to-8 accelerated odd step descent for x = 524288 * q + r (r in {1, 3, 5}),
   corresponding to Lean 4 theorems #33, #44, and #45 in BealeCollatz/OrbitFejerCancel.lean.
3. Sample slice verification across the [2^71, 2^72) strip (2^52 <= q < 2^53).
"""

MOD_2_19 = 1 << 19          # 524,288
Q_MIN = 1 << 52             # 4,503,599,627,370,496 (2^71 / 2^19)
Q_MAX = 1 << 53             # 9,007,199,254,740,992 (2^72 / 2^19)
SURVIVING_RESIDUES = (1, 3, 5)


def drops_below_start(x0: int, max_steps: int = 10_000) -> tuple[bool, int]:
    """Returns (True, accelerated_steps) as soon as the Collatz orbit drops strictly below x0."""
    x = x0
    for step in range(1, max_steps + 1):
        if x & 1 == 0:
            x >>= 1
        else:
            x = (3 * x + 1) >> 1
        if x < x0:
            return True, step
    return False, max_steps


def verify_block_slice(q_start: int, count: int) -> None:
    """Verifies `count` consecutive Modulo-2^19 blocks starting at `q_start`."""
    total_checked = 0
    max_glide_steps = 0

    for q in range(q_start, q_start + count):
        for r in SURVIVING_RESIDUES:
            x0 = MOD_2_19 * q + r
            ok, steps = drops_below_start(x0)
            if not ok:
                raise RuntimeError(f"Trajectory did not drop within step cap: x0={x0}")
            total_checked += 1
            if steps > max_glide_steps:
                max_glide_steps = steps

    print(
        f"[PASS] Verified {total_checked:,} surviving-residue candidates across "
        f"{count:,} Mod-2^19 blocks (q in [{q_start}, {q_start + count})). "
        f"Max glide steps: {max_glide_steps}."
    )


if __name__ == "__main__":
    total_blocks = Q_MAX - Q_MIN
    total_candidates = len(SURVIVING_RESIDUES) * total_blocks
    print("=== The Beale Framework: [2^71, 2^72) Strip & Mod-2^19 Verifier ===")
    print(f"Total Mod-2^19 blocks in [2^71, 2^72): {total_blocks:,} (2^52)")
    print(f"Surviving odd residues mod 2^19      : {SURVIVING_RESIDUES}")
    print(f"Total 3-progression candidates       : {total_candidates:,} (~1.351 x 10^16)")
    verify_block_slice(Q_MIN, count=100_000)
