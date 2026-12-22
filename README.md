# Verified Tic-Tac-Toe (`fv-test`)

An experiment in Rattle-style formal verification using **Rust → `cargo-hax` (Charon + Aeneas) → Lean 4**.

The game engine (`ttt-engine`) is extracted directly from safe Rust into pure functional Lean 4, and every core correctness invariant—including that the AI **can never lose as X or O** against *any* sequence of legal opponent moves—is proved by Lean 4's kernel with **zero `sorry`**, **zero `native_decide`**, **zero custom axioms**, and **zero external Rust assumptions**.

## Scope & Trusted Computing Base (TCB)

| Component | Path | Status |
| :--- | :--- | :--- |
| **Verified Core** | `ttt-engine/` (`#![forbid(unsafe_code)]`, zero deps, zero I/O) | 100% extracted to Lean 4 via `cargo hax into lean` |
| **External Assumptions** | `proofs/lean/TttEngine/Assumptions/FunsExternal.lean` | **Empty** (0 unmodeled functions) |
| **Specification** | `proofs/lean/TttEngine/Verification/Spec.lean` | Human-auditable contracts referencing `ttt_engine.*` directly |
| **Proofs** | `proofs/lean/TttEngine/Verification/Proofs.lean` | 23 kernel-checked theorems, zero `sorry`, zero `native_decide` |
| **Audit** | `proofs/lean/TttEngine/Verification/Audit.lean` | 7 non-vacuity witnesses + `#print axioms` on every theorem |
| **Unverified Shell** | `ttt-cli/` | Thin terminal UI (explicitly outside the verified core) |

## What Lean 4 Proves (Directly on Extracted `ttt_engine.*`)

1. **Panic-freedom (all inputs, including `pos = 255`):**
   - `get_cell_no_panic`, `set_cell_no_panic`, `has_won_no_panic`, `winner_no_panic`, `board_status_no_panic`, `make_move_no_panic`, `choose_ai_move_no_panic`
2. **Move integrity:**
   - `make_move_out_of_bounds`, `make_move_occupied`, `make_move_game_over`, `make_move_valid_updates_only_target_and_flips_turn`
   - Completeness: `make_move_accepts_legal` (every legal move on an in-progress game is accepted) and `make_move_err_cases` (every error is justified by exactly its named condition)
3. **Reachable-game invariants:**
   - `reachable_counts_invariant` (`#X == #O` on X's turn, `#X == #O + 1` on O's turn)
   - `reachable_no_double_winner`
   - `occupiedCount_le_9`, `valid_move_increments_occupied_count`
4. **Win & draw exactness:**
   - `has_won_iff_owns_line`, `reachable_winner_iff_owns_line`, `board_status_draw_iff_full_and_no_winner`
5. **Unbeatable AI (kernel-checked across the full game tree):**
   - `choose_ai_move_legal_on_in_progress`
   - `ai_unbeatable_as_x` (`AiNeverLoses .X 9 newGame`)
   - `ai_unbeatable_as_o` (`AiNeverLoses .O 9 newGame`)

### Axiom Audit (`#print axioms`)

Every top-level theorem in `TttProofs` depends **only** on Lean's standard logical axioms (`[propext, Classical.choice, Quot.sound]`, or `[propext, Quot.sound]` for `occupiedCount_le_9`). None depend on `sorryAx`, `Lean.ofReduceBool`, or any custom axiom.

### Mutation Test

Disabling rule 4 (opponent fork-blocking) in `ttt-engine/src/lib.rs`, re-running `cargo hax into lean` (which leaves `Verification/` untouched), and running `lake build` **fails** with exit code `1` in `TttEngine.Verification.Proofs` (`choose_ai_move_refines`, lines 550 & 566). Restoring `src/lib.rs` and re-extracting returns `Build completed successfully (3702 jobs).`

## Running the Game (Windows)

Because executing binaries directly off the mapped SMB share (`Y:\`) is blocked with Windows `Access is denied`, use a local `--target-dir`:

```powershell
# Run Rust tests (includes exhaustive AI check as X and O)
cargo test --workspace --target-dir "$env:LOCALAPPDATA\fv-test-target"

# Play Tic-Tac-Toe against the verified unbeatable AI
cargo run -p ttt-cli --target-dir "$env:LOCALAPPDATA\fv-test-target"
```

## Re-running Formal Verification (WSL `Ubuntu-26.04`)

`cargo-hax` (`charon` + `aeneas`) is installed in `Ubuntu-26.04` WSL (pinned `leanprover/lean4:v4.36.0`, `hax v0.3.46`, `aeneas build-cfd79c8`):

```bash
# Mirror Y:\fv-test\ttt-engine to ~/fv-test/ttt-engine, then:
cd ~/fv-test/ttt-engine
cargo hax into lean
cd proofs/lean
lake build
```

> Note: `cargo hax into lean` prints a benign warning about `cargo miri setup` needing `cc`; extraction and `lake build` both succeed without `gcc`/`sudo`.
