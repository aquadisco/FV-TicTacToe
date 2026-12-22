/-
  Verification audit: concrete non-vacuity witness examples and `#print axioms`
  for every top-level theorem in `TttProofs`.

  Expected axioms: ONLY standard Lean logical axioms (`propext`,
  `Classical.choice`, `Quot.sound`) or none. NEVER `sorryAx`, NEVER
  `Lean.ofReduceBool`, and NEVER any custom axiom.
-/
import TttEngine.Verification.Proofs

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open TttSpec TttProofs

namespace TttAudit

private abbrev Board := ttt_engine.Board
private abbrev GameState := ttt_engine.GameState

-- ============================================================================
-- Non-vacuity witness examples (proving preconditions are satisfiable)
-- ============================================================================

/-- Witness 1: The initial game is reachable and `InProgress`. -/
example : Reachable newGame ∧ ttt_engine.status newGame = ok .InProgress := by
  refine ⟨Reachable.init new_game_refines, ?_⟩
  rw [status_refines]; rfl

/-- Witness 2: Playing X at 4 from `newGame` succeeds and flips turn to O. -/
example : ∃ g1, ttt_engine.make_move newGame 4#u8 = ok (.Ok g1) ∧ g1.turn = .O := by
  rw [make_move_refines]
  exact ⟨_, rfl, rfl⟩

/-- Witness 3: Playing on an occupied cell is rejected with `CellOccupied`. -/
example :
    ∃ g1,
      ttt_engine.make_move newGame 4#u8 = ok (.Ok g1) ∧
      ttt_engine.make_move g1 4#u8 = ok (.Err .CellOccupied) := by
  refine ⟨{ board := { emptyBoard with c4 := .Occupied .X }, turn := .O }, ?_, ?_⟩
  · rw [make_move_refines]; rfl
  · rw [make_move_refines]; rfl

/-- Witness 4: Playing out of bounds (255) is rejected with `OutOfBounds`. -/
example : ttt_engine.make_move newGame 255#u8 = ok (.Err .OutOfBounds) := by
  rw [make_move_refines]; rfl

/-- Witness 5: X completing the top row triggers `Won X` and rejects further moves. -/
example :
    let b : Board :=
      { c0 := .Occupied .X, c1 := .Occupied .X, c2 := .Occupied .X
        c3 := .Occupied .O, c4 := .Occupied .O, c5 := .Empty
        c6 := .Empty,       c7 := .Empty,       c8 := .Empty }
    let g : GameState := { board := b, turn := .O }
    ttt_engine.status g = ok (.Won .X) ∧
    ttt_engine.make_move g 8#u8 = ok (.Err .GameAlreadyOver) := by
  constructor
  · rw [status_refines]; rfl
  · rw [make_move_refines]; rfl

/-- Witness 6: AI immediately blocks X's winning threat on the top row (cell 2). -/
example :
    let b : Board :=
      { c0 := .Occupied .X, c1 := .Occupied .X, c2 := .Empty
        c3 := .Empty,       c4 := .Occupied .O, c5 := .Empty
        c6 := .Empty,       c7 := .Empty,       c8 := .Empty }
    let g : GameState := { board := b, turn := .O }
    ttt_engine.choose_ai_move g = ok (.Some 2#u8) := by
  dsimp only
  rw [choose_ai_move_refines]
  rfl

/-- Witness 7: The hypotheses of `make_move_accepts_legal` are satisfiable
    (fresh game, cell 4 empty), so the completeness theorem is not vacuous. -/
example :
    ttt_engine.status newGame = ok .InProgress ∧
    ttt_engine.get_cell newGame.board 4#u8 = ok (.Some .Empty) ∧
    ∃ g', ttt_engine.make_move newGame 4#u8 = ok (.Ok g') := by
  refine ⟨by rw [status_refines]; rfl, by rw [get_cell_refines]; rfl, ?_⟩
  exact make_move_accepts_legal newGame 4#u8
    (by rw [status_refines]; rfl) (by rw [get_cell_refines]; rfl)

-- ============================================================================
-- Axiom audit for every top-level theorem
-- ============================================================================

#print axioms TttProofs.get_cell_no_panic
#print axioms TttProofs.set_cell_no_panic
#print axioms TttProofs.has_won_no_panic
#print axioms TttProofs.winner_no_panic
#print axioms TttProofs.board_status_no_panic
#print axioms TttProofs.make_move_no_panic
#print axioms TttProofs.choose_ai_move_no_panic

#print axioms TttProofs.make_move_out_of_bounds
#print axioms TttProofs.make_move_occupied
#print axioms TttProofs.make_move_game_over
#print axioms TttProofs.make_move_valid_updates_only_target_and_flips_turn
#print axioms TttProofs.make_move_accepts_legal
#print axioms TttProofs.make_move_err_cases

#print axioms TttProofs.reachable_counts_invariant
#print axioms TttProofs.reachable_no_double_winner
#print axioms TttProofs.occupiedCount_le_9
#print axioms TttProofs.valid_move_increments_occupied_count

#print axioms TttProofs.has_won_iff_owns_line
#print axioms TttProofs.reachable_winner_iff_owns_line
#print axioms TttProofs.board_status_draw_iff_full_and_no_winner

#print axioms TttProofs.choose_ai_move_legal_on_in_progress
#print axioms TttProofs.ai_unbeatable_as_x
#print axioms TttProofs.ai_unbeatable_as_o

end TttAudit
