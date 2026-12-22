/-
  Machine-checked proofs verifying every requirement of `TttSpec` directly
  against the hax/Aeneas-extracted `ttt_engine` functions.

  No `sorry`, no `native_decide`, no custom `axiom`.
-/
import TttEngine.Verification.Spec

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open TttSpec

namespace TttProofs

-- Local type aliases (keep `ttt_engine.*` and `TttSpec.*` unambiguous)
private abbrev Player := ttt_engine.Player
private abbrev Cell := ttt_engine.Cell
private abbrev Board := ttt_engine.Board
private abbrev GameStatus := ttt_engine.GameStatus
private abbrev MoveError := ttt_engine.MoveError
private abbrev GameState := ttt_engine.GameState

-- ============================================================================
-- Helper lemmas for Aeneas RustM and U8 arithmetic
-- ============================================================================

private theorem rustm_ok_bind {α β : Type} (a : α) (f : α → RustM β) :
    Std.bind (ok a) f = f a :=
  pure_bind a f

private theorem u8_add_eq (a b c : U8) (h : a.val + b.val = c.val) :
    (a + b) = ok c := by
  show UScalar.tryMk .U8 (a.val + b.val) = ok c
  unfold UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  have hb : a.val + b.val < 256 := by
    rw [h]; exact c.hBounds
  simp only [UScalarTy.numBits, Nat.reducePow, hb]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  simp [h]

private theorem u8_val_ofNat_lt {n : Nat} (hn : n < 256) :
    (u8OfNat n).val = n := by
  unfold u8OfNat UScalar.ofNatCore UScalar.val
  simp [Nat.mod_eq_of_lt hn]

private theorem boolToU8_ok (v : Bool) :
    ttt_engine.bool_to_u8 v = ok (u8OfNat (boolToNat v)) := by
  cases v <;> rfl

private theorem boolToNat_le_one (v : Bool) : boolToNat v ≤ 1 := by
  cases v <;> decide

private theorem u8_add_bool_step (s : Nat) (v : Bool) (hs : s ≤ 8) :
    u8OfNat s + u8OfNat (boolToNat v) = ok (u8OfNat (s + boolToNat v)) := by
  apply u8_add_eq
  have hv := boolToNat_le_one v
  rw [u8_val_ofNat_lt (by omega), u8_val_ofNat_lt (by omega), u8_val_ofNat_lt (by omega)]

-- ============================================================================
-- Part 1: Refinement & Panic-Freedom lemmas (ttt_engine.* = ok (TttSpec.*))
-- ============================================================================

theorem other_player_refines (p : Player) :
    ttt_engine.other_player p = ok (otherPlayer p) := by
  cases p <;> rfl

theorem player_eq_refines (a b : Player) :
    ttt_engine.player_eq a b = ok (playerEq a b) := by
  cases a <;> cases b <;> rfl

theorem cell_eq_refines (a b : Cell) :
    ttt_engine.cell_eq a b = ok (cellEq a b) := by
  cases a <;> cases b <;> simp [ttt_engine.cell_eq, cellEq, player_eq_refines]

theorem status_eq_refines (a b : GameStatus) :
    ttt_engine.status_eq a b = ok (statusEq a b) := by
  cases a <;> cases b <;> simp [ttt_engine.status_eq, statusEq, player_eq_refines]

theorem move_error_eq_refines (a b : MoveError) :
    ttt_engine.move_error_eq a b = ok (moveErrorEq a b) := by
  cases a <;> cases b <;> rfl

theorem empty_board_refines :
    ttt_engine.empty_board = ok emptyBoard := rfl

theorem new_game_refines :
    ttt_engine.new_game = ok newGame := by
  simp only [ttt_engine.new_game, empty_board_refines, rustm_ok_bind, newGame]

theorem get_cell_refines (b : Board) (pos : U8) :
    ttt_engine.get_cell b pos = ok (toCoreOpt (getCell b pos.val)) := by
  unfold ttt_engine.get_cell getCell
  match h : pos.val with
  | 0 => have hp : pos = 0#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 1 => have hp : pos = 1#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 2 => have hp : pos = 2#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 3 => have hp : pos = 3#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 4 => have hp : pos = 4#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 5 => have hp : pos = 5#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 6 => have hp : pos = 6#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 7 => have hp : pos = 7#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 8 => have hp : pos = 8#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | _ + 9 =>
    have hne : ∀ (k : U8), k.val < 9 → pos ≠ k := fun k hk e => by subst e; omega
    split
    · exact absurd rfl (hne 0#u8 (by decide))
    · exact absurd rfl (hne 1#u8 (by decide))
    · exact absurd rfl (hne 2#u8 (by decide))
    · exact absurd rfl (hne 3#u8 (by decide))
    · exact absurd rfl (hne 4#u8 (by decide))
    · exact absurd rfl (hne 5#u8 (by decide))
    · exact absurd rfl (hne 6#u8 (by decide))
    · exact absurd rfl (hne 7#u8 (by decide))
    · exact absurd rfl (hne 8#u8 (by decide))
    · rfl

theorem set_cell_refines (b : Board) (pos : U8) (c : Cell) :
    ttt_engine.set_cell b pos c = ok (toCoreOpt (setCell b pos.val c)) := by
  unfold ttt_engine.set_cell setCell
  match h : pos.val with
  | 0 => have hp : pos = 0#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 1 => have hp : pos = 1#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 2 => have hp : pos = 2#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 3 => have hp : pos = 3#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 4 => have hp : pos = 4#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 5 => have hp : pos = 5#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 6 => have hp : pos = 6#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 7 => have hp : pos = 7#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | 8 => have hp : pos = 8#u8 := UScalar.eq_of_val_eq (by simpa using h); subst hp; rfl
  | _ + 9 =>
    have hne : ∀ (k : U8), k.val < 9 → pos ≠ k := fun k hk e => by subst e; omega
    split
    · exact absurd rfl (hne 0#u8 (by decide))
    · exact absurd rfl (hne 1#u8 (by decide))
    · exact absurd rfl (hne 2#u8 (by decide))
    · exact absurd rfl (hne 3#u8 (by decide))
    · exact absurd rfl (hne 4#u8 (by decide))
    · exact absurd rfl (hne 5#u8 (by decide))
    · exact absurd rfl (hne 6#u8 (by decide))
    · exact absurd rfl (hne 7#u8 (by decide))
    · exact absurd rfl (hne 8#u8 (by decide))
    · rfl

theorem is_empty_cell_refines (b : Board) (pos : U8) :
    ttt_engine.is_empty_cell b pos = ok (isEmptyCell b pos.val) := by
  unfold ttt_engine.is_empty_cell isEmptyCell
  rw [get_cell_refines, rustm_ok_bind]
  cases getCell b pos.val with
  | none => rfl
  | some c => cases c <;> rfl

theorem is_cell_player_refines (c : Cell) (p : Player) :
    ttt_engine.is_cell_player c p = ok (isCellPlayer c p) := by
  cases c with
  | Empty => rfl
  | Occupied o => exact player_eq_refines o p

theorem line_won_by_refines (a b c : Cell) (p : Player) :
    ttt_engine.line_won_by a b c p = ok (lineWonBy a b c p) := by
  unfold ttt_engine.line_won_by lineWonBy
  simp only [is_cell_player_refines, rustm_ok_bind]
  cases isCellPlayer a p <;> cases isCellPlayer b p <;> cases isCellPlayer c p <;> rfl

theorem has_won_refines (b : Board) (p : Player) :
    ttt_engine.has_won b p = ok (hasWon b p) := by
  unfold ttt_engine.has_won hasWon
  simp only [line_won_by_refines, rustm_ok_bind]
  cases lineWonBy b.c0 b.c1 b.c2 p <;>
  cases lineWonBy b.c3 b.c4 b.c5 p <;>
  cases lineWonBy b.c6 b.c7 b.c8 p <;>
  cases lineWonBy b.c0 b.c3 b.c6 p <;>
  cases lineWonBy b.c1 b.c4 b.c7 p <;>
  cases lineWonBy b.c2 b.c5 b.c8 p <;>
  cases lineWonBy b.c0 b.c4 b.c8 p <;>
  cases lineWonBy b.c2 b.c4 b.c6 p <;> rfl

theorem winner_refines (b : Board) :
    ttt_engine.winner b = ok (toCoreOpt (winner b)) := by
  unfold ttt_engine.winner winner
  simp only [has_won_refines, rustm_ok_bind]
  cases hasWon b .X <;> cases hasWon b .O <;> rfl

theorem is_occupied_refines (c : Cell) :
    ttt_engine.is_occupied c = ok (isOccupied c) := by
  cases c <;> rfl

theorem is_board_full_refines (b : Board) :
    ttt_engine.is_board_full b = ok (isBoardFull b) := by
  unfold ttt_engine.is_board_full isBoardFull
  simp only [is_occupied_refines, rustm_ok_bind]
  cases isOccupied b.c0 <;>
  cases isOccupied b.c1 <;>
  cases isOccupied b.c2 <;>
  cases isOccupied b.c3 <;>
  cases isOccupied b.c4 <;>
  cases isOccupied b.c5 <;>
  cases isOccupied b.c6 <;>
  cases isOccupied b.c7 <;>
  cases isOccupied b.c8 <;> rfl

private theorem sum9_u8_ok (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Bool) :
    (do
      let i ← ttt_engine.bool_to_u8 v0
      let i1 ← ttt_engine.bool_to_u8 v1
      let i2 ← i + i1
      let i3 ← ttt_engine.bool_to_u8 v2
      let i4 ← i2 + i3
      let i5 ← ttt_engine.bool_to_u8 v3
      let i6 ← i4 + i5
      let i7 ← ttt_engine.bool_to_u8 v4
      let i8 ← i6 + i7
      let i9 ← ttt_engine.bool_to_u8 v5
      let i10 ← i8 + i9
      let i11 ← ttt_engine.bool_to_u8 v6
      let i12 ← i10 + i11
      let i13 ← ttt_engine.bool_to_u8 v7
      let i14 ← i12 + i13
      let i15 ← ttt_engine.bool_to_u8 v8
      i14 + i15) =
    ok (u8OfNat (boolToNat v0 + boolToNat v1 + boolToNat v2 + boolToNat v3
      + boolToNat v4 + boolToNat v5 + boolToNat v6 + boolToNat v7 + boolToNat v8)) := by
  have h0 := boolToNat_le_one v0
  have h1 := boolToNat_le_one v1
  have h2 := boolToNat_le_one v2
  have h3 := boolToNat_le_one v3
  have h4 := boolToNat_le_one v4
  have h5 := boolToNat_le_one v5
  have h6 := boolToNat_le_one v6
  have h7 := boolToNat_le_one v7
  simp only [boolToU8_ok, rustm_ok_bind]
  rw [u8_add_bool_step _ v1 (by omega), rustm_ok_bind]
  rw [u8_add_bool_step _ v2 (by omega), rustm_ok_bind]
  rw [u8_add_bool_step _ v3 (by omega), rustm_ok_bind]
  rw [u8_add_bool_step _ v4 (by omega), rustm_ok_bind]
  rw [u8_add_bool_step _ v5 (by omega), rustm_ok_bind]
  rw [u8_add_bool_step _ v6 (by omega), rustm_ok_bind]
  rw [u8_add_bool_step _ v7 (by omega), rustm_ok_bind]
  rw [u8_add_bool_step _ v8 (by omega)]

theorem count_player_refines (b : Board) (p : Player) :
    ttt_engine.count_player b p = ok (u8OfNat (countPlayer b p)) := by
  unfold ttt_engine.count_player countPlayer
  simp only [is_cell_player_refines, rustm_ok_bind]
  exact sum9_u8_ok _ _ _ _ _ _ _ _ _

theorem board_status_refines (b : Board) :
    ttt_engine.board_status b = ok (boardStatus b) := by
  unfold ttt_engine.board_status boardStatus
  rw [winner_refines, rustm_ok_bind]
  cases winner b with
  | some p => rfl
  | none =>
    simp only [toCoreOpt, is_board_full_refines, rustm_ok_bind]
    cases isBoardFull b <;> rfl

theorem status_refines (g : GameState) :
    ttt_engine.status g = ok (TttSpec.status g) :=
  board_status_refines g.board

theorem make_move_refines (g : GameState) (pos : U8) :
    ttt_engine.make_move g pos = ok (toCoreRes (makeMove g pos.val)) := by
  unfold ttt_engine.make_move makeMove
  rw [board_status_refines, rustm_ok_bind]
  cases boardStatus g.board with
  | Won p => rfl
  | Draw => rfl
  | InProgress =>
    rw [get_cell_refines, rustm_ok_bind]
    cases getCell g.board pos.val with
    | none => rfl
    | some c =>
      cases c with
      | Occupied _ => rfl
      | Empty =>
        rw [set_cell_refines, rustm_ok_bind]
        cases setCell g.board pos.val (.Occupied g.turn) with
        | none => rfl
        | some nb =>
          simp only [toCoreOpt, other_player_refines, rustm_ok_bind, toCoreRes]

theorem is_winning_move_refines (b : Board) (p : Player) (pos : U8) :
    ttt_engine.is_winning_move b p pos = ok (isWinningMove b p pos.val) := by
  unfold ttt_engine.is_winning_move isWinningMove
  rw [is_empty_cell_refines, rustm_ok_bind]
  cases isEmptyCell b pos.val with
  | false => rfl
  | true =>
    rw [set_cell_refines, rustm_ok_bind]
    cases setCell b pos.val (.Occupied p) with
    | none => rfl
    | some nb => exact has_won_refines nb p

theorem find_winning_move_refines (b : Board) (p : Player) :
    ttt_engine.find_winning_move b p = ok (toU8Opt (findWinningMove b p)) := by
  unfold ttt_engine.find_winning_move findWinningMove
  simp only [is_winning_move_refines, rustm_ok_bind,
    show (0#u8).val = 0 from rfl, show (1#u8).val = 1 from rfl,
    show (2#u8).val = 2 from rfl, show (3#u8).val = 3 from rfl,
    show (4#u8).val = 4 from rfl, show (5#u8).val = 5 from rfl,
    show (6#u8).val = 6 from rfl, show (7#u8).val = 7 from rfl,
    show (8#u8).val = 8 from rfl]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem count_winning_moves_refines (b : Board) (p : Player) :
    ttt_engine.count_winning_moves b p = ok (u8OfNat (countWinningMoves b p)) := by
  unfold ttt_engine.count_winning_moves countWinningMoves
  simp only [is_winning_move_refines, rustm_ok_bind,
    show (0#u8).val = 0 from rfl, show (1#u8).val = 1 from rfl,
    show (2#u8).val = 2 from rfl, show (3#u8).val = 3 from rfl,
    show (4#u8).val = 4 from rfl, show (5#u8).val = 5 from rfl,
    show (6#u8).val = 6 from rfl, show (7#u8).val = 7 from rfl,
    show (8#u8).val = 8 from rfl]
  exact sum9_u8_ok _ _ _ _ _ _ _ _ _

theorem is_fork_move_refines (b : Board) (p : Player) (pos : U8) :
    ttt_engine.is_fork_move b p pos = ok (isForkMove b p pos.val) := by
  unfold ttt_engine.is_fork_move isForkMove
  rw [is_empty_cell_refines, rustm_ok_bind]
  cases isEmptyCell b pos.val with
  | false => rfl
  | true =>
    rw [set_cell_refines, rustm_ok_bind]
    cases setCell b pos.val (.Occupied p) with
    | none => rfl
    | some nb =>
      simp only [toCoreOpt, count_winning_moves_refines, rustm_ok_bind]
      have hle : countWinningMoves nb p ≤ 9 := by
        unfold countWinningMoves
        have := boolToNat_le_one (isWinningMove nb p 0)
        have := boolToNat_le_one (isWinningMove nb p 1)
        have := boolToNat_le_one (isWinningMove nb p 2)
        have := boolToNat_le_one (isWinningMove nb p 3)
        have := boolToNat_le_one (isWinningMove nb p 4)
        have := boolToNat_le_one (isWinningMove nb p 5)
        have := boolToNat_le_one (isWinningMove nb p 6)
        have := boolToNat_le_one (isWinningMove nb p 7)
        have := boolToNat_le_one (isWinningMove nb p 8)
        omega
      simp only [↓reduceIte]
      apply congrArg ok
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      change (u8OfNat (countWinningMoves nb p)).val ≥ (2#u8).val ↔ countWinningMoves nb p ≥ 2
      rw [u8_val_ofNat_lt (by omega)]
      rfl

theorem find_fork_move_refines (b : Board) (p : Player) :
    ttt_engine.find_fork_move b p = ok (toU8Opt (findForkMove b p)) := by
  unfold ttt_engine.find_fork_move findForkMove
  simp only [is_fork_move_refines, rustm_ok_bind,
    show (0#u8).val = 0 from rfl, show (1#u8).val = 1 from rfl,
    show (2#u8).val = 2 from rfl, show (3#u8).val = 3 from rfl,
    show (4#u8).val = 4 from rfl, show (5#u8).val = 5 from rfl,
    show (6#u8).val = 6 from rfl, show (7#u8).val = 7 from rfl,
    show (8#u8).val = 8 from rfl]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem count_fork_moves_refines (b : Board) (p : Player) :
    ttt_engine.count_fork_moves b p = ok (u8OfNat (countForkMoves b p)) := by
  unfold ttt_engine.count_fork_moves countForkMoves
  simp only [is_fork_move_refines, rustm_ok_bind,
    show (0#u8).val = 0 from rfl, show (1#u8).val = 1 from rfl,
    show (2#u8).val = 2 from rfl, show (3#u8).val = 3 from rfl,
    show (4#u8).val = 4 from rfl, show (5#u8).val = 5 from rfl,
    show (6#u8).val = 6 from rfl, show (7#u8).val = 7 from rfl,
    show (8#u8).val = 8 from rfl]
  exact sum9_u8_ok _ _ _ _ _ _ _ _ _

private theorem find_winning_move_lt_9 (b : Board) (p : Player) {n : Nat}
    (h : findWinningMove b p = some n) : n < 9 := by
  unfold findWinningMove at h
  repeat (split at h <;> try (injection h with heq; omega))
  cases h

theorem is_safe_forcing_move_refines (b : Board) (me opp : Player) (pos : U8) :
    ttt_engine.is_safe_forcing_move b me opp pos = ok (isSafeForcingMove b me opp pos.val) := by
  unfold ttt_engine.is_safe_forcing_move isSafeForcingMove
  rw [is_empty_cell_refines, rustm_ok_bind]
  cases isEmptyCell b pos.val with
  | false => rfl
  | true =>
    rw [set_cell_refines, rustm_ok_bind]
    cases setCell b pos.val (.Occupied me) with
    | none => rfl
    | some nb =>
      simp only [toCoreOpt, find_winning_move_refines, rustm_ok_bind]
      cases hf : findWinningMove nb me with
      | none => rfl
      | some reply =>
        have hlt := find_winning_move_lt_9 nb me hf
        simp only [toU8Opt, is_fork_move_refines, rustm_ok_bind, u8_val_ofNat_lt (n := reply) (by omega), ↓reduceIte]
        cases isForkMove nb opp reply <;> rfl

theorem find_safe_forcing_move_refines (b : Board) (me opp : Player) :
    ttt_engine.find_safe_forcing_move b me opp = ok (toU8Opt (findSafeForcingMove b me opp)) := by
  unfold ttt_engine.find_safe_forcing_move findSafeForcingMove
  simp only [is_safe_forcing_move_refines, rustm_ok_bind,
    show (0#u8).val = 0 from rfl, show (1#u8).val = 1 from rfl,
    show (2#u8).val = 2 from rfl, show (3#u8).val = 3 from rfl,
    show (4#u8).val = 4 from rfl, show (5#u8).val = 5 from rfl,
    show (6#u8).val = 6 from rfl, show (7#u8).val = 7 from rfl,
    show (8#u8).val = 8 from rfl]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem find_opposite_corner_refines (b : Board) (opp : Player) :
    ttt_engine.find_opposite_corner b opp = ok (toU8Opt (findOppositeCorner b opp)) := by
  unfold ttt_engine.find_opposite_corner findOppositeCorner
  simp only [is_cell_player_refines, is_empty_cell_refines, rustm_ok_bind,
    show (0#u8).val = 0 from rfl, show (2#u8).val = 2 from rfl,
    show (6#u8).val = 6 from rfl, show (8#u8).val = 8 from rfl]
  cases isCellPlayer b.c0 opp <;> cases isEmptyCell b 8 <;>
  cases isCellPlayer b.c8 opp <;> cases isEmptyCell b 0 <;>
  cases isCellPlayer b.c2 opp <;> cases isEmptyCell b 6 <;>
  cases isCellPlayer b.c6 opp <;> cases isEmptyCell b 2 <;> rfl

theorem find_empty_corner_refines (b : Board) :
    ttt_engine.find_empty_corner b = ok (toU8Opt (findEmptyCorner b)) := by
  unfold ttt_engine.find_empty_corner findEmptyCorner
  simp only [is_empty_cell_refines, rustm_ok_bind,
    show (0#u8).val = 0 from rfl, show (2#u8).val = 2 from rfl,
    show (6#u8).val = 6 from rfl, show (8#u8).val = 8 from rfl]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem find_empty_edge_refines (b : Board) :
    ttt_engine.find_empty_edge b = ok (toU8Opt (findEmptyEdge b)) := by
  unfold ttt_engine.find_empty_edge findEmptyEdge
  simp only [is_empty_cell_refines, rustm_ok_bind,
    show (1#u8).val = 1 from rfl, show (3#u8).val = 3 from rfl,
    show (5#u8).val = 5 from rfl, show (7#u8).val = 7 from rfl]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

private theorem count_fork_moves_le_9 (b : Board) (p : Player) :
    countForkMoves b p ≤ 9 := by
  unfold countForkMoves
  have := boolToNat_le_one (isForkMove b p 0)
  have := boolToNat_le_one (isForkMove b p 1)
  have := boolToNat_le_one (isForkMove b p 2)
  have := boolToNat_le_one (isForkMove b p 3)
  have := boolToNat_le_one (isForkMove b p 4)
  have := boolToNat_le_one (isForkMove b p 5)
  have := boolToNat_le_one (isForkMove b p 6)
  have := boolToNat_le_one (isForkMove b p 7)
  have := boolToNat_le_one (isForkMove b p 8)
  omega

private theorem fallback_refines (b : Board) (opp : Player) :
    (do
      let b1 ← ttt_engine.is_empty_cell b 4#u8
      if b1 then ok (core.option.Option.Some 4#u8)
      else
        let o4 ← ttt_engine.find_opposite_corner b opp
        match o4 with
        | .None =>
          let o5 ← ttt_engine.find_empty_corner b
          match o5 with
          | .None => ttt_engine.find_empty_edge b
          | .Some _ => ok o5
        | .Some _ => ok o4) =
    ok (toU8Opt (
      if isEmptyCell b 4 then some 4
      else match findOppositeCorner b opp with
        | some pos => some pos
        | none => match findEmptyCorner b with
          | some pos => some pos
          | none => findEmptyEdge b)) := by
  simp only [is_empty_cell_refines, find_opposite_corner_refines,
    find_empty_corner_refines, find_empty_edge_refines, rustm_ok_bind,
    show (4#u8).val = 4 from rfl]
  cases isEmptyCell b 4 with
  | true => rfl
  | false =>
    cases findOppositeCorner b opp with
    | some _ => rfl
    | none =>
      cases findEmptyCorner b with
      | some _ => rfl
      | none => rfl

theorem choose_ai_move_refines (g : GameState) :
    ttt_engine.choose_ai_move g = ok (toU8Opt (chooseAiMove g)) := by
  unfold ttt_engine.choose_ai_move chooseAiMove
  rw [board_status_refines, rustm_ok_bind]
  cases hbs : boardStatus g.board with
  | Won _ => simp only [hbs]; rfl
  | Draw => simp only [hbs]; rfl
  | InProgress =>
    simp only [hbs, other_player_refines, find_winning_move_refines,
      find_fork_move_refines, count_fork_moves_refines,
      find_safe_forcing_move_refines, rustm_ok_bind]
    cases hw1 : findWinningMove g.board g.turn with
    | some _ => simp only [hw1, toU8Opt]
    | none =>
      simp only [hw1, toU8Opt]
      cases hw2 : findWinningMove g.board (otherPlayer g.turn) with
      | some _ => simp only [hw2, toU8Opt]
      | none =>
        simp only [hw2, toU8Opt]
        cases hf1 : findForkMove g.board g.turn with
        | some _ => simp only [hf1, toU8Opt]
        | none =>
          simp only [hf1, toU8Opt]
          have hle := count_fork_moves_le_9 g.board (otherPlayer g.turn)
          have hval : (u8OfNat (countForkMoves g.board (otherPlayer g.turn))).val =
              countForkMoves g.board (otherPlayer g.turn) :=
            u8_val_ofNat_lt (by omega)
          have heq1 : (u8OfNat (countForkMoves g.board (otherPlayer g.turn)) = 1#u8) ↔
              countForkMoves g.board (otherPlayer g.turn) = 1 := by
            constructor
            · intro h; have := congrArg UScalar.val h; simpa [hval] using this
            · intro h; apply UScalar.eq_of_val_eq; simpa [hval] using h
          have hge2 : (u8OfNat (countForkMoves g.board (otherPlayer g.turn)) ≥ 2#u8) ↔
              countForkMoves g.board (otherPlayer g.turn) ≥ 2 := by
            change (u8OfNat (countForkMoves g.board (otherPlayer g.turn))).val ≥ (2#u8).val ↔ _
            rw [hval]; rfl
          by_cases h1 : countForkMoves g.board (otherPlayer g.turn) = 1
          · have h1' : u8OfNat (countForkMoves g.board (otherPlayer g.turn)) = 1#u8 := heq1.mpr h1
            have h1b : (countForkMoves g.board (otherPlayer g.turn) == 1) = true := by simp [h1]
            rw [if_pos h1', if_pos h1b]
            cases findForkMove g.board (otherPlayer g.turn) with
            | some _ => simp only [toU8Opt]
            | none =>
              simp only [toU8Opt, is_empty_cell_refines, find_opposite_corner_refines,
                find_empty_corner_refines, find_empty_edge_refines, rustm_ok_bind,
                show (4#u8).val = 4 from rfl]
              cases isEmptyCell g.board 4 with
              | true => rfl
              | false =>
                cases findOppositeCorner g.board (otherPlayer g.turn) with
                | some _ => rfl
                | none => cases findEmptyCorner g.board <;> rfl
          · have h1' : ¬ (u8OfNat (countForkMoves g.board (otherPlayer g.turn)) = 1#u8) :=
              fun h => h1 (heq1.mp h)
            have h1b : ¬ ((countForkMoves g.board (otherPlayer g.turn) == 1) = true) := by simp [h1]
            rw [if_neg h1', if_neg h1b]
            by_cases h2 : countForkMoves g.board (otherPlayer g.turn) ≥ 2
            · have h2' : u8OfNat (countForkMoves g.board (otherPlayer g.turn)) ≥ 2#u8 := hge2.mpr h2
              rw [if_pos h2', if_pos h2]
              cases findSafeForcingMove g.board g.turn (otherPlayer g.turn) with
              | some _ => simp only [toU8Opt]
              | none =>
                simp only [toU8Opt]
                cases findForkMove g.board (otherPlayer g.turn) with
                | some _ => simp only [toU8Opt]
                | none =>
                  simp only [toU8Opt, is_empty_cell_refines, find_opposite_corner_refines,
                    find_empty_corner_refines, find_empty_edge_refines, rustm_ok_bind,
                    show (4#u8).val = 4 from rfl]
                  cases isEmptyCell g.board 4 with
                  | true => rfl
                  | false =>
                    cases findOppositeCorner g.board (otherPlayer g.turn) with
                    | some _ => rfl
                    | none => cases findEmptyCorner g.board <;> rfl
            · have h2' : ¬ (u8OfNat (countForkMoves g.board (otherPlayer g.turn)) ≥ 2#u8) :=
                fun h => h2 (hge2.mp h)
              rw [if_neg h2', if_neg h2]
              simp only [is_empty_cell_refines, find_opposite_corner_refines,
                find_empty_corner_refines, find_empty_edge_refines, rustm_ok_bind,
                show (4#u8).val = 4 from rfl]
              cases isEmptyCell g.board 4 with
              | true => rfl
              | false =>
                cases findOppositeCorner g.board (otherPlayer g.turn) with
                | some _ => rfl
                | none => cases findEmptyCorner g.board <;> rfl

-- ============================================================================
-- Theorem 1: Panic-freedom for all public engine functions
-- ============================================================================

theorem get_cell_no_panic (b : Board) (pos : U8) :
    ∃ r, ttt_engine.get_cell b pos = ok r :=
  ⟨_, get_cell_refines b pos⟩

theorem set_cell_no_panic (b : Board) (pos : U8) (c : Cell) :
    ∃ r, ttt_engine.set_cell b pos c = ok r :=
  ⟨_, set_cell_refines b pos c⟩

theorem has_won_no_panic (b : Board) (p : Player) :
    ∃ r, ttt_engine.has_won b p = ok r :=
  ⟨_, has_won_refines b p⟩

theorem winner_no_panic (b : Board) :
    ∃ r, ttt_engine.winner b = ok r :=
  ⟨_, winner_refines b⟩

theorem board_status_no_panic (b : Board) :
    ∃ r, ttt_engine.board_status b = ok r :=
  ⟨_, board_status_refines b⟩

theorem make_move_no_panic (g : GameState) (pos : U8) :
    ∃ r, ttt_engine.make_move g pos = ok r :=
  ⟨_, make_move_refines g pos⟩

theorem choose_ai_move_no_panic (g : GameState) :
    ∃ r, ttt_engine.choose_ai_move g = ok r :=
  ⟨_, choose_ai_move_refines g⟩

-- ============================================================================
-- Theorem 2: Move integrity
-- ============================================================================

theorem make_move_game_over (g : GameState) (pos : U8)
    (h : ttt_engine.status g ≠ ok .InProgress) :
    ttt_engine.make_move g pos = ok (.Err .GameAlreadyOver) := by
  rw [make_move_refines]
  rw [status_refines] at h
  unfold makeMove
  unfold TttSpec.status at h
  cases hs : boardStatus g.board with
  | InProgress => exact absurd (congrArg ok hs) h
  | Won _ => rfl
  | Draw => rfl

theorem make_move_out_of_bounds (g : GameState) (pos : U8)
    (hprog : ttt_engine.status g = ok .InProgress)
    (hpos : pos.val ≥ 9) :
    ttt_engine.make_move g pos = ok (.Err .OutOfBounds) := by
  rw [make_move_refines]
  rw [status_refines] at hprog
  have hs : boardStatus g.board = .InProgress := RustM.ok_injective hprog
  have hg : getCell g.board pos.val = none := by
    unfold getCell
    match hp : pos.val with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
    | _ + 9 => rfl
  simp [makeMove, hs, hg, toCoreRes]

theorem make_move_occupied (g : GameState) (pos : U8) (owner : Player)
    (hprog : ttt_engine.status g = ok .InProgress)
    (hocc : ttt_engine.get_cell g.board pos = ok (.Some (.Occupied owner))) :
    ttt_engine.make_move g pos = ok (.Err .CellOccupied) := by
  rw [make_move_refines]
  rw [status_refines] at hprog
  rw [get_cell_refines] at hocc
  have hs : boardStatus g.board = .InProgress := RustM.ok_injective hprog
  have hg : getCell g.board pos.val = some (.Occupied owner) := by
    cases h : getCell g.board pos.val with
    | none => simp [h, toCoreOpt] at hocc
    | some c => simp [h, toCoreOpt] at hocc; exact congrArg some hocc
  simp [makeMove, hs, hg, toCoreRes]

theorem make_move_valid_updates_only_target_and_flips_turn
    (g g' : GameState) (pos : U8)
    (hm : ttt_engine.make_move g pos = ok (.Ok g')) :
    pos.val < 9 ∧
    boardStatus g.board = .InProgress ∧
    getCell g.board pos.val = some .Empty ∧
    g'.turn = otherPlayer g.turn ∧
    getCell g'.board pos.val = some (.Occupied g.turn) ∧
    (∀ i, i ≠ pos.val → getCell g'.board i = getCell g.board i) := by
  rw [make_move_refines] at hm
  have hm' : makeMove g pos.val = .ok g' := by
    cases h : makeMove g pos.val with
    | error e => simp [h, toCoreRes] at hm
    | ok s => simp [h, toCoreRes] at hm; exact congrArg Except.ok hm
  unfold makeMove at hm'
  cases hs : boardStatus g.board with
  | Won _ => simp [hs] at hm'
  | Draw => simp [hs] at hm'
  | InProgress =>
    simp [hs] at hm'
    cases hg : getCell g.board pos.val with
    | none => simp [hg] at hm'
    | some c =>
      cases c with
      | Occupied _ => simp [hg] at hm'
      | Empty =>
        simp [hg] at hm'
        have hlt : pos.val < 9 := by
          unfold getCell at hg
          match h : pos.val with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
          | _ + 9 => simp [h] at hg
        cases hset : setCell g.board pos.val (.Occupied g.turn) with
        | none => simp [hset] at hm'
        | some nb =>
          simp [hset] at hm'
          subst hm'
          refine ⟨hlt, rfl, rfl, rfl, ?_, ?_⟩
          · match h : pos.val with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
              simp only [setCell, h] at hset
              injection hset with hnb
              subst hnb
              simp [getCell]
            | _ + 9 => omega
          · intro i hi
            match h : pos.val with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
              simp only [setCell, h] at hset
              injection hset with hnb
              subst hnb
              match i with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
                simp [getCell] at hi ⊢; try omega
              | _ + 9 => simp [getCell]
            | _ + 9 => omega

-- ----------------------------------------------------------------------------
-- Move completeness: legal moves are accepted, and every rejection is justified
-- ----------------------------------------------------------------------------

private theorem getCell_lt_of_some {b : Board} {n : Nat} {c : Cell}
    (h : getCell b n = some c) : n < 9 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
  | _ + 9 => simp [getCell] at h

private theorem ge9_of_getCell_none {b : Board} {n : Nat}
    (h : getCell b n = none) : n ≥ 9 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [getCell] at h
  | _ + 9 => omega

private theorem setCell_some_of_lt (b : Board) {n : Nat} (c : Cell) (h : n < 9) :
    ∃ nb, setCell b n c = some nb := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact ⟨_, rfl⟩
  | _ + 9 => omega

/-- Completeness: on an in-progress game, a move to an empty cell is always accepted.
    (Combined with `make_move_valid_updates_only_target_and_flips_turn`, the resulting
    state places the mover's mark at `pos`, leaves every other cell unchanged, and
    flips the turn.) -/
theorem make_move_accepts_legal (g : GameState) (pos : U8)
    (hprog : ttt_engine.status g = ok .InProgress)
    (hemp : ttt_engine.get_cell g.board pos = ok (.Some .Empty)) :
    ∃ g', ttt_engine.make_move g pos = ok (.Ok g') := by
  rw [status_refines] at hprog
  rw [get_cell_refines] at hemp
  have hs : boardStatus g.board = .InProgress := RustM.ok_injective hprog
  have hg : getCell g.board pos.val = some .Empty := by
    cases h : getCell g.board pos.val with
    | none => simp [h, toCoreOpt] at hemp
    | some c => simp [h, toCoreOpt] at hemp; exact congrArg some hemp
  obtain ⟨nb, hset⟩ :=
    setCell_some_of_lt g.board (.Occupied g.turn) (getCell_lt_of_some hg)
  refine ⟨{ board := nb, turn := otherPlayer g.turn }, ?_⟩
  rw [make_move_refines]
  simp [makeMove, hs, hg, hset, toCoreRes]

/-- Soundness of rejection: every error returned by `make_move` is justified by
    exactly the condition its name describes. No legal move is ever rejected. -/
theorem make_move_err_cases (g : GameState) (pos : U8) (e : MoveError)
    (h : ttt_engine.make_move g pos = ok (.Err e)) :
    (e = .GameAlreadyOver ∧ ttt_engine.status g ≠ ok .InProgress) ∨
    (e = .OutOfBounds ∧ ttt_engine.status g = ok .InProgress ∧ pos.val ≥ 9) ∨
    (e = .CellOccupied ∧ ttt_engine.status g = ok .InProgress ∧
      ∃ owner, ttt_engine.get_cell g.board pos = ok (.Some (.Occupied owner))) := by
  rw [make_move_refines] at h
  have h' : makeMove g pos.val = .error e := by
    cases hmm : makeMove g pos.val with
    | ok _ => simp [hmm, toCoreRes] at h
    | error e' => simp [hmm, toCoreRes] at h; exact congrArg Except.error h
  simp only [status_refines, get_cell_refines]
  unfold TttSpec.status
  unfold makeMove at h'
  cases hs : boardStatus g.board with
  | Won p =>
    simp [hs] at h'; subst h'
    left; exact ⟨rfl, by simp⟩
  | Draw =>
    simp [hs] at h'; subst h'
    left; exact ⟨rfl, by simp⟩
  | InProgress =>
    simp [hs] at h'
    cases hg : getCell g.board pos.val with
    | none =>
      simp [hg] at h'; subst h'
      right; left; exact ⟨rfl, rfl, ge9_of_getCell_none hg⟩
    | some c =>
      cases c with
      | Occupied o =>
        simp [hg] at h'; subst h'
        right; right; exact ⟨rfl, rfl, o, rfl⟩
      | Empty =>
        simp [hg] at h'
        obtain ⟨nb, hnb⟩ :=
          setCell_some_of_lt g.board (.Occupied g.turn) (getCell_lt_of_some hg)
        simp [hnb] at h'

-- ============================================================================
-- Theorem 3: Reachable-game invariants
-- ============================================================================

private theorem countPlayer_setCell_empty (b : Board) (pos : Nat) (p q : Player)
    (he : getCell b pos = some .Empty)
    (nb : Board) (hs : setCell b pos (.Occupied p) = some nb) :
    countPlayer nb q = countPlayer b q + if playerEq p q then 1 else 0 := by
  match pos with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    simp only [getCell] at he; injection he with hc
    simp only [setCell] at hs; injection hs with hnb
    subst hnb
    cases p <;> cases q <;> simp [countPlayer, isCellPlayer, playerEq, boolToNat, hc] <;> omega
  | _ + 9 => simp [getCell] at he

private theorem cell_count_disjoint (c : Cell) :
    boolToNat (isCellPlayer c .X) + boolToNat (isCellPlayer c .O) ≤ 1 := by
  cases c with
  | Empty => decide
  | Occupied p => cases p <;> decide

theorem occupiedCount_le_9 (b : Board) : occupiedCount b ≤ 9 := by
  unfold occupiedCount countPlayer
  have := cell_count_disjoint b.c0
  have := cell_count_disjoint b.c1
  have := cell_count_disjoint b.c2
  have := cell_count_disjoint b.c3
  have := cell_count_disjoint b.c4
  have := cell_count_disjoint b.c5
  have := cell_count_disjoint b.c6
  have := cell_count_disjoint b.c7
  have := cell_count_disjoint b.c8
  omega

theorem reachable_counts_invariant {g : GameState} (hr : Reachable g) :
    match g.turn with
    | .X => countPlayer g.board .X = countPlayer g.board .O
    | .O => countPlayer g.board .X = countPlayer g.board .O + 1 := by
  induction hr with
  | init hi =>
    rw [new_game_refines] at hi
    have hg := RustM.ok_injective hi
    subst hg
    rfl
  | @step gs gs' pos _ hm ih =>
    have ⟨_, hprog, hemp, _, _, _⟩ :=
      make_move_valid_updates_only_target_and_flips_turn gs gs' pos hm
    rw [make_move_refines] at hm
    have hm' : makeMove gs pos.val = .ok gs' := by
      cases h : makeMove gs pos.val with
      | error _ => simp [h, toCoreRes] at hm
      | ok s => simp [h, toCoreRes] at hm; exact congrArg Except.ok hm
    unfold makeMove at hm'
    simp [hprog, hemp] at hm'
    cases hset : setCell gs.board pos.val (.Occupied gs.turn) with
    | none => simp [hset] at hm'
    | some nb =>
      simp [hset] at hm'
      subst hm'
      have hx := countPlayer_setCell_empty gs.board pos.val gs.turn .X hemp nb hset
      have ho := countPlayer_setCell_empty gs.board pos.val gs.turn .O hemp nb hset
      cases htr : gs.turn <;> simp_all [otherPlayer, playerEq] <;> omega

theorem reachable_no_double_winner {g : GameState} (hr : Reachable g) :
    ¬ (hasWon g.board .X = true ∧ hasWon g.board .O = true) := by
  induction hr with
  | init hi =>
    rw [new_game_refines] at hi
    have hg := RustM.ok_injective hi
    subst hg
    decide
  | @step gs gs' pos _ hm _ =>
    intro ⟨hwx, hwo⟩
    have ⟨_, hprog, hemp, _, _, _⟩ :=
      make_move_valid_updates_only_target_and_flips_turn gs gs' pos hm
    rw [make_move_refines] at hm
    have hm' : makeMove gs pos.val = .ok gs' := by
      cases h : makeMove gs pos.val with
      | error _ => simp [h, toCoreRes] at hm
      | ok s => simp [h, toCoreRes] at hm; exact congrArg Except.ok hm
    unfold makeMove at hm'
    simp [hprog, hemp] at hm'
    cases hset : setCell gs.board pos.val (.Occupied gs.turn) with
    | none => simp [hset] at hm'
    | some nb =>
      simp [hset] at hm'
      subst hm'
      have hno_prev_x : hasWon gs.board .X = false := by
        unfold boardStatus winner at hprog
        cases h : hasWon gs.board .X <;> simp [h] at hprog
        rfl
      have hno_prev_o : hasWon gs.board .O = false := by
        unfold boardStatus winner at hprog
        cases hx : hasWon gs.board .X <;> cases ho : hasWon gs.board .O <;> simp [hx, ho] at hprog
        rfl
      have hkeep : ∀ (b nb : Board) (pos : Nat) (p q : Player),
          getCell b pos = some .Empty →
          setCell b pos (.Occupied p) = some nb →
          p ≠ q →
          hasWon nb q = hasWon b q := by
        intro b nb pos p q he hs hne
        match pos with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
          simp only [getCell] at he; injection he with hc
          simp only [setCell] at hs; injection hs with hnb
          subst hnb
          cases p <;> cases q <;> first | exact absurd rfl hne |
            simp [hasWon, lineWonBy, isCellPlayer, playerEq, hc]
        | _ + 9 => simp [getCell] at he
      cases ht : gs.turn with
      | X =>
        have hEq := hkeep gs.board nb pos.val .X .O hemp (by simpa [ht] using hset) (fun h => by cases h)
        rw [hEq, hno_prev_o] at hwo
        cases hwo
      | O =>
        have hEq := hkeep gs.board nb pos.val .O .X hemp (by simpa [ht] using hset) (fun h => by cases h)
        rw [hEq, hno_prev_x] at hwx
        cases hwx

theorem valid_move_increments_occupied_count (g g' : GameState) (pos : U8)
    (hm : ttt_engine.make_move g pos = ok (.Ok g')) :
    occupiedCount g'.board = occupiedCount g.board + 1 ∧
    occupiedCount g'.board ≤ 9 := by
  have ⟨_, hprog, hemp, _, _, _⟩ :=
    make_move_valid_updates_only_target_and_flips_turn g g' pos hm
  rw [make_move_refines] at hm
  have hm' : makeMove g pos.val = .ok g' := by
    cases h : makeMove g pos.val with
    | error _ => simp [h, toCoreRes] at hm
    | ok s => simp [h, toCoreRes] at hm; exact congrArg Except.ok hm
  unfold makeMove at hm'
  simp [hprog, hemp] at hm'
  cases hset : setCell g.board pos.val (.Occupied g.turn) with
  | none => simp [hset] at hm'
  | some nb =>
    simp [hset] at hm'
    subst hm'
    refine ⟨?_, occupiedCount_le_9 nb⟩
    unfold occupiedCount
    rw [countPlayer_setCell_empty g.board pos.val g.turn .X hemp nb hset,
        countPlayer_setCell_empty g.board pos.val g.turn .O hemp nb hset]
    cases g.turn <;> simp [playerEq] <;> omega

-- ============================================================================
-- Theorem 4: Win & Draw exactness
-- ============================================================================

private theorem lineWonBy_iff (a b c : Cell) (p : Player) :
    lineWonBy a b c p = true ↔
      a = .Occupied p ∧ b = .Occupied p ∧ c = .Occupied p := by
  have hc : ∀ x : Cell, isCellPlayer x p = true ↔ x = .Occupied p := by
    intro x; cases x with
    | Empty => simp [isCellPlayer]
    | Occupied q => cases q <;> cases p <;> simp [isCellPlayer, playerEq]
  simp only [lineWonBy, Bool.and_eq_true, hc, and_assoc]

theorem has_won_iff_owns_line (b : Board) (p : Player) :
    ttt_engine.has_won b p = ok true ↔ OwnsLine b p := by
  rw [has_won_refines]
  constructor
  · intro h
    have h' : hasWon b p = true := RustM.ok_injective h
    unfold hasWon at h'
    simp only [Bool.or_eq_true, lineWonBy_iff] at h'
    rcases h' with ((((((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩
    · exact ⟨0, 1, 2, by decide, congrArg some a, congrArg some b, congrArg some c⟩
    · exact ⟨3, 4, 5, by decide, congrArg some a, congrArg some b, congrArg some c⟩
    · exact ⟨6, 7, 8, by decide, congrArg some a, congrArg some b, congrArg some c⟩
    · exact ⟨0, 3, 6, by decide, congrArg some a, congrArg some b, congrArg some c⟩
    · exact ⟨1, 4, 7, by decide, congrArg some a, congrArg some b, congrArg some c⟩
    · exact ⟨2, 5, 8, by decide, congrArg some a, congrArg some b, congrArg some c⟩
    · exact ⟨0, 4, 8, by decide, congrArg some a, congrArg some b, congrArg some c⟩
    · exact ⟨2, 4, 6, by decide, congrArg some a, congrArg some b, congrArg some c⟩
  · rintro ⟨i, j, k, hmem, hi, hj, hk⟩
    apply congrArg ok
    unfold winningLines at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    unfold hasWon
    simp only [Bool.or_eq_true, lineWonBy_iff]
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals simp [getCell] at hi hj hk; simp [hi, hj, hk]

theorem reachable_winner_iff_owns_line {g : GameState} (hr : Reachable g) (p : Player) :
    ttt_engine.winner g.board = ok (.Some p) ↔ OwnsLine g.board p := by
  rw [winner_refines]
  have hno := reachable_no_double_winner hr
  constructor
  · intro h
    have hw : winner g.board = some p := by
      cases h' : winner g.board with
      | none => simp [h', toCoreOpt] at h
      | some q => simp [h', toCoreOpt] at h; exact congrArg some h
    unfold winner at hw
    cases hx : hasWon g.board .X with
    | true =>
      simp [hx] at hw; subst hw
      exact (has_won_iff_owns_line g.board .X).mp (by rw [has_won_refines, hx])
    | false =>
      cases ho : hasWon g.board .O with
      | true =>
        simp [hx, ho] at hw; subst hw
        exact (has_won_iff_owns_line g.board .O).mp (by rw [has_won_refines, ho])
      | false => simp [hx, ho] at hw
  · intro hown
    have hw := (has_won_iff_owns_line g.board p).mpr hown
    rw [has_won_refines] at hw
    have hp : hasWon g.board p = true := RustM.ok_injective hw
    cases p with
    | X => simp [winner, hp, toCoreOpt]
    | O =>
      have hnx : hasWon g.board .X = false := by
        cases hx : hasWon g.board .X with
        | true => exact absurd ⟨hx, hp⟩ hno
        | false => rfl
      simp [winner, hnx, hp, toCoreOpt]

theorem board_status_draw_iff_full_and_no_winner (b : Board) :
    ttt_engine.board_status b = ok .Draw ↔
      BoardFull b ∧ ttt_engine.winner b = ok .None := by
  rw [board_status_refines, winner_refines]
  have hfull_iff : isBoardFull b = true ↔ BoardFull b := by
    constructor
    · intro hf i hi
      unfold isBoardFull at hf
      simp only [Bool.and_eq_true, isOccupied] at hf
      match i with
      | 0 => cases hc : b.c0 with | Empty => simp [hc] at hf | Occupied p => exact ⟨p, by simp [getCell, hc]⟩
      | 1 => cases hc : b.c1 with | Empty => simp [hc] at hf | Occupied p => exact ⟨p, by simp [getCell, hc]⟩
      | 2 => cases hc : b.c2 with | Empty => simp [hc] at hf | Occupied p => exact ⟨p, by simp [getCell, hc]⟩
      | 3 => cases hc : b.c3 with | Empty => simp [hc] at hf | Occupied p => exact ⟨p, by simp [getCell, hc]⟩
      | 4 => cases hc : b.c4 with | Empty => simp [hc] at hf | Occupied p => exact ⟨p, by simp [getCell, hc]⟩
      | 5 => cases hc : b.c5 with | Empty => simp [hc] at hf | Occupied p => exact ⟨p, by simp [getCell, hc]⟩
      | 6 => cases hc : b.c6 with | Empty => simp [hc] at hf | Occupied p => exact ⟨p, by simp [getCell, hc]⟩
      | 7 => cases hc : b.c7 with | Empty => simp [hc] at hf | Occupied p => exact ⟨p, by simp [getCell, hc]⟩
      | 8 => cases hc : b.c8 with | Empty => simp [hc] at hf | Occupied p => exact ⟨p, by simp [getCell, hc]⟩
      | _ + 9 => omega
    · intro hf
      have h0 := hf 0 (by omega); have h1 := hf 1 (by omega); have h2 := hf 2 (by omega)
      have h3 := hf 3 (by omega); have h4 := hf 4 (by omega); have h5 := hf 5 (by omega)
      have h6 := hf 6 (by omega); have h7 := hf 7 (by omega); have h8 := hf 8 (by omega)
      rcases h0 with ⟨_, h0⟩; rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩
      rcases h3 with ⟨_, h3⟩; rcases h4 with ⟨_, h4⟩; rcases h5 with ⟨_, h5⟩
      rcases h6 with ⟨_, h6⟩; rcases h7 with ⟨_, h7⟩; rcases h8 with ⟨_, h8⟩
      simp [getCell] at h0 h1 h2 h3 h4 h5 h6 h7 h8
      simp [isBoardFull, isOccupied, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  unfold boardStatus
  cases hw : winner b with
  | some p => simp [toCoreOpt]
  | none =>
    cases hf : isBoardFull b with
    | true => simp [toCoreOpt, hfull_iff.mp hf]
    | false =>
      simp only [toCoreOpt, ↓reduceIte, RustM.ok.injEq, reduceCtorEq, false_iff, not_and]
      intro hbf; rw [hfull_iff.mpr hbf] at hf; cases hf

-- ============================================================================
-- Theorem 5: Unbeatable AI (kernel-checked, NO native_decide)
-- ============================================================================

private theorem isEmptyCell_of_isWinningMove {b : Board} {p : Player} {pos : Nat}
    (h : isWinningMove b p pos = true) : isEmptyCell b pos = true := by
  unfold isWinningMove at h; split at h <;> simp_all

private theorem isEmptyCell_of_isForkMove {b : Board} {p : Player} {pos : Nat}
    (h : isForkMove b p pos = true) : isEmptyCell b pos = true := by
  unfold isForkMove at h; split at h <;> simp_all

private theorem isEmptyCell_of_isSafeForcingMove {b : Board} {me opp : Player} {pos : Nat}
    (h : isSafeForcingMove b me opp pos = true) : isEmptyCell b pos = true := by
  unfold isSafeForcingMove at h; split at h <;> simp_all

private theorem find_winning_move_empty {b : Board} {p : Player} {pos : Nat}
    (h : findWinningMove b p = some pos) : pos < 9 ∧ isEmptyCell b pos = true := by
  unfold findWinningMove at h
  repeat (split at h <;> try (injection h with heq; subst heq; exact ⟨by omega, isEmptyCell_of_isWinningMove (by assumption)⟩))
  cases h

private theorem find_fork_move_empty {b : Board} {p : Player} {pos : Nat}
    (h : findForkMove b p = some pos) : pos < 9 ∧ isEmptyCell b pos = true := by
  unfold findForkMove at h
  repeat (split at h <;> try (injection h with heq; subst heq; exact ⟨by omega, isEmptyCell_of_isForkMove (by assumption)⟩))
  cases h

private theorem find_safe_forcing_move_empty {b : Board} {me opp : Player} {pos : Nat}
    (h : findSafeForcingMove b me opp = some pos) : pos < 9 ∧ isEmptyCell b pos = true := by
  unfold findSafeForcingMove at h
  repeat (split at h <;> try (injection h with heq; subst heq; exact ⟨by omega, isEmptyCell_of_isSafeForcingMove (by assumption)⟩))
  cases h

private theorem find_opposite_corner_empty {b : Board} {opp : Player} {pos : Nat}
    (h : findOppositeCorner b opp = some pos) : pos < 9 ∧ isEmptyCell b pos = true := by
  unfold findOppositeCorner at h
  repeat (split at h <;> try (injection h with heq; subst heq; exact ⟨by omega, by simp_all⟩))
  cases h

private theorem find_empty_corner_empty {b : Board} {pos : Nat}
    (h : findEmptyCorner b = some pos) : pos < 9 ∧ isEmptyCell b pos = true := by
  unfold findEmptyCorner at h
  repeat (split at h <;> try (injection h with heq; subst heq; exact ⟨by omega, by assumption⟩))
  cases h

private theorem find_empty_edge_empty {b : Board} {pos : Nat}
    (h : findEmptyEdge b = some pos) : pos < 9 ∧ isEmptyCell b pos = true := by
  unfold findEmptyEdge at h
  repeat (split at h <;> try (injection h with heq; subst heq; exact ⟨by omega, by assumption⟩))
  cases h

private theorem find_empty_if_not_full (b : Board) (h : isBoardFull b = false) :
    isEmptyCell b 4 = true ∨
    (∃ pos, findEmptyCorner b = some pos) ∨
    (∃ pos, findEmptyEdge b = some pos) := by
  unfold isBoardFull isOccupied at h
  cases h4 : b.c4 with
  | Empty => left; simp [isEmptyCell, getCell, h4]
  | Occupied _ =>
    cases h0 : b.c0 with
    | Empty => right; left; exact ⟨0, by simp [findEmptyCorner, isEmptyCell, getCell, h0]⟩
    | Occupied _ =>
      cases h2 : b.c2 with
      | Empty => right; left; exact ⟨2, by simp [findEmptyCorner, isEmptyCell, getCell, h0, h2]⟩
      | Occupied _ =>
        cases h6 : b.c6 with
        | Empty => right; left; exact ⟨6, by simp [findEmptyCorner, isEmptyCell, getCell, h0, h2, h6]⟩
        | Occupied _ =>
          cases h8 : b.c8 with
          | Empty => right; left; exact ⟨8, by simp [findEmptyCorner, isEmptyCell, getCell, h0, h2, h6, h8]⟩
          | Occupied _ =>
            cases h1 : b.c1 with
            | Empty => right; right; exact ⟨1, by simp [findEmptyEdge, isEmptyCell, getCell, h1]⟩
            | Occupied _ =>
              cases h3 : b.c3 with
              | Empty => right; right; exact ⟨3, by simp [findEmptyEdge, isEmptyCell, getCell, h1, h3]⟩
              | Occupied _ =>
                cases h5 : b.c5 with
                | Empty => right; right; exact ⟨5, by simp [findEmptyEdge, isEmptyCell, getCell, h1, h3, h5]⟩
                | Occupied _ =>
                  cases h7 : b.c7 with
                  | Empty => right; right; exact ⟨7, by simp [findEmptyEdge, isEmptyCell, getCell, h1, h3, h5, h7]⟩
                  | Occupied _ => simp [h0, h1, h2, h3, h4, h5, h6, h7, h8] at h

theorem choose_ai_move_legal_on_in_progress (g : GameState)
    (hprog : ttt_engine.status g = ok .InProgress) :
    ∃ (pos : U8) (g' : GameState),
      ttt_engine.choose_ai_move g = ok (.Some pos) ∧
      pos.val < 9 ∧
      ttt_engine.make_move g pos = ok (.Ok g') := by
  rw [status_refines] at hprog
  have hs : boardStatus g.board = .InProgress := RustM.ok_injective hprog
  have hnf : isBoardFull g.board = false := by
    unfold boardStatus at hs
    cases hw : winner g.board with
    | some _ => simp [hw] at hs
    | none => cases hf : isBoardFull g.board <;> simp [hw, hf] at hs; rfl
  have hex : ∃ n, chooseAiMove g = some n ∧ n < 9 ∧ isEmptyCell g.board n = true := by
    have hfb : ∃ n,
        (if isEmptyCell g.board 4 then some 4
         else match findOppositeCorner g.board (otherPlayer g.turn) with
           | some pos => some pos
           | none => match findEmptyCorner g.board with
             | some pos => some pos
             | none => findEmptyEdge g.board) = some n ∧ n < 9 ∧ isEmptyCell g.board n = true := by
      cases h4 : isEmptyCell g.board 4 with
      | true => exact ⟨4, rfl, by omega, h4⟩
      | false =>
        cases hoc : findOppositeCorner g.board (otherPlayer g.turn) with
        | some p => exact ⟨p, rfl, find_opposite_corner_empty hoc⟩
        | none =>
          cases hc : findEmptyCorner g.board with
          | some p => exact ⟨p, rfl, find_empty_corner_empty hc⟩
          | none =>
            rcases find_empty_if_not_full g.board hnf with h4' | ⟨p, hp⟩ | ⟨p, hp⟩
            · simp [h4] at h4'
            · simp [hc] at hp
            · exact ⟨p, hp, find_empty_edge_empty hp⟩
    unfold chooseAiMove
    simp only [hs]
    cases hw1 : findWinningMove g.board g.turn with
    | some p => exact ⟨p, rfl, find_winning_move_empty hw1⟩
    | none =>
      cases hw2 : findWinningMove g.board (otherPlayer g.turn) with
      | some p => exact ⟨p, rfl, find_winning_move_empty hw2⟩
      | none =>
        cases hf1 : findForkMove g.board g.turn with
        | some p => exact ⟨p, rfl, find_fork_move_empty hf1⟩
        | none =>
          by_cases h1 : countForkMoves g.board (otherPlayer g.turn) == 1
          · simp only [h1, ↓reduceIte]
            cases hf2 : findForkMove g.board (otherPlayer g.turn) with
            | some p => exact ⟨p, rfl, find_fork_move_empty hf2⟩
            | none => exact hfb
          · simp only [h1, ↓reduceIte]
            by_cases h2 : countForkMoves g.board (otherPlayer g.turn) ≥ 2
            · simp only [h2, ↓reduceIte]
              cases hsf : findSafeForcingMove g.board g.turn (otherPlayer g.turn) with
              | some p => exact ⟨p, rfl, find_safe_forcing_move_empty hsf⟩
              | none =>
                cases hf2 : findForkMove g.board (otherPlayer g.turn) with
                | some p => exact ⟨p, rfl, find_fork_move_empty hf2⟩
                | none => exact hfb
            · simp only [h2, ↓reduceIte]
              exact hfb
  rcases hex with ⟨n, hai, hlt, hemp⟩
  have hget : getCell g.board n = some .Empty := by
    unfold isEmptyCell at hemp
    cases hg : getCell g.board n with
    | none => simp [hg] at hemp
    | some c => cases c <;> simp [hg] at hemp; rfl
  have hset_some : ∃ nb, setCell g.board n (.Occupied g.turn) = some nb := by
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact ⟨_, rfl⟩
    | _ + 9 => omega
  rcases hset_some with ⟨nb, hset⟩
  refine ⟨u8OfNat n, { board := nb, turn := otherPlayer g.turn }, ?_, ?_, ?_⟩
  · rw [choose_ai_move_refines, hai]; rfl
  · rw [u8_val_ofNat_lt (by omega)]; exact hlt
  · rw [make_move_refines, u8_val_ofNat_lt (by omega)]
    simp [makeMove, hs, hget, hset, toCoreRes]

-- Computable game-tree checker proved sound w.r.t. `AiNeverLoses`
def checkAiNeverLoses (ai : Player) : Nat → GameState → Bool
  | 0, g =>
    match TttSpec.status g with
    | .Won p => !(playerEq p (otherPlayer ai))
    | .Draw => true
    | .InProgress => false
  | fuel + 1, g =>
    match TttSpec.status g with
    | .Won p => !(playerEq p (otherPlayer ai))
    | .Draw => true
    | .InProgress =>
      if playerEq g.turn ai then
        match chooseAiMove g with
        | none => false
        | some pos =>
          match makeMove g pos with
          | .error _ => false
          | .ok g' => checkAiNeverLoses ai fuel g'
      else
        let step (pos : Nat) : Bool :=
          match makeMove g pos with
          | .ok g' => checkAiNeverLoses ai fuel g'
          | .error _ => true
        step 0 && step 1 && step 2 && step 3 && step 4 && step 5 && step 6 && step 7 && step 8

private theorem ne_other_of_playerEq_false (p ai : Player)
    (h : playerEq p (otherPlayer ai) = false) : p ≠ otherPlayer ai := by
  cases p <;> cases ai <;> simp [playerEq, otherPlayer] at h ⊢

theorem checkAiNeverLoses_sound (ai : Player) :
    ∀ (fuel : Nat) (g : GameState),
      checkAiNeverLoses ai fuel g = true → AiNeverLoses ai fuel g
  | 0, g, h => by
    unfold checkAiNeverLoses at h
    unfold AiNeverLoses
    rw [status_refines]
    cases hs : TttSpec.status g with
    | Won p =>
      simp only [hs, Bool.not_eq_true'] at h
      exact Or.inl ⟨p, rfl, ne_other_of_playerEq_false p ai h⟩
    | Draw => exact Or.inr rfl
    | InProgress => simp [hs] at h
  | fuel + 1, g, h => by
    unfold checkAiNeverLoses at h
    unfold AiNeverLoses
    rw [status_refines]
    cases hs : TttSpec.status g with
    | Won p =>
      simp only [hs, Bool.not_eq_true'] at h
      exact Or.inl ⟨p, rfl, ne_other_of_playerEq_false p ai h⟩
    | Draw => exact Or.inr (Or.inl rfl)
    | InProgress =>
      simp only [hs] at h
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      cases hturn : playerEq g.turn ai with
      | true =>
        simp only [hturn, ↓reduceIte] at h ⊢
        cases hai : chooseAiMove g with
        | none => simp [hai] at h
        | some pos =>
          simp only [hai] at h
          cases hmm : makeMove g pos with
          | error _ => simp [hmm] at h
          | ok g' =>
            simp only [hmm] at h
            refine ⟨u8OfNat pos, g', ?_, ?_, checkAiNeverLoses_sound ai fuel g' h⟩
            · rw [choose_ai_move_refines, hai]; rfl
            · rw [make_move_refines]
              have hpos_lt : pos < 9 := by
                unfold makeMove at hmm
                cases hst : boardStatus g.board <;> simp [hst] at hmm
                cases hgc : getCell g.board pos with
                | none => simp [hgc] at hmm
                | some _ =>
                  unfold getCell at hgc
                  match pos with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
                  | _ + 9 => simp at hgc
              rw [u8_val_ofNat_lt (by omega), hmm]; rfl
      | false =>
        simp only [hturn, ↓reduceIte, Bool.false_eq_true] at h ⊢
        intro pos g' hm
        have ⟨hlt, _, _, _, _, _⟩ :=
          make_move_valid_updates_only_target_and_flips_turn g g' pos hm
        rw [make_move_refines] at hm
        have hm' : makeMove g pos.val = .ok g' := by
          cases h' : makeMove g pos.val with
          | error _ => simp [h', toCoreRes] at hm
          | ok s => simp [h', toCoreRes] at hm; exact congrArg Except.ok hm
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨s0, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩
        have hstep : checkAiNeverLoses ai fuel g' = true := by
          match hpv : pos.val with
          | 0 => simp [hpv] at hm'; simpa [hm'] using s0
          | 1 => simp [hpv] at hm'; simpa [hm'] using s1
          | 2 => simp [hpv] at hm'; simpa [hm'] using s2
          | 3 => simp [hpv] at hm'; simpa [hm'] using s3
          | 4 => simp [hpv] at hm'; simpa [hm'] using s4
          | 5 => simp [hpv] at hm'; simpa [hm'] using s5
          | 6 => simp [hpv] at hm'; simpa [hm'] using s6
          | 7 => simp [hpv] at hm'; simpa [hm'] using s7
          | 8 => simp [hpv] at hm'; simpa [hm'] using s8
          | _ + 9 => omega
        exact checkAiNeverLoses_sound ai fuel g' hstep

set_option maxHeartbeats 4000000 in
theorem ai_unbeatable_as_x : AiNeverLoses .X 9 newGame :=
  checkAiNeverLoses_sound .X 9 newGame (by decide)

set_option maxHeartbeats 4000000 in
theorem ai_unbeatable_as_o : AiNeverLoses .O 9 newGame :=
  checkAiNeverLoses_sound .O 9 newGame (by decide)

end TttProofs
