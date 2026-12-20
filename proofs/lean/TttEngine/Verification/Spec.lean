/-
  Human-auditable formal specification for `ttt-engine`.

  This module references the extracted types and functions from
  `TttEngine.Extraction` directly (`ttt_engine.Board`, `ttt_engine.GameState`,
  `ttt_engine.make_move`, `ttt_engine.choose_ai_move`, ...), so there is no
  type-translation gap between the specification and the extracted Rust code.
-/
import TttEngine.Extraction

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open ttt_engine

namespace TttSpec

-- ============================================================================
-- Pure computable reference definitions (using extracted ttt_engine types)
-- ============================================================================

def otherPlayer : Player → Player
  | .X => .O
  | .O => .X

def playerEq : Player → Player → Bool
  | .X, .X => true
  | .O, .O => true
  | _, _ => false

def cellEq : Cell → Cell → Bool
  | .Empty, .Empty => true
  | .Occupied a, .Occupied b => playerEq a b
  | _, _ => false

def statusEq : GameStatus → GameStatus → Bool
  | .InProgress, .InProgress => true
  | .Won a, .Won b => playerEq a b
  | .Draw, .Draw => true
  | _, _ => false

def moveErrorEq : MoveError → MoveError → Bool
  | .OutOfBounds, .OutOfBounds => true
  | .CellOccupied, .CellOccupied => true
  | .GameAlreadyOver, .GameAlreadyOver => true
  | _, _ => false

def emptyBoard : Board :=
  { c0 := .Empty, c1 := .Empty, c2 := .Empty
    c3 := .Empty, c4 := .Empty, c5 := .Empty
    c6 := .Empty, c7 := .Empty, c8 := .Empty }

def newGame : GameState :=
  { board := emptyBoard, turn := .X }

def getCell (b : Board) (pos : Nat) : Option Cell :=
  match pos with
  | 0 => some b.c0
  | 1 => some b.c1
  | 2 => some b.c2
  | 3 => some b.c3
  | 4 => some b.c4
  | 5 => some b.c5
  | 6 => some b.c6
  | 7 => some b.c7
  | 8 => some b.c8
  | _ => none

def setCell (b : Board) (pos : Nat) (c : Cell) : Option Board :=
  match pos with
  | 0 => some { b with c0 := c }
  | 1 => some { b with c1 := c }
  | 2 => some { b with c2 := c }
  | 3 => some { b with c3 := c }
  | 4 => some { b with c4 := c }
  | 5 => some { b with c5 := c }
  | 6 => some { b with c6 := c }
  | 7 => some { b with c7 := c }
  | 8 => some { b with c8 := c }
  | _ => none

def isEmptyCell (b : Board) (pos : Nat) : Bool :=
  match getCell b pos with
  | some .Empty => true
  | _ => false

def isCellPlayer (c : Cell) (p : Player) : Bool :=
  match c with
  | .Occupied owner => playerEq owner p
  | .Empty => false

def isOccupied (c : Cell) : Bool :=
  match c with
  | .Occupied _ => true
  | .Empty => false

def lineWonBy (a b c : Cell) (p : Player) : Bool :=
  isCellPlayer a p && isCellPlayer b p && isCellPlayer c p

/-- The 8 winning lines of Tic-Tac-Toe (3 rows, 3 columns, 2 diagonals). -/
def winningLines : List (Nat × Nat × Nat) :=
  [ (0, 1, 2), (3, 4, 5), (6, 7, 8)
  , (0, 3, 6), (1, 4, 7), (2, 5, 8)
  , (0, 4, 8), (2, 4, 6) ]

def hasWon (b : Board) (p : Player) : Bool :=
  lineWonBy b.c0 b.c1 b.c2 p
  || lineWonBy b.c3 b.c4 b.c5 p
  || lineWonBy b.c6 b.c7 b.c8 p
  || lineWonBy b.c0 b.c3 b.c6 p
  || lineWonBy b.c1 b.c4 b.c7 p
  || lineWonBy b.c2 b.c5 b.c8 p
  || lineWonBy b.c0 b.c4 b.c8 p
  || lineWonBy b.c2 b.c4 b.c6 p

def winner (b : Board) : Option Player :=
  if hasWon b .X then some .X
  else if hasWon b .O then some .O
  else none

def isBoardFull (b : Board) : Bool :=
  isOccupied b.c0 && isOccupied b.c1 && isOccupied b.c2
  && isOccupied b.c3 && isOccupied b.c4 && isOccupied b.c5
  && isOccupied b.c6 && isOccupied b.c7 && isOccupied b.c8

def boolToNat (v : Bool) : Nat := if v then 1 else 0

def countPlayer (b : Board) (p : Player) : Nat :=
  boolToNat (isCellPlayer b.c0 p)
  + boolToNat (isCellPlayer b.c1 p)
  + boolToNat (isCellPlayer b.c2 p)
  + boolToNat (isCellPlayer b.c3 p)
  + boolToNat (isCellPlayer b.c4 p)
  + boolToNat (isCellPlayer b.c5 p)
  + boolToNat (isCellPlayer b.c6 p)
  + boolToNat (isCellPlayer b.c7 p)
  + boolToNat (isCellPlayer b.c8 p)

def occupiedCount (b : Board) : Nat :=
  countPlayer b .X + countPlayer b .O

def boardStatus (b : Board) : GameStatus :=
  match winner b with
  | some p => .Won p
  | none => if isBoardFull b then .Draw else .InProgress

def status (g : GameState) : GameStatus :=
  boardStatus g.board

def makeMove (g : GameState) (pos : Nat) : Except MoveError GameState :=
  match boardStatus g.board with
  | .InProgress =>
    match getCell g.board pos with
    | none => .error .OutOfBounds
    | some (.Occupied _) => .error .CellOccupied
    | some .Empty =>
      match setCell g.board pos (.Occupied g.turn) with
      | some nextBoard => .ok { board := nextBoard, turn := otherPlayer g.turn }
      | none => .error .OutOfBounds
  | _ => .error .GameAlreadyOver

-- ============================================================================
-- Pure reference AI (Newell & Simon strategy)
-- ============================================================================

def isWinningMove (b : Board) (p : Player) (pos : Nat) : Bool :=
  if isEmptyCell b pos then
    match setCell b pos (.Occupied p) with
    | some nb => hasWon nb p
    | none => false
  else false

def findWinningMove (b : Board) (p : Player) : Option Nat :=
  if isWinningMove b p 0 then some 0
  else if isWinningMove b p 1 then some 1
  else if isWinningMove b p 2 then some 2
  else if isWinningMove b p 3 then some 3
  else if isWinningMove b p 4 then some 4
  else if isWinningMove b p 5 then some 5
  else if isWinningMove b p 6 then some 6
  else if isWinningMove b p 7 then some 7
  else if isWinningMove b p 8 then some 8
  else none

def countWinningMoves (b : Board) (p : Player) : Nat :=
  boolToNat (isWinningMove b p 0)
  + boolToNat (isWinningMove b p 1)
  + boolToNat (isWinningMove b p 2)
  + boolToNat (isWinningMove b p 3)
  + boolToNat (isWinningMove b p 4)
  + boolToNat (isWinningMove b p 5)
  + boolToNat (isWinningMove b p 6)
  + boolToNat (isWinningMove b p 7)
  + boolToNat (isWinningMove b p 8)

def isForkMove (b : Board) (p : Player) (pos : Nat) : Bool :=
  if isEmptyCell b pos then
    match setCell b pos (.Occupied p) with
    | some nb => countWinningMoves nb p ≥ 2
    | none => false
  else false

def findForkMove (b : Board) (p : Player) : Option Nat :=
  if isForkMove b p 0 then some 0
  else if isForkMove b p 1 then some 1
  else if isForkMove b p 2 then some 2
  else if isForkMove b p 3 then some 3
  else if isForkMove b p 4 then some 4
  else if isForkMove b p 5 then some 5
  else if isForkMove b p 6 then some 6
  else if isForkMove b p 7 then some 7
  else if isForkMove b p 8 then some 8
  else none

def countForkMoves (b : Board) (p : Player) : Nat :=
  boolToNat (isForkMove b p 0)
  + boolToNat (isForkMove b p 1)
  + boolToNat (isForkMove b p 2)
  + boolToNat (isForkMove b p 3)
  + boolToNat (isForkMove b p 4)
  + boolToNat (isForkMove b p 5)
  + boolToNat (isForkMove b p 6)
  + boolToNat (isForkMove b p 7)
  + boolToNat (isForkMove b p 8)

def isSafeForcingMove (b : Board) (me opp : Player) (pos : Nat) : Bool :=
  if isEmptyCell b pos then
    match setCell b pos (.Occupied me) with
    | some nb =>
      match findWinningMove nb me with
      | some reply => !(isForkMove nb opp reply)
      | none => false
    | none => false
  else false

def findSafeForcingMove (b : Board) (me opp : Player) : Option Nat :=
  if isSafeForcingMove b me opp 0 then some 0
  else if isSafeForcingMove b me opp 1 then some 1
  else if isSafeForcingMove b me opp 2 then some 2
  else if isSafeForcingMove b me opp 3 then some 3
  else if isSafeForcingMove b me opp 4 then some 4
  else if isSafeForcingMove b me opp 5 then some 5
  else if isSafeForcingMove b me opp 6 then some 6
  else if isSafeForcingMove b me opp 7 then some 7
  else if isSafeForcingMove b me opp 8 then some 8
  else none

def findOppositeCorner (b : Board) (opp : Player) : Option Nat :=
  if isCellPlayer b.c0 opp && isEmptyCell b 8 then some 8
  else if isCellPlayer b.c8 opp && isEmptyCell b 0 then some 0
  else if isCellPlayer b.c2 opp && isEmptyCell b 6 then some 6
  else if isCellPlayer b.c6 opp && isEmptyCell b 2 then some 2
  else none

def findEmptyCorner (b : Board) : Option Nat :=
  if isEmptyCell b 0 then some 0
  else if isEmptyCell b 2 then some 2
  else if isEmptyCell b 6 then some 6
  else if isEmptyCell b 8 then some 8
  else none

def findEmptyEdge (b : Board) : Option Nat :=
  if isEmptyCell b 1 then some 1
  else if isEmptyCell b 3 then some 3
  else if isEmptyCell b 5 then some 5
  else if isEmptyCell b 7 then some 7
  else none

def chooseAiMove (g : GameState) : Option Nat :=
  let b := g.board
  match boardStatus b with
  | .InProgress =>
    let me := g.turn
    let opp := otherPlayer me
    match findWinningMove b me with
    | some pos => some pos
    | none =>
      match findWinningMove b opp with
      | some pos => some pos
      | none =>
        match findForkMove b me with
        | some pos => some pos
        | none =>
          let oppForks := countForkMoves b opp
          let fallback :=
            if isEmptyCell b 4 then some 4
            else match findOppositeCorner b opp with
              | some pos => some pos
              | none => match findEmptyCorner b with
                | some pos => some pos
                | none => findEmptyEdge b
          if oppForks == 1 then
            match findForkMove b opp with
            | some pos => some pos
            | none => fallback
          else if oppForks ≥ 2 then
            match findSafeForcingMove b me opp with
            | some pos => some pos
            | none =>
              match findForkMove b opp with
              | some pos => some pos
              | none => fallback
          else fallback
  | _ => none

-- ============================================================================
-- Converters between Lean Option/Except/Nat and Aeneas core types/U8
-- ============================================================================

def toCoreOpt {α : Type} : Option α → core.option.Option α
  | none => .None
  | some x => .Some x

def toCoreRes {α ε : Type} : Except ε α → core.result.Result α ε
  | .ok x => .Ok x
  | .error e => .Err e

def u8OfNat (n : Nat) : U8 :=
  UScalar.ofNatCore (n % 256) (by simp [UScalarTy.numBits]; omega)

def toU8Opt : Option Nat → core.option.Option U8
  | none => .None
  | some n => .Some (u8OfNat n)

-- ============================================================================
-- Declarative specification predicates (directly on extracted ttt_engine)
-- ============================================================================

/-- Player `p` occupies all three squares of one of the 8 winning lines. -/
def OwnsLine (b : Board) (p : Player) : Prop :=
  ∃ i j k, (i, j, k) ∈ winningLines
    ∧ getCell b i = some (.Occupied p)
    ∧ getCell b j = some (.Occupied p)
    ∧ getCell b k = some (.Occupied p)

/-- Every square `0..8` is occupied by some player. -/
def BoardFull (b : Board) : Prop :=
  ∀ i, i < 9 → ∃ p, getCell b i = some (.Occupied p)

/-- States reachable from `ttt_engine.new_game` via legal `ttt_engine.make_move` calls. -/
inductive Reachable : GameState → Prop where
  | init {g : GameState} : ttt_engine.new_game = ok g → Reachable g
  | step {g g' : GameState} {pos : U8} :
      Reachable g →
      ttt_engine.make_move g pos = ok (.Ok g') →
      Reachable g'

/-- The extracted AI (`ttt_engine.choose_ai_move`) never loses from `g` within `fuel` plies
    against ANY sequence of legal opponent moves (`ttt_engine.make_move`), and never panics. -/
def AiNeverLoses (ai : Player) : Nat → GameState → Prop
  | 0, g =>
    (∃ p, ttt_engine.status g = ok (.Won p) ∧ p ≠ otherPlayer ai) ∨
    ttt_engine.status g = ok .Draw
  | fuel + 1, g =>
    (∃ p, ttt_engine.status g = ok (.Won p) ∧ p ≠ otherPlayer ai) ∨
    ttt_engine.status g = ok .Draw ∨
    (ttt_engine.status g = ok .InProgress ∧
      if playerEq g.turn ai then
        ∃ pos g',
          ttt_engine.choose_ai_move g = ok (.Some pos) ∧
          ttt_engine.make_move g pos = ok (.Ok g') ∧
          AiNeverLoses ai fuel g'
      else
        ∀ pos g',
          ttt_engine.make_move g pos = ok (.Ok g') →
          AiNeverLoses ai fuel g')

end TttSpec
