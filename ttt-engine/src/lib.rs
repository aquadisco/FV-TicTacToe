#![forbid(unsafe_code)]

#[derive(Clone, Copy)]
pub enum Player {
    X,
    O,
}

#[derive(Clone, Copy)]
pub enum Cell {
    Empty,
    Occupied(Player),
}

#[derive(Clone, Copy)]
pub struct Board {
    pub c0: Cell,
    pub c1: Cell,
    pub c2: Cell,
    pub c3: Cell,
    pub c4: Cell,
    pub c5: Cell,
    pub c6: Cell,
    pub c7: Cell,
    pub c8: Cell,
}

#[derive(Clone, Copy)]
pub enum GameStatus {
    InProgress,
    Won(Player),
    Draw,
}

#[derive(Clone, Copy)]
pub enum MoveError {
    OutOfBounds,
    CellOccupied,
    GameAlreadyOver,
}

#[derive(Clone, Copy)]
pub struct GameState {
    pub board: Board,
    pub turn: Player,
}

pub fn other_player(p: Player) -> Player {
    match p {
        Player::X => Player::O,
        Player::O => Player::X,
    }
}

pub fn player_eq(a: Player, b: Player) -> bool {
    match (a, b) {
        (Player::X, Player::X) => true,
        (Player::O, Player::O) => true,
        _ => false,
    }
}

pub fn cell_eq(a: Cell, b: Cell) -> bool {
    match (a, b) {
        (Cell::Empty, Cell::Empty) => true,
        (Cell::Occupied(pa), Cell::Occupied(pb)) => player_eq(pa, pb),
        _ => false,
    }
}

pub fn status_eq(a: GameStatus, b: GameStatus) -> bool {
    match (a, b) {
        (GameStatus::InProgress, GameStatus::InProgress) => true,
        (GameStatus::Won(pa), GameStatus::Won(pb)) => player_eq(pa, pb),
        (GameStatus::Draw, GameStatus::Draw) => true,
        _ => false,
    }
}

pub fn move_error_eq(a: MoveError, b: MoveError) -> bool {
    match (a, b) {
        (MoveError::OutOfBounds, MoveError::OutOfBounds) => true,
        (MoveError::CellOccupied, MoveError::CellOccupied) => true,
        (MoveError::GameAlreadyOver, MoveError::GameAlreadyOver) => true,
        _ => false,
    }
}

pub fn empty_board() -> Board {
    Board {
        c0: Cell::Empty,
        c1: Cell::Empty,
        c2: Cell::Empty,
        c3: Cell::Empty,
        c4: Cell::Empty,
        c5: Cell::Empty,
        c6: Cell::Empty,
        c7: Cell::Empty,
        c8: Cell::Empty,
    }
}

pub fn new_game() -> GameState {
    GameState {
        board: empty_board(),
        turn: Player::X,
    }
}

pub fn get_cell(b: Board, pos: u8) -> Option<Cell> {
    match pos {
        0 => Some(b.c0),
        1 => Some(b.c1),
        2 => Some(b.c2),
        3 => Some(b.c3),
        4 => Some(b.c4),
        5 => Some(b.c5),
        6 => Some(b.c6),
        7 => Some(b.c7),
        8 => Some(b.c8),
        _ => None,
    }
}

pub fn set_cell(b: Board, pos: u8, cell: Cell) -> Option<Board> {
    match pos {
        0 => Some(Board { c0: cell, ..b }),
        1 => Some(Board { c1: cell, ..b }),
        2 => Some(Board { c2: cell, ..b }),
        3 => Some(Board { c3: cell, ..b }),
        4 => Some(Board { c4: cell, ..b }),
        5 => Some(Board { c5: cell, ..b }),
        6 => Some(Board { c6: cell, ..b }),
        7 => Some(Board { c7: cell, ..b }),
        8 => Some(Board { c8: cell, ..b }),
        _ => None,
    }
}

pub fn is_empty_cell(b: Board, pos: u8) -> bool {
    match get_cell(b, pos) {
        Some(Cell::Empty) => true,
        _ => false,
    }
}

pub fn is_cell_player(c: Cell, p: Player) -> bool {
    match c {
        Cell::Occupied(owner) => player_eq(owner, p),
        Cell::Empty => false,
    }
}

pub fn line_won_by(a: Cell, b: Cell, c: Cell, p: Player) -> bool {
    is_cell_player(a, p) && is_cell_player(b, p) && is_cell_player(c, p)
}

pub fn has_won(b: Board, p: Player) -> bool {
    // 3 rows
    line_won_by(b.c0, b.c1, b.c2, p)
        || line_won_by(b.c3, b.c4, b.c5, p)
        || line_won_by(b.c6, b.c7, b.c8, p)
        // 3 columns
        || line_won_by(b.c0, b.c3, b.c6, p)
        || line_won_by(b.c1, b.c4, b.c7, p)
        || line_won_by(b.c2, b.c5, b.c8, p)
        // 2 diagonals
        || line_won_by(b.c0, b.c4, b.c8, p)
        || line_won_by(b.c2, b.c4, b.c6, p)
}

pub fn winner(b: Board) -> Option<Player> {
    if has_won(b, Player::X) {
        Some(Player::X)
    } else if has_won(b, Player::O) {
        Some(Player::O)
    } else {
        None
    }
}

fn is_occupied(c: Cell) -> bool {
    match c {
        Cell::Occupied(_) => true,
        Cell::Empty => false,
    }
}

pub fn is_board_full(b: Board) -> bool {
    is_occupied(b.c0)
        && is_occupied(b.c1)
        && is_occupied(b.c2)
        && is_occupied(b.c3)
        && is_occupied(b.c4)
        && is_occupied(b.c5)
        && is_occupied(b.c6)
        && is_occupied(b.c7)
        && is_occupied(b.c8)
}

fn bool_to_u8(v: bool) -> u8 {
    if v {
        1
    } else {
        0
    }
}

pub fn count_player(b: Board, p: Player) -> u8 {
    bool_to_u8(is_cell_player(b.c0, p))
        + bool_to_u8(is_cell_player(b.c1, p))
        + bool_to_u8(is_cell_player(b.c2, p))
        + bool_to_u8(is_cell_player(b.c3, p))
        + bool_to_u8(is_cell_player(b.c4, p))
        + bool_to_u8(is_cell_player(b.c5, p))
        + bool_to_u8(is_cell_player(b.c6, p))
        + bool_to_u8(is_cell_player(b.c7, p))
        + bool_to_u8(is_cell_player(b.c8, p))
}

pub fn board_status(b: Board) -> GameStatus {
    match winner(b) {
        Some(p) => GameStatus::Won(p),
        None => {
            if is_board_full(b) {
                GameStatus::Draw
            } else {
                GameStatus::InProgress
            }
        }
    }
}

pub fn status(g: GameState) -> GameStatus {
    board_status(g.board)
}

pub fn make_move(g: GameState, pos: u8) -> Result<GameState, MoveError> {
    match board_status(g.board) {
        GameStatus::InProgress => match get_cell(g.board, pos) {
            None => Err(MoveError::OutOfBounds),
            Some(Cell::Occupied(_)) => Err(MoveError::CellOccupied),
            Some(Cell::Empty) => match set_cell(g.board, pos, Cell::Occupied(g.turn)) {
                Some(next_board) => Ok(GameState {
                    board: next_board,
                    turn: other_player(g.turn),
                }),
                None => Err(MoveError::OutOfBounds),
            },
        },
        _ => Err(MoveError::GameAlreadyOver),
    }
}

// ============================================================================
// Unbeatable AI (pure non-recursive Newell & Simon strategy)
// ============================================================================

pub fn is_winning_move(b: Board, p: Player, pos: u8) -> bool {
    if is_empty_cell(b, pos) {
        match set_cell(b, pos, Cell::Occupied(p)) {
            Some(next_b) => has_won(next_b, p),
            None => false,
        }
    } else {
        false
    }
}

pub fn find_winning_move(b: Board, p: Player) -> Option<u8> {
    if is_winning_move(b, p, 0) {
        Some(0)
    } else if is_winning_move(b, p, 1) {
        Some(1)
    } else if is_winning_move(b, p, 2) {
        Some(2)
    } else if is_winning_move(b, p, 3) {
        Some(3)
    } else if is_winning_move(b, p, 4) {
        Some(4)
    } else if is_winning_move(b, p, 5) {
        Some(5)
    } else if is_winning_move(b, p, 6) {
        Some(6)
    } else if is_winning_move(b, p, 7) {
        Some(7)
    } else if is_winning_move(b, p, 8) {
        Some(8)
    } else {
        None
    }
}

pub fn count_winning_moves(b: Board, p: Player) -> u8 {
    bool_to_u8(is_winning_move(b, p, 0))
        + bool_to_u8(is_winning_move(b, p, 1))
        + bool_to_u8(is_winning_move(b, p, 2))
        + bool_to_u8(is_winning_move(b, p, 3))
        + bool_to_u8(is_winning_move(b, p, 4))
        + bool_to_u8(is_winning_move(b, p, 5))
        + bool_to_u8(is_winning_move(b, p, 6))
        + bool_to_u8(is_winning_move(b, p, 7))
        + bool_to_u8(is_winning_move(b, p, 8))
}

pub fn is_fork_move(b: Board, p: Player, pos: u8) -> bool {
    if is_empty_cell(b, pos) {
        match set_cell(b, pos, Cell::Occupied(p)) {
            Some(next_b) => count_winning_moves(next_b, p) >= 2,
            None => false,
        }
    } else {
        false
    }
}

pub fn find_fork_move(b: Board, p: Player) -> Option<u8> {
    if is_fork_move(b, p, 0) {
        Some(0)
    } else if is_fork_move(b, p, 1) {
        Some(1)
    } else if is_fork_move(b, p, 2) {
        Some(2)
    } else if is_fork_move(b, p, 3) {
        Some(3)
    } else if is_fork_move(b, p, 4) {
        Some(4)
    } else if is_fork_move(b, p, 5) {
        Some(5)
    } else if is_fork_move(b, p, 6) {
        Some(6)
    } else if is_fork_move(b, p, 7) {
        Some(7)
    } else if is_fork_move(b, p, 8) {
        Some(8)
    } else {
        None
    }
}

pub fn count_fork_moves(b: Board, p: Player) -> u8 {
    bool_to_u8(is_fork_move(b, p, 0))
        + bool_to_u8(is_fork_move(b, p, 1))
        + bool_to_u8(is_fork_move(b, p, 2))
        + bool_to_u8(is_fork_move(b, p, 3))
        + bool_to_u8(is_fork_move(b, p, 4))
        + bool_to_u8(is_fork_move(b, p, 5))
        + bool_to_u8(is_fork_move(b, p, 6))
        + bool_to_u8(is_fork_move(b, p, 7))
        + bool_to_u8(is_fork_move(b, p, 8))
}

pub fn is_safe_forcing_move(b: Board, me: Player, opp: Player, pos: u8) -> bool {
    if is_empty_cell(b, pos) {
        match set_cell(b, pos, Cell::Occupied(me)) {
            Some(next_b) => match find_winning_move(next_b, me) {
                Some(reply) => !is_fork_move(next_b, opp, reply),
                None => false,
            },
            None => false,
        }
    } else {
        false
    }
}

pub fn find_safe_forcing_move(b: Board, me: Player, opp: Player) -> Option<u8> {
    if is_safe_forcing_move(b, me, opp, 0) {
        Some(0)
    } else if is_safe_forcing_move(b, me, opp, 1) {
        Some(1)
    } else if is_safe_forcing_move(b, me, opp, 2) {
        Some(2)
    } else if is_safe_forcing_move(b, me, opp, 3) {
        Some(3)
    } else if is_safe_forcing_move(b, me, opp, 4) {
        Some(4)
    } else if is_safe_forcing_move(b, me, opp, 5) {
        Some(5)
    } else if is_safe_forcing_move(b, me, opp, 6) {
        Some(6)
    } else if is_safe_forcing_move(b, me, opp, 7) {
        Some(7)
    } else if is_safe_forcing_move(b, me, opp, 8) {
        Some(8)
    } else {
        None
    }
}

fn find_opposite_corner(b: Board, opp: Player) -> Option<u8> {
    if is_cell_player(b.c0, opp) && is_empty_cell(b, 8) {
        Some(8)
    } else if is_cell_player(b.c8, opp) && is_empty_cell(b, 0) {
        Some(0)
    } else if is_cell_player(b.c2, opp) && is_empty_cell(b, 6) {
        Some(6)
    } else if is_cell_player(b.c6, opp) && is_empty_cell(b, 2) {
        Some(2)
    } else {
        None
    }
}

fn find_empty_corner(b: Board) -> Option<u8> {
    if is_empty_cell(b, 0) {
        Some(0)
    } else if is_empty_cell(b, 2) {
        Some(2)
    } else if is_empty_cell(b, 6) {
        Some(6)
    } else if is_empty_cell(b, 8) {
        Some(8)
    } else {
        None
    }
}

fn find_empty_edge(b: Board) -> Option<u8> {
    if is_empty_cell(b, 1) {
        Some(1)
    } else if is_empty_cell(b, 3) {
        Some(3)
    } else if is_empty_cell(b, 5) {
        Some(5)
    } else if is_empty_cell(b, 7) {
        Some(7)
    } else {
        None
    }
}

pub fn choose_ai_move(g: GameState) -> Option<u8> {
    let b = g.board;
    match board_status(b) {
        GameStatus::InProgress => {
            let me = g.turn;
            let opp = other_player(me);
            // 1. Win immediately
            if let Some(pos) = find_winning_move(b, me) {
                return Some(pos);
            }
            // 2. Block opponent win
            if let Some(pos) = find_winning_move(b, opp) {
                return Some(pos);
            }
            // 3. Create a fork
            if let Some(pos) = find_fork_move(b, me) {
                return Some(pos);
            }
            // 4. Block opponent fork
            let opp_forks = count_fork_moves(b, opp);
            if opp_forks == 1 {
                if let Some(pos) = find_fork_move(b, opp) {
                    return Some(pos);
                }
            } else if opp_forks >= 2 {
                if let Some(pos) = find_safe_forcing_move(b, me, opp) {
                    return Some(pos);
                }
                if let Some(pos) = find_fork_move(b, opp) {
                    return Some(pos);
                }
            }
            // 5. Center
            if is_empty_cell(b, 4) {
                return Some(4);
            }
            // 6. Opposite corner
            if let Some(pos) = find_opposite_corner(b, opp) {
                return Some(pos);
            }
            // 7. Empty corner
            if let Some(pos) = find_empty_corner(b) {
                return Some(pos);
            }
            // 8. Empty edge
            find_empty_edge(b)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_ai_never_loses(g: GameState, ai: Player) -> (bool, usize) {
        match status(g) {
            GameStatus::Won(p) => (!player_eq(p, other_player(ai)), 1),
            GameStatus::Draw => (true, 1),
            GameStatus::InProgress => {
                if player_eq(g.turn, ai) {
                    match choose_ai_move(g) {
                        None => (false, 1),
                        Some(pos) => match make_move(g, pos) {
                            Err(_) => (false, 1),
                            Ok(next) => check_ai_never_loses(next, ai),
                        },
                    }
                } else {
                    let mut total = 1usize;
                    for pos in 0u8..9u8 {
                        if let Ok(next) = make_move(g, pos) {
                            let (ok, n) = check_ai_never_loses(next, ai);
                            total += n;
                            if !ok {
                                return (false, total);
                            }
                        }
                    }
                    (true, total)
                }
            }
        }
    }

    #[test]
    fn move_validation_and_bounds() {
        let g = new_game();
        assert!(move_error_eq(
            make_move(g, 9).err().unwrap(),
            MoveError::OutOfBounds
        ));
        assert!(move_error_eq(
            make_move(g, 255).err().unwrap(),
            MoveError::OutOfBounds
        ));
        let g1 = make_move(g, 4).ok().unwrap();
        assert!(move_error_eq(
            make_move(g1, 4).err().unwrap(),
            MoveError::CellOccupied
        ));
        assert!(player_eq(g1.turn, Player::O));
    }

    #[test]
    fn win_and_game_over_rejection() {
        let g = new_game();
        let g = make_move(g, 0).ok().unwrap(); // X
        let g = make_move(g, 3).ok().unwrap(); // O
        let g = make_move(g, 1).ok().unwrap(); // X
        let g = make_move(g, 4).ok().unwrap(); // O
        let g = make_move(g, 2).ok().unwrap(); // X wins top row
        assert!(status_eq(status(g), GameStatus::Won(Player::X)));
        assert!(move_error_eq(
            make_move(g, 8).err().unwrap(),
            MoveError::GameAlreadyOver
        ));
        assert!(choose_ai_move(g).is_none());
    }

    #[test]
    fn draw_detection() {
        // X O X / X X O / O X O
        let moves = [0u8, 1, 2, 5, 3, 6, 4, 8, 7];
        let mut g = new_game();
        for m in moves {
            g = make_move(g, m).ok().unwrap();
        }
        assert!(status_eq(status(g), GameStatus::Draw));
        assert!(choose_ai_move(g).is_none());
    }

    #[test]
    fn ai_unbeatable_as_x_and_o() {
        let (ok_x, nodes_x) = check_ai_never_loses(new_game(), Player::X);
        let (ok_o, nodes_o) = check_ai_never_loses(new_game(), Player::O);
        assert!(ok_x, "AI lost as X (checked {} nodes)", nodes_x);
        assert!(ok_o, "AI lost as O (checked {} nodes)", nodes_o);
    }
}
