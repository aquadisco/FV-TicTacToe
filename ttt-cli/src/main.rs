use std::io::{self, Write};
use ttt_engine::{
    choose_ai_move, get_cell, make_move, new_game, player_eq, status, Board, Cell, GameState,
    GameStatus, MoveError, Player,
};

fn cell_char(b: Board, pos: u8) -> char {
    match get_cell(b, pos) {
        Some(Cell::Occupied(Player::X)) => 'X',
        Some(Cell::Occupied(Player::O)) => 'O',
        Some(Cell::Empty) => (b'0' + pos) as char,
        None => '?',
    }
}

fn player_name(p: Player) -> &'static str {
    match p {
        Player::X => "X",
        Player::O => "O",
    }
}

fn print_board(b: Board) {
    println!();
    println!(" {} | {} | {}", cell_char(b, 0), cell_char(b, 1), cell_char(b, 2));
    println!("---+---+---");
    println!(" {} | {} | {}", cell_char(b, 3), cell_char(b, 4), cell_char(b, 5));
    println!("---+---+---");
    println!(" {} | {} | {}", cell_char(b, 6), cell_char(b, 7), cell_char(b, 8));
    println!();
}

fn read_line(prompt: &str) -> String {
    print!("{}", prompt);
    let _ = io::stdout().flush();
    let mut input = String::new();
    let _ = io::stdin().read_line(&mut input);
    input.trim().to_string()
}

fn choose_mode() -> Option<Player> {
    println!("Tic-Tac-Toe (Unverified CLI shell over verified ttt-engine)");
    println!("  1. Play vs AI (you are X, AI is O)");
    println!("  2. Play vs AI (you are O, AI is X)");
    println!("  3. Two-player local");
    loop {
        match read_line("Select mode [1-3]: ").as_str() {
            "1" => return Some(Player::O),
            "2" => return Some(Player::X),
            "3" => return None,
            _ => println!("Please enter 1, 2, or 3."),
        }
    }
}

fn main() {
    let ai_player = choose_mode();
    let mut game: GameState = new_game();

    loop {
        print_board(game.board);
        match status(game) {
            GameStatus::Won(p) => {
                println!("Player {} wins!", player_name(p));
                break;
            }
            GameStatus::Draw => {
                println!("It's a draw!");
                break;
            }
            GameStatus::InProgress => {
                let is_ai_turn = match ai_player {
                    Some(ai) => player_eq(game.turn, ai),
                    None => false,
                };
                if is_ai_turn {
                    match choose_ai_move(game) {
                        Some(pos) => {
                            println!("AI ({}) plays {}.", player_name(game.turn), pos);
                            match make_move(game, pos) {
                                Ok(next) => game = next,
                                Err(_) => {
                                    println!("Unexpected AI move error.");
                                    break;
                                }
                            }
                        }
                        None => {
                            println!("AI returned no move.");
                            break;
                        }
                    }
                } else {
                    let raw = read_line(&format!("Player {} move (0-8, or q to quit): ", player_name(game.turn)));
                    if raw == "q" || raw == "Q" {
                        println!("Goodbye!");
                        break;
                    }
                    match raw.parse::<u8>() {
                        Ok(pos) => match make_move(game, pos) {
                            Ok(next) => game = next,
                            Err(MoveError::OutOfBounds) => println!("Invalid cell: choose 0 through 8."),
                            Err(MoveError::CellOccupied) => println!("Cell {} is already occupied.", pos),
                            Err(MoveError::GameAlreadyOver) => println!("Game is already over."),
                        },
                        Err(_) => println!("Please enter a number from 0 to 8."),
                    }
                }
            }
        }
    }
}
