import WalkSI

open Shared

-- Table 1. A scan which fails to return to the smaller endpoint misses 11.
def sample : ℕ → ℕ × ℕ
  | 10 => (1,0)
  | 11 => (0,2)
  | 12 => (2,3)
  | 13 => (1,2)
  | _ => (4,5)

example : walk sample id 10 7 [0,1,2,3] (fun v =>
    match v with | 0 => 21 | 1 => 10 | 2 => 23 | _ => 12)
    = some [10,11,12] := by decide

example : walk sample id 10 4 [0,1,2,3] (fun _ => 0) = some [] := by decide
-- Two parallel edges do not give a decodable leaf.
example : walk (fun _ => (0,1)) id 10 4 [0,1] (fun _ => 21) = some [] := by decide
