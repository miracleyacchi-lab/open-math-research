import Digits
namespace Friedland.Word

def low (n : ℕ) := pack n (fun _ => 8191)
def small (n : ℕ) := pack n (fun _ => 3)
def full (n : ℕ) := pack n (fun _ => B-1)
def mark (j : ℕ) := (B-1) <<< (39*j)
def fold (n x : ℕ) := (x &&& low n) + ((x >>> 13) &&& low n) + ((x >>> 26) &&& low n)
def zeros (n x : ℕ) : Bool := x == 8191 * (((x + small n) >>> 13) &&& small n)

def pick : List ℕ → ℕ → ℕ
  | [],_ => 0
  | a::_,0 => a
  | _::r,k+1 => pick r k

def comb (xs : List ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,w => comb xs d (w / 4194304) + (w%8192)*pick xs (w/8192%512)

structure Step where
  idx : ℕ
  col : ℕ
  len : ℕ
  code : ℕ

def run (n : ℕ) (row : ℕ → ℕ) : List Step → List ℕ → ℕ → Bool
  | [],_,m => m == full n
  | s::ss,xs,m =>
    let x := fold n (row s.idx + comb xs s.len s.code)
    decide (s.col < n) && decide (s.len ≤ 512) && zeros n (x &&& m) &&
    (digit x s.col % 8191 != 0) && run n row ss (x::xs) (m ||| mark s.col)
end Friedland.Word
