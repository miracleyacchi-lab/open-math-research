import Product1009

namespace Friedland.Word.Multiplication.Solver
/-- Generate candidate inverses. Only the subsequent product test is trusted. -/
def lane (x i : ℕ) := (x >>> (48*i)) % 1024
def mask (k : ℕ) := 1023 * (((1 <<< (48*k))-1)/((1 <<< 48)-1))
def reduce (m x : ℕ) := x - 1009 * (((2128329*x) >>> 31) &&& m)
def inv (a : ℕ) := a^1007%1009

theorem reciprocal (u : ℕ) (hu : u ≤ 1008+1008*1008) :
    2128329*u/2^31=u/1009 := by
  change 2128329*u/2147483648=u/1009
  omega

def clear (m p j y : ℕ) := reduce m (y + ((1009-lane y j)%1009)*p)

def eliminate (m : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0,_,_,done => done.reverse
  | f+1,j,todo,done =>
    match todo.find? (fun x => lane x j != 0) with
    | none => []
    | some x =>
      let p := reduce m (inv (lane x j) * x)
      let F := clear m p j
      eliminate m f (j+1) ((todo.erase x).map F) (p::done.map F)

def candidate (n : ℕ) (rows : List ℕ) : Array ℕ :=
  ((eliminate (mask (n+n)) n 0
      (rows.zipWith (fun x j => x + (1 <<< (48*(n+j)))) (List.range n)) []).map
      (fun v => v >>> (48*n))).toArray

def vector : (n : ℕ) → (Fin n → F) → ℕ
  | 0,_ => 0
  | n+1,v => (v 0).val + (vector n (fun i => v i.succ) <<< 48)

def solve {n : ℕ} (A : M n) : M n :=
  let xs := candidate n (List.ofFn (fun i => vector n (A i)))
  fun i j => (lane (xs[i.val]?.getD 0) j.val : F)

def confirm {n : ℕ} (A : M n) := test A (solve A) 1

theorem checked {n : ℕ} (A : M n) (hn : n ≤ 2048) (h : confirm A=true) :
    A*solve A=1 := sound _ _ _ hn h

def trial : M 3 := fun i j => (((#[0,3,8,1,2,988,4,7,28]:Array ℕ)[i.val*3+j.val]?.getD 0 : ℕ) : F)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem trial_ok : confirm trial=true := by decide +kernel

end Friedland.Word.Multiplication.Solver
