import ResearchVerification.Friedland.SquareH2.PackedRowDigits1009

/-! Independently checked chunks of the exact packed row product.
No equality or rank computed outside Lean is accepted as an axiom. -/
namespace ResearchVerification.Friedland.SquareH2.PackedChunkedRows1009
open PackedRectangular1009

def dotList (b : ℕ) : List ℕ → ℕ → ℕ
  | [],_ => 0
  | u::us,v => (v%b)*u+dotList b us (v/b)

theorem dotList_eq (b n v : ℕ) (u : Fin n → ℕ) :
    dotList b (List.ofFn u) v=PackedRowDigits1009.dotDigits b n v u := by
  induction n generalizing v with
  | zero => simp [dotList,PackedRowDigits1009.dotDigits]
  | succ n ih =>
    rw [List.ofFn_succ,dotList,PackedRowDigits1009.dotDigits,ih]

theorem dotList_append (b : ℕ) (xs ys : List ℕ) (v : ℕ) :
    dotList b (xs++ys) v =
      dotList b xs v + dotList b ys (v / b^xs.length) := by
  induction xs generalizing v with
  | nil => simp [dotList]
  | cons a xs ih =>
    simp only [List.cons_append,dotList,List.length_cons,ih]
    rw [Nat.div_div_eq_div_mul,pow_succ',Nat.add_assoc]

theorem append_value (b : ℕ) (xs ys : List ℕ) (v w h t : ℕ)
    (hw : v / b^xs.length=w) (hh : dotList b xs v=h)
    (ht : dotList b ys w=t) :
    dotList b (xs++ys) v=h+t := by
  rw [dotList_append,hw,hh,ht]

theorem ofFn_getD (n : ℕ) (a : Array ℕ) (hs : a.size=n) :
    List.ofFn (fun i : Fin n => a[i.val]?.getD 0)=a.toList := by
  apply List.ext_getElem
  · simpa using hs.symm
  · intro i hi _
    have hi' : i<n := by simpa only [List.length_ofFn] using hi
    have hsize : i<a.size := by simpa only [hs] using hi'
    rw [List.getElem_ofFn,Array.getElem_toList]
    simp [hsize]

theorem rowSum_eq {n : ℕ} (rows : Array ℕ) (code : Fin n → ℕ)
    (i : Fin n) (cs : List ℕ) (hc : List.ofFn code=cs) :
    rowSum (packedMatrix rows) code i=dotList 1009 cs (rows[i.val]?.getD 0) := by
  rw [PackedRowDigits1009.rowSum_eq,← dotList_eq,hc]

#print axioms dotList_append
#print axioms append_value
#print axioms rowSum_eq
end ResearchVerification.Friedland.SquareH2.PackedChunkedRows1009
