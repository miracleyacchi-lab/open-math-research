import H3Steps
namespace FACombo.Binary
variable {a b q : ℕ}

def eliminateOne (i p y : ℕ) : ℕ := if y.testBit i then y ^^^ p else y

def sweep : ℕ → ℕ → List ℕ → Bool
  | 0,_,_ => true
  | _+1,_,[] => false
  | n+1,i,p::ys =>
    if p &&& (2^(i+1)-1) == 2^i then
      sweep n (i+1) (ys.map (eliminateOne i p))
    else false

lemma nullStep {f : Fin q → Mat a b 2} {x : ℕ} {xs : List ℕ}
    (hx : nulls f (x::xs)) (i : ℕ) : nulls f (xs.map (eliminateOne i x)) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  have a0 := hx x (List.mem_cons_self ..)
  have b0 := hx y (List.mem_cons_of_mem _ hy)
  unfold eliminateOne
  split
  · rw [dot_xor,b0,a0,zero_add]
  · exact b0

lemma pivotRow {f : Fin q → Mat a b 2} {i x : Nat}
    (hx : dot f x = 0) (h : x &&& (2^(i+1)-1) = 2^i)
    (hnext : Below f (i+1)) : Below f i := by
  have eq : dot f (2^i) = dot f x := by
    rw [← h,dot,dot]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : i+1 ≤ t.val*(b*a)+(j.val*a+u.val)
    · rw [hnext t j u hu,mul_zero,mul_zero]
    · simp only [bit,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,
        decide_eq_true (Nat.lt_of_not_ge hu),Bool.true_and]
  intro t j u hu
  rcases hu.eq_or_lt with hu|hu
  · rw [hu] at eq
    rw [← dot_unit f u j t,row,rep_one _ _ _ _ u.isLt j.isLt,
       rep_one _ _ _ _ (off u j) t.isLt,eq]
    exact hx
  · exact hnext t j u hu

theorem sweepSound (n i : ℕ) (xs : List ℕ) (f : Fin q → Mat a b 2)
    (hx : nulls f xs) (e : i+n=q*(b*a)) (h : sweep n i xs = true) :
    Below f i := by
  induction n generalizing xs i with
  | zero =>
    intro t j u hu
    have hi := off (⟨j.val*a+u.val,off u j⟩ : Fin (b*a)) t
    exact (not_le.mpr hi (by simpa [←e] using hu)).elim
  | succ n ih =>
    cases xs with
    | nil => simp [sweep] at h
    | cons p ys =>
      rw [sweep] at h
      split at h
      · rename_i hp
        exact pivotRow (hx p (List.mem_cons_self ..)) (beq_iff_eq.mp hp)
          (ih (i+1) _ (nullStep hx i) (by omega) h)
      · contradiction

theorem sweepPart {r k : ℕ} (hr : q+k ≤ r) (hp : 0 < r) (hab : 0 < a+b)
    (X Y W : ℕ → ℕ) (idx : List ℕ)
    (cert : sweep (q*(b*a)) 0 (idx.map (equations a b r q k X Y W)) = true) :
    Part a b r (q+k) k := by
  apply binaryPart (q:=q) (k:=k) hr hp hab X Y W
  intro f hf t
  funext j i
  exact sweepSound _ 0 _ f (inputs f _ hf idx _ rfl) (zero_add _) cert t j i (Nat.zero_le _)
#print axioms sweepPart
end FACombo.Binary
