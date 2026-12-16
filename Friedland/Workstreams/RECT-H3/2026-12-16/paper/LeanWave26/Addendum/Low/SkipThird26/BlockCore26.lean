import BlockCycle26

namespace RectangularH3.OneSided.Many.TailActual.Skip
noncomputable section
open Fin.NatCast
open TailPlus (Wide Tail)
open TailFlex.Three (Q ord tag cross cross_ne)
variable {m n : ℕ} [NeZero m]

def atRow (d : Fin (2*n)) : Lot m n :=
  let p := (Offset.pairPack n).symm d
  (.inl p.1,p.2)

omit [NeZero m] in
theorem atRow_inj : Function.Injective (atRow (m:=m) (n:=n)) := by
  intro i j e
  apply (Offset.pairPack n).symm.injective
  exact Prod.ext (Sum.inl.inj (congrArg Prod.fst e)) (congrArg (fun p : Lot m n => p.2) e)

def shade (hm : 2≤m) : Lot m n → Fin m
  | (.inl u,i) => ((Offset.pairPack n (u,i)).val : Fin m)
  | (.inr j,i) => roll hm i j

theorem shade_at (hm : 2≤m) (d : Fin (2*n)) :
    shade hm (atRow d) = (d.val : Fin m) := by
  simp [shade,atRow]

def source (hm : 2≤m) (h : m≤2*n) (k : Bucket m) (r : Fin m × Fin n) : Lot m n :=
  let j := (roll hm r.2).symm r.1
  if k = .inr j then atRow (pos hm h j r.2) else (.inr j,r.2)

theorem source_shade (hm : 2≤m) (h : m≤2*n) (k : Bucket m) (r : Fin m × Fin n) :
    shade hm (source hm h k r) = r.1 := by
  simp only [source]
  split
  · rw [shade_at,pos_mod,Equiv.apply_symm_apply]
  · simp [shade]

theorem source_ne (hm : 2≤m) (h : m≤2*n) (k : Bucket m) (r : Fin m × Fin n) (i : Fin n) :
    source hm h k r ≠ (k,i) := by
  simp only [source]
  split
  · rename_i he; rw [he]; simp [atRow]
  · rename_i he; exact fun hh => he (congrArg Prod.fst hh).symm

theorem source_inj (hm : 2≤m) (h : m≤2*n) (k : Bucket m) :
    Function.Injective (source hm h k) := by
  intro r t he
  have h₁ : r.1 = t.1 := by rw [←source_shade hm h k r,←source_shade hm h k t,he]
  apply Prod.ext h₁
  simp only [source] at he
  split at he <;> split at he
  · rename_i hr ht
    have hj := Sum.inr.inj (hr.symm.trans ht)
    rw [hj] at he
    exact pos_inj hm h _ (atRow_inj he)
  · simp [atRow] at he
  · simp [atRow] at he
  · exact congrArg (fun p : Lot m n => p.2) he

theorem source_safe (hm : 2≤m) (h : m≤2*n) (j : Fin m) (r : Fin m × Fin n)
    (d : Fin (2*n)) (hd : (d.val : Fin m) = Offset.prev m j) :
    source hm h (.inr j) r ≠ atRow d := by
  intro e
  simp only [source] at e
  split at e
  · rename_i hr
    have hj := Sum.inr.inj hr
    have hi := atRow_inj e
    rw [←hj] at hi
    exact avoid hm r.2 j (by rw [←pos_mod hm h,hi,hd])
  · simp [atRow] at e

def embed (hm : 2≤m) (h : m≤2*n) (k : Bucket m) : (Fin m × Fin n) ↪ Wide m n (Fin 1) :=
  ⟨fun r => .inl (source hm h k r), fun _ _ e => source_inj hm h k (Sum.inl.inj e)⟩

#print axioms source_inj
#print axioms source_safe
end
end RectangularH3.OneSided.Many.TailActual.Skip
