import Lean.Elab.Tactic.Omega

/-! Pure coordinate transport for the paired endpoint chain. Arbitrary
coefficient type, arbitrary vanishing predicate, arbitrary number of bins.
The proof is independent of all polynomial and matrix computations. -/
namespace RectangularH3.Four.PairedTransport
universe u
variable {A : Type u} {l v q n : Nat}

def shift (v : Nat) (i : Fin l) : Fin l :=
  ⟨(i.val+v)%l,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem shift_small {i : Fin l} (h : i.val+v<l) :
    (shift v i).val=i.val+v := Nat.mod_eq_of_lt h

theorem shift_big {i : Fin l} (hv : v<l) (h : l ≤ i.val+v) :
    (shift v i).val=i.val+v-l := by
  change (i.val+v)%l=i.val+v-l
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : i.val+v-l<l)]

theorem onto (hv : v<l) (i : Fin l) : ∃ j : Fin l, shift v j=i := by
  by_cases hi : v ≤ i.val
  · let j : Fin l := ⟨i.val-v,by omega⟩
    refine ⟨j,Fin.ext ?_⟩
    have he : j.val+v=i.val := Nat.sub_add_cancel hi
    rw [shift_small (by omega : j.val+v<l),he]
  · let j : Fin l := ⟨i.val+l-v,by omega⟩
    refine ⟨j,Fin.ext ?_⟩
    have he : j.val+v=i.val+l := by unfold j;dsimp;omega
    rw [shift_big hv (by omega : l ≤ j.val+v),he,Nat.add_sub_cancel]

variable (Z : A → Prop)
def Tail (s : Nat) (X : Fin l → A) := ∀ i : Fin l, i.val+s<l → Z (X i)

def Next (q v w : Nat) (X Y : Fin l → A) :=
  (w=q+1 → (∀ i : Fin l, l ≤ i.val+v → Z (X i)) ∧
    (∀ i, Z (Y (shift v i)) ↔ Z (X i))) ∧
  (w=q+2 → ∀ i : Fin l, l ≤ i.val+v → (Z (Y (shift v i)) ↔ Z (X i)))

def Cut (q v l s t w : Nat) :=
  (v<s ∧ w=q+1 ∧ t+v=s) ∨ (s≤v ∧ w=q+2 ∧ t+v=s+l)

theorem transport (hv : v<l) {s t w : Nat} {X Y : Fin l → A}
    (h : Cut q v l s t w) (hs : Tail Z s X) (hn : Next Z q v w X Y) :
    Tail Z t Y ∧ ((∀ i,Z (Y i)) → ∀ i,Z (X i)) := by
  rcases h with ⟨_,hw,he⟩|⟨hv',hw,he⟩
  · obtain ⟨hc,hz⟩ := hn.1 hw
    constructor
    · intro r hr
      obtain ⟨i,rfl⟩ := onto hv r
      apply (hz i).mpr
      by_cases hi : l ≤ i.val+v
      · exact hc i hi
      · rw [shift_small (by omega : i.val+v<l)] at hr
        exact hs i (by omega)
    · exact fun hy i => (hz i).mp (hy _)
  · have hz := hn.2 hw
    constructor
    · intro r hr
      obtain ⟨i,rfl⟩ := onto hv r
      by_cases hi : l ≤ i.val+v
      · rw [shift_big hv hi] at hr
        exact (hz i hi).mpr (hs i (by omega))
      · rw [shift_small (by omega : i.val+v<l)] at hr
        omega
    · intro hy i
      by_cases hi : l ≤ i.val+v
      · exact (hz i hi).mp (hy _)
      · exact hs i (by omega)

theorem endpoints (hv : v<l) (s w : Nat → Nat) (X : Nat → Fin l → A)
    (h₀ : s 0=l) (cuts : ∀ j,j<n → Cut q v l (s j) (s (j+1)) (w j))
    (rows : ∀ j,j<n → Next Z q v (w j) (X j) (X (j+1)))
    (extra : Tail Z (s n) (X n) → ∀ i,Z (X n i)) :
    ∀ j,j≤n → ∀ i,Z (X j i) := by
  have acc (j : Nat) (hj : j≤n) : Tail Z (s j) (X j) ∧
      ((∀ i,Z (X j i)) → ∀ a,a≤j → ∀ i,Z (X a i)) := by
    induction j with
    | zero =>
      constructor
      · rw [h₀];intro i hi;omega
      · intro h a ha
        rw [show a=0 by omega]
        exact h
    | succ j ih =>
      obtain ⟨ht,hu⟩ := ih (by omega)
      obtain ⟨ht',hb⟩ := transport Z hv (cuts j hj) ht (rows j hj)
      refine ⟨ht',fun h a ha => ?_⟩
      by_cases he : a=j+1
      · rw [he];exact h
      · exact hu (hb h) a (by omega)
  have h := acc n (Nat.le_refl n)
  exact h.2 (extra h.1)

#print axioms onto
#print axioms transport
#print axioms endpoints
end RectangularH3.Four.PairedTransport
