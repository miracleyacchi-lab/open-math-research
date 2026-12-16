import EveryLabel28
import Mathlib.Algebra.MvPolynomial.Monad

/-! Double projection by two-by-two minors, keeping the coordinates of
    nonowners free. The strict rank estimate is an integer inequality. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

abbrev Other28 {n : ℕ} (i : Fin n) := {l : Fin n // l ≠ i}

theorem card_other28 {n : ℕ} (i : Fin n) : Fintype.card (Other28 i) = n - 1 := by
  simpa only [Fintype.card_fin,Fintype.card_subtype_eq] using
    (Fintype.card_subtype_compl (fun l => l = i))

theorem projected_room28 (hs : Strict a b c) : expected a b c - 1 ≤ (a-1)*(b-1) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have ep : L a b + (Upper a b + 1) = a*b := by
    unfold Upper L
    have he : ((a-1)+1)*((b-1)+1)=a*b :=
      by rw [show a-1+1=a by omega, show b-1+1=b by omega]
    rw [←he, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hc := hs.upper
  have he : expected a b c ≤ Upper a b + 1 := by
    apply (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mpr
    rw [show a+b+c-2=L a b+c by unfold L; omega,← ep,Nat.add_mul,Nat.add_mul (L a b) c,
      Nat.mul_comm c]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  change expected a b c - 1 ≤ Upper a b
  omega

def projectedMarks28 (i : Fin r) (x : Fin a) (y : Fin b) :
    Nodal.Vars (Other28 x) (Other28 y) (Other28 i) → MvPolynomial (Marks25 r a b) ℂ :=
  fun (l,t) => t.elim
    (fun k => X (i,.inl x) * X (l.val,.inl k.val) - X (i,.inl k.val) * X (l.val,.inl x))
    (fun j => X (i,.inr y) * X (l.val,.inr j.val) - X (i,.inr j.val) * X (l.val,.inr y))

theorem projection_onto28 (i : Fin r) (x : Fin a) (y : Fin b) :
    Function.Surjective (fun z : Marks25 r a b → ℂ => eval z ∘ projectedMarks28 i x y) := by
  intro u
  let z : Marks25 r a b → ℂ := fun (l,t) =>
    if hl : l = i then
      t.elim (fun k => if k = x then 1 else 0) (fun j => if j = y then 1 else 0)
    else
      t.elim (fun k => if hk : k = x then 0 else u (⟨l,hl⟩,.inl ⟨k,hk⟩))
        (fun j => if hj : j = y then 0 else u (⟨l,hl⟩,.inr ⟨j,hj⟩))
  refine ⟨z,?_⟩
  funext p
  rcases p with ⟨l,k|j⟩
  · simp [projectedMarks28,z,l.property,k.property]
  · simp [projectedMarks28,z,l.property,j.property]

theorem projected_generic28 (i : Fin r) (x : Fin a) (y : Fin b)
    (h : r-1 ≤ (a-1)*(b-1)) :
    Contact.Generic (fun z : Marks25 r a b → ℂ =>
      Function.Surjective (Gale.radM.map (eval (eval z ∘ projectedMarks28 i x y))).mulVec) := by
  let P := projectedMarks28 i x y
  obtain ⟨p,hp,hf⟩ := Gale.generic_radial (R := Other28 i) (A := Other28 x)
    (B := Other28 y) (by simpa only [card_other28] using h)
  have he (z : Marks25 r a b → ℂ) : eval z (bind₁ P p) = eval (eval z ∘ P) p := by
    simpa only [aeval_eq_eval,Function.comp_def] using aeval_bind₁ z P p
  refine ⟨bind₁ P p,?_,?_⟩
  · intro h0
    apply hp
    apply MvPolynomial.funext
    intro u
    obtain ⟨z,rfl⟩ := projection_onto28 i x y u
    rw [← he z,h0,map_zero,map_zero]
  · intro z hz
    apply hf
    rwa [he] at hz

#print axioms projected_room28
#print axioms projection_onto28
#print axioms projected_generic28
end
end RectangularH3.FortyEight
