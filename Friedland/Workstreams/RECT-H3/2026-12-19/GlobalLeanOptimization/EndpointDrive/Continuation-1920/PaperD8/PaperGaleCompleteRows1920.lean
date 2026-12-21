import PaperGaleFullRows1920

namespace RectangularH3.Gale
open Nodal Matrix MvPolynomial

/-- Full row rank may be imposed on the same relation matrix as the
injectivity condition, without changing the actual pair list. This is
the last principal-open argument in the proof of Theorem 6.79. -/
theorem exists_full_gale_of_gale1920 {a b r h : ℕ} (hle : h ≤ r)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (Γ₀ : Matrix (Fin h) (Fin r) ℂ) (h₀ : GaleDirect id Γ₀ x y) :
    ∃ Γ : Matrix (Fin h) (Fin r) ℂ, Function.Surjective Γ.mulVec ∧ GaleDirect id Γ x y := by
  classical
  let S := Fin h × Fin r
  let z : Vars (Fin a) (Fin b) (Fin r) → ℂ :=
    fun (p,i) => i.elim (x p) (y p)
  let Γ (g : S → ℂ) : Matrix (Fin h) (Fin r) ℂ := fun i j => g (i,j)
  let P : Matrix (GaleRow (Fin a) (Fin b) (Fin r) (Fin r) (Fin h))
      (Fin r × Fin b × Fin a) (MvPolynomial S ℂ) :=
    fun u (t,j,i) => match u with
    | .inl (l,k,v) => if j=k ∧ i=v then X (l,t) else 0
    | .inr u => C (((test id (fun (_ : Fin h) (_ : Fin r) => 0)).map (eval z))
        (.inr u) (t,j,i))
  have hp (g : S → ℂ) :
      P.map (eval g) = ((test id (Γ g)).map (eval z)) := by
    ext u v
    rcases v with ⟨t,j,i⟩
    rcases u with ⟨l,k,w⟩ | u
    · change eval g (if j=k ∧ i=w then X (l,t) else 0) =
        eval z (if j=k ∧ i=w then C (g (l,t)) else 0)
      split <;> simp
    · change eval g (C (((test id (fun (_ : Fin h) (_ : Fin r) => 0)).map (eval z))
        (.inr u) (t,j,i))) = ((test id (Γ g)).map (eval z)) (.inr u) (t,j,i)
      rw [eval_C]
      rcases u with ⟨q, p|w|w⟩ <;> rfl

  have ho : Contact.Generic (fun g : S → ℂ => GaleDirect id (Γ g) x y) := by
    have h₁ : ∃ g : S → ℂ, Function.Injective (P.map (eval g)).mulVec := by
      refine ⟨fun ij => Γ₀ ij.1 ij.2, ?_⟩
      rw [hp, test_iff]
      exact h₀
    apply (Contact.generic_injective P h₁).mono
    intro g hg
    rw [hp,test_iff] at hg
    exact hg

  let Q : Matrix (Fin h) (Fin r) (MvPolynomial S ℂ) := fun i j => X (i,j)
  have hq (g : S → ℂ) : Q.map (eval g) = Γ g := by
    ext i j
    change eval g (X (i,j)) = g (i,j)
    exact eval_X _
  let w (i : Fin h) (j : Fin r) : ℂ := if j = Fin.castLE hle i then 1 else 0
  have hw : Function.Surjective (Γ (fun ij => w ij.1 ij.2)).mulVec := by
    intro u
    refine ⟨fun j => if hj : j.val < h then u ⟨j.val,hj⟩ else 0, ?_⟩
    funext i
    change (∑ j : Fin r, (if j = Fin.castLE hle i then 1 else 0) *
      (if hj : j.val < h then u ⟨j.val,hj⟩ else 0)) = u i
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hi : (Fin.castLE hle i).val < h := i.isLt
    rw [dif_pos hi]
    rfl
  have hs : Contact.Generic (fun g : S → ℂ => Function.Surjective (Γ g).mulVec) := by
    have he : ∃ g : S → ℂ, Function.Surjective (Q.map (eval g)).mulVec := by
      refine ⟨fun ij => w ij.1 ij.2, ?_⟩
      rw [hq]
      exact hw
    apply (Contact.generic_surjective Q he).mono
    intro g hg
    rw [hq] at hg
    exact hg
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨g,hg⟩ := (hs.and ho).nonempty
  exact ⟨Γ g,hg⟩

/-- Shared paper endpoint; a single actual relation witness already implies GridSpan. -/
theorem grid_of_gale1920 {a b c r h : ℕ} (hdim : h+c=r)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (Γ₀ : Matrix (Fin h) (Fin r) ℂ) (h₀ : GaleDirect id Γ₀ x y) :
    GridSpan a b c r := by
  obtain ⟨Γ,hΓ,hXY⟩ := exists_full_gale_of_gale1920 (by omega) x y Γ₀ h₀
  exact grid_of_full_gale1920 hdim Γ hΓ x y hXY

#print axioms exists_full_gale_of_gale1920
#print axioms grid_of_gale1920
end RectangularH3.Gale
