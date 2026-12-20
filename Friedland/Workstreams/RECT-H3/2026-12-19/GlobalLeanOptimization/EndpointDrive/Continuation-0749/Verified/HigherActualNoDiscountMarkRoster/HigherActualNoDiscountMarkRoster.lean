import HigherActualNoDiscount
import SharedSpineNativeNormalReverse

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

set_option maxHeartbeats 800000 in
/-- Original SECOND §1 comparison witness for the no-discount range.
Two actual marked pairs supply four coordinate tangent arms; the
remaining independent coordinate cells are original radial marks, not
unconstrained vectors in a projected record. -/
theorem higher_no_discount_actual_mark_roster
    {a b r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hRoom : 2 + (a-2)*(b-2) ≤ r) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (marks : Bool ↪ Fin r),
      let R := radialSpan x y
      ∀ ell : Dual ℂ (Pair a b ⧸ R),
        (∀ i (u : Fin a → ℂ) (v : Fin b → ℂ),
          ell (R.mkQ (pairD (x (marks i)) u (y (marks i)) v)) = 0) →
        ell = 0 := by
  classical
  let a₀ : Fin a := ⟨0,by omega⟩
  let a₁ : Fin a := ⟨1,by omega⟩
  let b₀ : Fin b := ⟨0,by omega⟩
  let b₁ : Fin b := ⟨1,by omega⟩
  let Out := Fin (a-2) × Fin (b-2)
  let xa (i : Fin (a-2)) : Fin a := ⟨i.val+2,by omega⟩
  let yb (j : Fin (b-2)) : Fin b := ⟨j.val+2,by omega⟩
  have hCard : Fintype.card (Bool ⊕ Out) ≤ Fintype.card (Fin r) := by simpa [Out] using hRoom
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hCard
  let marks : Bool ↪ Fin r := ⟨e ∘ Sum.inl,e.injective.comp Sum.inl_injective⟩
  let coordinates : Bool ⊕ Out → Fin a × Fin b :=
    Sum.elim (fun j => if j then (a₁,b₁) else (a₀,b₀)) (fun t => (xa t.1,yb t.2))
  let v := Function.extend e coordinates (fun _ => (a₀,b₀))
  let x (i : Fin r) : Fin a → ℂ := Pi.single (v i).1 1
  let y (i : Fin r) : Fin b → ℂ := Pi.single (v i).2 1
  have he (i : Bool ⊕ Out) : v (e i) = coordinates i :=
    Function.Injective.extend_apply e.injective _ _ _
  have hx₀ : x (marks false) = Pi.single a₀ 1 := by simp [x,marks,he,coordinates]
  have hy₀ : y (marks false) = Pi.single b₀ 1 := by simp [y,marks,he,coordinates]
  have hx₁ : x (marks true) = Pi.single a₁ 1 := by simp [x,marks,he,coordinates]
  have hy₁ : y (marks true) = Pi.single b₁ 1 := by simp [y,marks,he,coordinates]
  refine ⟨x,y,marks,?_⟩
  dsimp only
  intro ell hAnn
  let R := radialSpan x y
  let u : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] Pair a b :=
    { toFun := fun g i j => g (i,j)
      invFun := fun g i => g i.1 i.2
      left_inv := by intro g; funext ⟨i,j⟩; rfl
      right_inv := by intro g; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F := R.mkQ.comp u.toLinearMap
  have hF : Function.Surjective F := R.mkQ_surjective.comp u.surjective
  have hc (i : Fin a) (j : Fin b) :
      u (Pi.single (i,j) (1:ℂ)) = radial (Pi.single i 1) (Pi.single j 1) := by
    funext h k
    change (Pi.single (i,j) (1:ℂ) : Fin a × Fin b → ℂ) (h,k) = ((Pi.single i (1:ℂ) : Fin a → ℂ) h)*((Pi.single j (1:ℂ) : Fin b → ℂ) k)
    by_cases hi : i=h <;> by_cases hj : j=k <;> simp [eq_comm,hi,hj]
  have row (x u : Fin a → ℂ) (y : Fin b → ℂ) : pairD x u y 0 = radial u y := by
    funext h k
    simp [pairD,radial]
  have col (x : Fin a → ℂ) (y v : Fin b → ℂ) : pairD x 0 y v = radial x v := by
    funext h k
    simp [pairD,radial]
  apply higher_no_discount_same_quotient a₀ a₁ b₀ b₁ F hF ell
  · intro j
    constructor
    · have h := hAnn false 0 (Pi.single j 1)
      rw [hx₀,hy₀] at h
      change ell (R.mkQ (u (Pi.single (a₀,j) 1))) = 0
      rw [hc]
      simpa only [col] using h
    · have h := hAnn true 0 (Pi.single j 1)
      rw [hx₁,hy₁] at h
      change ell (R.mkQ (u (Pi.single (a₁,j) 1))) = 0
      rw [hc]
      simpa only [col] using h
  · intro i
    constructor
    · have h := hAnn false (Pi.single i 1) 0
      rw [hx₀,hy₀] at h
      change ell (R.mkQ (u (Pi.single (i,b₀) 1))) = 0
      rw [hc]
      simpa only [row] using h
    · have h := hAnn true (Pi.single i 1) 0
      rw [hx₁,hy₁] at h
      change ell (R.mkQ (u (Pi.single (i,b₁) 1))) = 0
      rw [hc]
      simpa only [row] using h
  · intro i j hi₀ hi₁ hj₀ hj₁
    have hi : 2 ≤ i.val := by
      by_contra! h
      have h0 : i.val = 0 ∨ i.val = 1 := by omega
      rcases h0 with h0|h1
      · exact hi₀ (Fin.ext h0)
      · exact hi₁ (Fin.ext h1)
    have hj : 2 ≤ j.val := by
      by_contra! h
      have h0 : j.val = 0 ∨ j.val = 1 := by omega
      rcases h0 with h0|h1
      · exact hj₀ (Fin.ext h0)
      · exact hj₁ (Fin.ext h1)
    let i' : Fin (a-2) := ⟨i.val-2,by omega⟩
    let j' : Fin (b-2) := ⟨j.val-2,by omega⟩
    have hi' : xa i' = i := Fin.ext (by dsimp [xa,i']; omega)
    have hj' : yb j' = j := Fin.ext (by dsimp [yb,j']; omega)
    have hk : v (e (.inr (i',j'))) = (i,j) := by rw [he]; simp [coordinates,hi',hj']
    change R.mkQ (u (Pi.single (i,j) 1)) = 0
    rw [hc]
    apply (Submodule.Quotient.mk_eq_zero _).2
    apply Submodule.subset_span
    refine ⟨e (.inr (i',j')),?_⟩
    simp [x,y,hk]

#print axioms higher_no_discount_actual_mark_roster
end RectangularH3.LowDeficit
