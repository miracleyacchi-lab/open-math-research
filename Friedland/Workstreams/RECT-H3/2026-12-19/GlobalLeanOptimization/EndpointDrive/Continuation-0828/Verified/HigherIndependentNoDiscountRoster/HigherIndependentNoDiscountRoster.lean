import HigherActualNoDiscountMarkRoster
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import SharedSpineNativeNormalReverse

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

set_option maxHeartbeats 800000 in
private theorem extendRoster {D X Y : Type*} [Fintype D] [Fintype X] [Fintype Y]
    (e : D ↪ X) (f : D ↪ Y) (hc : Fintype.card X ≤ Fintype.card Y) :
    ∃ g : X ↪ Y, ∀ d, g (e d) = f d := by
  classical
  let X₁ : Set X := Set.range e
  let Y₁ : Set Y := Set.range f
  have hx : Fintype.card X₁ = Fintype.card D :=
    (Fintype.card_congr e.toEquivRange).symm
  have hy : Fintype.card Y₁ = Fintype.card D :=
    (Fintype.card_congr f.toEquivRange).symm
  have hcc : Fintype.card (↥X₁ᶜ : Type _) ≤ Fintype.card (↥Y₁ᶜ : Type _) := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,hx,hy]
    exact Nat.sub_le_sub_right hc _
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le hcc
  let g (x : X) : Y := if k : x ∈ X₁ then f (e.toEquivRange.symm ⟨x,k⟩)
    else (h ⟨x,k⟩).val
  have greg (d : D) : g (e d) = f d := by
    have hd : e d ∈ X₁ := ⟨d,rfl⟩
    simp only [g,dif_pos hd]
    exact congrArg f (e.toEquivRange.symm_apply_apply d)
  refine ⟨⟨g,?_⟩,greg⟩
  intro x y he
  by_cases hx' : x ∈ X₁ <;> by_cases hy' : y ∈ X₁
  · obtain ⟨d,rfl⟩ := hx'
    obtain ⟨d',rfl⟩ := hy'
    rw [greg,greg] at he
    exact congrArg e (f.injective he)
  · have hx₁ : g x ∈ Y₁ := by simp only [g,dif_pos hx']; exact ⟨_,rfl⟩
    have hy₁ : g y ∉ Y₁ := by simp only [g,dif_neg hy']; exact (h ⟨y,hy'⟩).property
    exact False.elim (hy₁ (he ▸ hx₁))
  · have hx₁ : g x ∉ Y₁ := by simp only [g,dif_neg hx']; exact (h ⟨x,hx'⟩).property
    have hy₁ : g y ∈ Y₁ := by simp only [g,dif_pos hy']; exact ⟨_,rfl⟩
    exact False.elim (hx₁ (he.symm ▸ hy₁))
  · simp only [g,dif_neg hx',dif_neg hy'] at he
    exact congrArg Subtype.val (h.injective (Subtype.ext he))

/-- Original SECOND §1 comparison witness for the no-discount range.
Two actual marked pairs supply four coordinate tangent arms; the
remaining independent coordinate cells are original radial marks, not
unconstrained vectors in a projected record. -/
theorem higher_no_discount_independent_mark_roster
    {a b r E : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hRoom : 2 + (a-2)*(b-2) ≤ r) (hrE : r+E=a*b) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (marks : Bool ↪ Fin r),
      let R := radialSpan x y
      finrank ℂ (Pair a b ⧸ R) = E ∧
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
  have hcoord : Function.Injective coordinates := by
    rintro (i|⟨i,j⟩) (i'|⟨i',j'⟩) hh
    · cases i <;> cases i' <;> first | rfl | (
        have h := congrArg (fun z : Fin a × Fin b => z.1.val) hh
        simp [coordinates,a₀,a₁] at h)
    · cases i <;> (
        have h := congrArg (fun z : Fin a × Fin b => z.1.val) hh
        simp [coordinates,a₀,a₁,xa] at h)
    · cases i' <;> (
        have h := congrArg (fun z : Fin a × Fin b => z.1.val) hh
        simp [coordinates,a₀,a₁,xa] at h)
    · have h1 := congrArg (fun z : Fin a × Fin b => z.1.val) hh
      have h2 := congrArg (fun z : Fin a × Fin b => z.2.val) hh
      change i.val+2=i'.val+2 at h1
      change j.val+2=j'.val+2 at h2
      have hi : i=i' := Fin.ext (Nat.add_right_cancel h1)
      have hj : j=j' := Fin.ext (Nat.add_right_cancel h2)
      subst i'
      subst j'
      rfl
  obtain ⟨v,he⟩ := extendRoster e ⟨coordinates,hcoord⟩ (by simpa using Nat.le.intro hrE)
  let x (i : Fin r) : Fin a → ℂ := Pi.single (v i).1 1
  let y (i : Fin r) : Fin b → ℂ := Pi.single (v i).2 1
  have hx₀ : x (marks false) = Pi.single a₀ 1 := by simp [x,marks,he,coordinates]
  have hy₀ : y (marks false) = Pi.single b₀ 1 := by simp [y,marks,he,coordinates]
  have hx₁ : x (marks true) = Pi.single a₁ 1 := by simp [x,marks,he,coordinates]
  have hy₁ : y (marks true) = Pi.single b₁ 1 := by simp [y,marks,he,coordinates]
  refine ⟨x,y,marks,?_⟩
  dsimp only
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
  have hl : LinearIndependent ℂ (fun i => radial (x i) (y i)) := by
    have hli := ((Pi.basisFun ℂ (Fin a × Fin b)).linearIndependent.comp v v.injective).map'
      u.toLinearMap u.ker
    have heq : (fun i => radial (x i) (y i)) =
        u.toLinearMap ∘ Pi.basisFun ℂ (Fin a × Fin b) ∘ v := by
      funext i
      change _ = u ((Pi.basisFun ℂ (Fin a × Fin b)) (v i))
      rw [Pi.basisFun_apply]
      exact (hc (v i).1 (v i).2).symm
    rw [heq]
    exact hli
  have hRad : finrank ℂ R = r := by
    change finrank ℂ (Submodule.span ℂ (Set.range (fun i => radial (x i) (y i)))) = r
    rw [finrank_span_eq_card hl,Fintype.card_fin]
  have hp : finrank ℂ (Pair a b) = a*b := by
    simp [Pair,Module.finrank_pi_fintype,Finset.sum_const]
  have hq := Submodule.finrank_quotient_add_finrank R
  rw [hRad,hp] at hq
  have heq : finrank ℂ (Pair a b ⧸ radialSpan x y) = E := by
    change finrank ℂ (Pair a b ⧸ R) = E
    omega
  refine ⟨heq,?_⟩
  intro ell hAnn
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

#print axioms higher_no_discount_independent_mark_roster
end RectangularH3.LowDeficit
