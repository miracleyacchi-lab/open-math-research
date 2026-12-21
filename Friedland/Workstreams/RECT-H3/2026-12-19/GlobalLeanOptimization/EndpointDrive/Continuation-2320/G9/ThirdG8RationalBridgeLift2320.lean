import ThirdG7FullResidualAppend1920
import ThirdG7UniformPathOpen1854
import ThirdG8SingleBridgeKernel2320
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J C P : Type*} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] {m k : ℕ}

omit [Fintype P] [DecidableEq P] in
/-- The rank used by the determinant of the actual joined bridge
matrix is the dimension of the sum of the two images. This preserves
overlap; neither projection is silently replaced by a surjection. -/
theorem g8_joined_bridge_matrix_rank (F : Matrix C I K) (G : Matrix C J K) :
    (F.fromCols (-G)).rank =
      Module.finrank K ↥(LinearMap.range F.mulVecLin ⊔ LinearMap.range G.mulVecLin) := by
  let M := F.fromCols (-G)
  have hR : LinearMap.range M.mulVecLin =
      LinearMap.range (F.mulVecLin.coprod (-G.mulVecLin)) := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨⟨v ∘ Sum.inl,v ∘ Sum.inr⟩,?_⟩
      rw [LinearMap.coprod_apply,LinearMap.neg_apply]
      change F *ᵥ (v ∘ Sum.inl) + -(G *ᵥ (v ∘ Sum.inr)) = M *ᵥ v
      dsimp only [M]
      rw [Matrix.fromCols_mulVec,Matrix.neg_mulVec]
    · rintro ⟨b,rfl⟩
      refine ⟨Sum.elim b.1 b.2,?_⟩
      rw [LinearMap.coprod_apply,LinearMap.neg_apply]
      change M *ᵥ Sum.elim b.1 b.2 = F *ᵥ b.1 + -(G *ᵥ b.2)
      dsimp only [M]
      rw [Matrix.fromCols_mulVec_sumElim,Matrix.neg_mulVec]
  change Module.finrank K ↥(LinearMap.range M.mulVecLin) = _
  rw [hR,LinearMap.range_coprod,LinearMap.range_neg]

structure G8RationalBridgeCode (d : MvPolynomial (Fin m) K) (I J : Type*) (k : ℕ) where
  D : MvPolynomial (Fin (m+k)) K
  G : Localization.Away d →+* Localization.Away D
  shared : I ⊕ J → Localization.Away D

def G8RationalBridgeRead (d : MvPolynomial (Fin m) K) (B : G8RationalBridgeCode d I J k)
    (z : Fin m → K) (hz : eval z d ≠ 0) (x : I → K) (y : J → K) : Prop :=
  ∃ (t : Fin (m+k) → K) (ht : eval t B.D ≠ 0),
    let f : Localization.Away B.D →ₐ[K] K := @g7PathEval K _ (m+k) B.D t ht
    f ∘ B.shared = Sum.elim x y ∧ ∀ v, f (B.G v) = g7PathEval d z hz v

/-- Fixed rank-stratum bridge chart over the SAME earlier rational
parameters. The two ends are glued by the one equation F·x=G·y.
Only the complement of the selected rows of the difference system is
appended (in the actual original sum-column labels). The determinant,
the denominator, and the output coefficients are fixed before any
numerical specialization. No surjectivity to the ambient bridge is used. -/
theorem g8_rational_bridge_chart
    (d : MvPolynomial (Fin m) K)
    (F : Matrix C I (Localization.Away d)) (G : Matrix C J (Localization.Away d))
    (r : P → C) (c : P ↪ I ⊕ J) (e : {u // u ∉ Set.range c} ≃ Fin k) :
    ∃ B : G8RationalBridgeCode d I J k,
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (x : I → K) (y : J → K),
        let f : Localization.Away d →ₐ[K] K := @g7PathEval K _ m d z hz
        (((F.map f).fromCols (-(G.map f))).submatrix r c).det ≠ 0 →
        F.map f *ᵥ x = G.map f *ᵥ y →
        G8RationalBridgeRead d B z hz x y := by
  classical
  let M := F.fromCols (-G)
  let A : Matrix P (I ⊕ J) (Localization.Away d) := M.submatrix r id
  let test : Unit → Localization.Away d := fun _ => (A.submatrix id c).det
  obtain ⟨a,hDom,hUnits⟩ := g7_fixed_path_open d test
  let g : Localization.Away d →+* Localization.Away (d*a) :=
    IsLocalization.Away.awayToAwayRight d a
  let A' := A.map g
  have hp : IsUnit (A'.submatrix id c).det := by
    change IsUnit (g.mapMatrix (A.submatrix id c)).det
    rw [← g.map_det]
    exact hUnits ()
  let d' := rename (Fin.castAdd k) (d*a)
  let B : G8RationalBridgeCode d I J k :=
    ⟨d',(g7AppendPathMap (d*a) k).comp g,g7AppendedRepresentative (d*a) A' c e⟩
  refine ⟨B,?_⟩
  intro z hz x y
  dsimp only
  intro hpPhys hShared
  let f : Localization.Away d →ₐ[K] K := g7PathEval d z hz
  have hM : M.map f = (F.map f).fromCols (-(G.map f)) := by
    ext i j
    cases j with
    | inl j => rfl
    | inr j =>
      change f (-(G i j)) = -f (G i j)
      exact map_neg f (G i j)
  have hAmap : A.map f = ((F.map f).fromCols (-(G.map f))).submatrix r id := by
    rw [← hM]
    rfl
  have hdet : f (A.submatrix id c).det ≠ 0 := by
    rw [f.map_det]
    change ((A.map f).submatrix id c).det ≠ 0
    rw [hAmap]
    exact hpPhys
  have ha : eval z (d*a) ≠ 0 := hDom z hz (fun _ => hdet)
  let f₀ : Localization.Away (d*a) →ₐ[K] K := g7PathEval (d*a) z ha
  have hg (v : Localization.Away d) : f₀ (g v) = f v := g7_path_eval_extend d a z hz ha v
  have hA' : A'.map f₀ = A.map f := by ext i j; exact hg (A i j)
  have h0 : ((F.map f).fromCols (-(G.map f))) *ᵥ Sum.elim x y = 0 := by
    rw [Matrix.fromCols_mulVec_sumElim,Matrix.neg_mulVec,hShared,add_neg_cancel]
  have hker : A'.map f₀ *ᵥ Sum.elim x y = 0 := by
    rw [hA',hAmap]
    funext i
    exact congrFun h0 (r i)
  obtain ⟨ht,hs⟩ := g7_appended_representative_readback (d*a) A' c hp e z ha (Sum.elim x y) hker
  let s : Fin k → K := fun i => Sum.elim x y (e.symm i).val
  let t : Fin (m+k) → K := Fin.addCases z s
  exact ⟨t,ht,hs,fun v => (g7_append_path_specialization (d*a) z s ha (g v)).trans (hg v)⟩

#print axioms g8_joined_bridge_matrix_rank
#print axioms g8_rational_bridge_chart
end RectangularH3.ThirdG9
