import ProjectiveContactOnArc132

/-! The fixed-pair word velocities act linearly on P→W/P. The labelled
kernel condition is literal and reuses the genuine-arc support descent. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K H R V : Type*} [Field K] {C : R → Type*}
  [Fintype R] [∀ i, Fintype (C i)]

def asColumn133 {J : Type*} (g : J → K) : Matrix J Unit K :=
  Matrix.of fun i _ => g i

def pairFrame133 (B : (i : R) → C i → V → K) (i : R) :
    (C i → K) →ₗ[K] (V → K) :=
  (Matrix.of fun v j => B i j v).mulVecLin

omit [Fintype R] in
theorem literal_frame_column133 (B : (i : R) → C i → V → K)
    (g : ((i : R) × C i) → K) (i : R) :
    (pairValues B (asColumn133 g)).col i = pairFrame133 B i (fun j => g ⟨i,j⟩) := rfl

def wordLinear133 (B : (i : R) → C i → V → K) :
    (((i : R) × C i) → K) →ₗ[K] ((R → K) →ₗ[K] (V → K)) where
  toFun g := (pairValues B (asColumn133 g)).mulVecLin
  map_add' x y := by
    have hm : pairValues B (asColumn133 (x+y)) =
        pairValues B (asColumn133 x)+pairValues B (asColumn133 y) := by
      apply Matrix.ext
      intro v i
      simp only [pairValues,asColumn133,Matrix.of_apply,Pi.add_apply,Matrix.add_apply,
        mul_add,Finset.sum_add_distrib]
    rw [hm,Matrix.mulVecLin_add]
  map_smul' k g := by
    have hm : pairValues B (asColumn133 (k • g)) = k • pairValues B (asColumn133 g) := by
      apply Matrix.ext
      intro v i
      simp only [pairValues,asColumn133,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc,mul_comm (B i j v) k,mul_assoc]
    change (pairValues B (asColumn133 (k • g))).mulVecLin =
      k • (pairValues B (asColumn133 g)).mulVecLin
    rw [hm]
    apply LinearMap.ext
    intro x
    exact Matrix.smul_mulVec _ _ _

variable [Fintype H] [Fintype V]

abbrev WordVelocity133 (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K) :
    Submodule K (((i : R) × C i) → K) :=
  (SupportRowSpace131 (H:=H) (Support131 B f)).comap (fixedPairGale B Γ).mulVecLin

/-- Each source is a true Gale word velocity. This map reads each column
modulo the base support and composes with one fixed base right inverse. -/
def supportMotion133 (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (r : Support131 B f →ₗ[K] (R → K)) :
    WordVelocity133 B Γ f →ₗ[K] (Support131 B f →ₗ[K] ((V → K) ⧸ Support131 B f)) where
  toFun g := (Support131 B f).mkQ.comp ((wordLinear133 B g.1).comp r)
  map_add' x y := by
    change (Support131 B f).mkQ.comp ((wordLinear133 B (x.1+y.1)).comp r) = _
    rw [map_add]
    rfl
  map_smul' k x := by
    change (Support131 B f).mkQ.comp ((wordLinear133 B (k • x.1)).comp r) = _
    rw [map_smul]
    rfl

/-- The linear map is not a surrogate: on every actual g it is exactly
the descended support velocity of the common physical arc. -/
theorem support_motion_readout133 [Infinite K]
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (r : Support131 B f →ₗ[K] (R → K))
    (hr : (pairValues B f).mulVecLin.rangeRestrict.comp r = LinearMap.id)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hSupport : ∀ (Λ : Matrix H R K) (f' : Matrix ((i : R) × C i) Unit K),
      Λ.rank = Fintype.card H → (fixedPairGale B Λ).rank = (fixedPairGale B Γ).rank →
      fixedPairGale B Λ * f' = 0 → (pairValues B f').rank ≤ (pairValues B f).rank)
    (hf : fixedPairGale B Γ * f = 0) (g : WordVelocity133 B Γ f) :
    (supportMotion133 B Γ f r g).comp (pairValues B f).mulVecLin.rangeRestrict =
      (Support131 B f).mkQ.comp (wordLinear133 B g.1) := by
  have hg : ∀ h, (fun v => (fixedPairGale B Γ * asColumn133 g.1) (h,v) ()) ∈
      Support131 B f := g.property
  obtain ⟨D,hD,_⟩ := actual_support_descent132 B Γ f (asColumn133 g.1)
    hΓ hmax hSupport hf hg
  have hd : supportMotion133 B Γ f r g = D := by
    apply LinearMap.ext
    intro p
    have he := DFunLike.congr_fun hD (r p)
    have ht := DFunLike.congr_fun hr p
    exact he.symm.trans (congrArg (fun x => D x) ht)
  rw [hd]
  exact hD

omit [Fintype H] [Fintype V] in
/-- The kernel means exactly that each original labelled velocity already
lies in P; it is independent of the right inverse used for the chart. -/
theorem support_motion_ker133
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (r : Support131 B f →ₗ[K] (R → K)) (g : WordVelocity133 B Γ f)
    (hread : (supportMotion133 B Γ f r g).comp (pairValues B f).mulVecLin.rangeRestrict =
      (Support131 B f).mkQ.comp (wordLinear133 B g.1)) :
    g ∈ LinearMap.ker (supportMotion133 B Γ f r) ↔
      ∀ i, pairFrame133 B i (fun j => g.1 ⟨i,j⟩) ∈ Support131 B f := by
  classical
  let q := (Support131 B f).mkQ
  have hcol (i : R) :
      (wordLinear133 B g.1) (Pi.single i 1) = pairFrame133 B i (fun j => g.1 ⟨i,j⟩) := by
    change (pairValues B (asColumn133 g.1)).mulVecLin (Pi.single i 1) = _
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,literal_frame_column133]
  have hz (u : V → K) : q u = 0 ↔ u ∈ Support131 B f := by
    change (Support131 B f).mkQ u = 0 ↔ _
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    apply (hz _).mp
    rw [← hcol]
    have hh := DFunLike.congr_fun hread (Pi.single i 1)
    change (supportMotion133 B Γ f r g) ((pairValues B f).mulVecLin.rangeRestrict
      (Pi.single i 1)) = q ((wordLinear133 B g.1) (Pi.single i 1)) at hh
    have hzero := DFunLike.congr_fun h
      (show Support131 B f from (pairValues B f).mulVecLin.rangeRestrict (Pi.single i 1))
    exact hh.symm.trans hzero
  · intro h
    have hq : q.comp (wordLinear133 B g.1) = 0 := by
      apply (Pi.basisFun K R).ext
      intro i
      rw [Pi.basisFun_apply,LinearMap.comp_apply,hcol]
      exact (hz _).mpr (h i)
    apply LinearMap.ext
    intro p
    obtain ⟨x,rfl⟩ := LinearMap.range_eq_top.mp (pairValues B f).mulVecLin.range_rangeRestrict p
    exact (DFunLike.congr_fun hread x).trans (DFunLike.congr_fun hq x)

#print axioms support_motion_readout133
#print axioms support_motion_ker133
end
end RectangularH3.Projective
