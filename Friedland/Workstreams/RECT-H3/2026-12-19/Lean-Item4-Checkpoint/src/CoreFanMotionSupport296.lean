import CoreFanMotionDescent295
import CoreFanSupportRank289

/-! The actual fixed-pair support derivative descends from one fixed
maximal-rank chart of the genuine Gale word. -/
namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K H : Type*} [Field K] {V : Type*}
/-- The H support rows inside the literal coordinate space of the Gale map. -/
def SupportRowSpace131 (P : Submodule K (V → K)) : Submodule K (H × V → K) where
  carrier := {u | ∀ h, (fun v => u (h,v)) ∈ P}
  zero_mem' := fun _ => P.zero_mem
  add_mem' := fun a b h => P.add_mem (a h) (b h)
  smul_mem' := fun k _ hu h => P.smul_mem k (hu h)

private def supportRowEquiv131 (P : Submodule K (V → K)) :
    SupportRowSpace131 (H:=H) P ≃ₗ[K] (H → P) where
  toFun u h := ⟨fun v => u.1 (h,v), u.2 h⟩
  invFun w := ⟨fun hv => (w hv.1 : V → K) hv.2,fun h => (w h).2⟩
  left_inv u := by rfl
  right_inv w := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype H]

theorem support_rows_finrank131 [Fintype V] (P : Submodule K (V → K)) :
    finrank K (SupportRowSpace131 (H:=H) P) = Fintype.card H * finrank K P := by
  rw [(supportRowEquiv131 (H:=H) P).finrank_eq,Module.finrank_pi_fintype]
  simp

end
end RectangularH3.Projective.MotionLift


namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K : Type*} [Field K]
private theorem unique_velocity_factor132 {X Y : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (A B : X →ₗ[K] Y) (h : LinearMap.ker A ≤ LinearMap.ker ((LinearMap.range A).mkQ.comp B)) :
    ∃! D : LinearMap.range A →ₗ[K] (Y ⧸ LinearMap.range A),
      D.comp A.rangeRestrict = (LinearMap.range A).mkQ.comp B := by
  let q := (LinearMap.range A).mkQ.comp B
  have hsur := LinearMap.range_eq_top.mp A.range_rangeRestrict
  obtain ⟨r,hr⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let D := q.comp r
  have H : D.comp A.rangeRestrict = q := by
    apply LinearMap.ext
    intro x
    have h1 : A.rangeRestrict (r (A.rangeRestrict x)) = A.rangeRestrict x :=
      DFunLike.congr_fun hr (A.rangeRestrict x)
    have hx : r (A.rangeRestrict x)-x ∈ LinearMap.ker A := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub,sub_eq_zero]
      exact congrArg (fun y : LinearMap.range A => (y : Y)) h1
    have h2 := LinearMap.mem_ker.mp (h hx)
    change q (r (A.rangeRestrict x)-x)=0 at h2
    rw [map_sub,sub_eq_zero] at h2
    exact h2
  refine ⟨D,H,?_⟩
  intro S hS
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hsur y
  exact DFunLike.congr_fun (hS.trans H.symm) x

variable [Infinite K]

variable {H R V : Type*} {C : R → Type*}
  [Fintype H] [Fintype R] [Fintype V] [∀ i, Fintype (C i)]

omit [Infinite K] [Fintype H] [Fintype R] [Fintype V] in
private theorem scale_word296 (B : (i : R) → C i → V → K)
    (N : Matrix ((i : R) × C i) Unit K) (d : K) :
    pairValues B (d • N) = d • pairValues B N := by
  apply Matrix.ext
  intro v i
  simp only [pairValues,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,mul_comm (B i j v) d,mul_assoc]

theorem actual_support_descent132
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f g : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hSupport : ∀ (Λ : Matrix H R K) (f' : Matrix ((i : R) × C i) Unit K), Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank = (fixedPairGale B Γ).rank →
      fixedPairGale B Λ * f' = 0 →
      (pairValues B f').rank ≤ (pairValues B f).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (hg : ∀ h, (fun v => (fixedPairGale B Γ * g) (h,v) ()) ∈ Support131 B f) :
    ∃! D : Support131 B f →ₗ[K] ((V → K) ⧸ Support131 B f),
      D.comp (pairValues B f).mulVecLin.rangeRestrict =
        (Support131 B f).mkQ.comp (pairValues B g).mulVecLin := by
  classical
  obtain ⟨Δ,N,d,q,hd,hq,hW0,hW1,hArc⟩ :=
    actual_polynomial_word_of_gale_velocity293 B Γ f g hΓ hmax hf hg
  let W := gaugeWordNumerator293 B N
  obtain ⟨e,he,hlo⟩ := rank_lower_on_pivot291 (fixedPairGale B Γ) (fixedPairGale B Δ)
  have hW0' : atParam W 0=pairValues B f := hW0
  have hW1' : pCoeff 1 W=d.coeff 1 • pairValues B f+pairValues B g := hW1
  have hh (t : K) (ht : (q*e).eval t≠0) : (atParam W t).rank≤(atParam W 0).rank := by
    rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
    obtain ⟨hdt,hΓt,hKt,hWord⟩ := hArc t ht.1
    have hlow := hlo t ht.2
    rw [← fixedPairGale_line] at hlow
    have hm := (hmax (Γ+t • Δ) hΓt).antisymm hlow
    have hu := hSupport _ _ hΓt hm hKt
    rw [hW0',show atParam W t=pairValues B (atParam N t) from hWord]
    rw [scale_word296,rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hdt))] at hu
    exact hu
  have hqe : (q*e).eval 0 ≠ 0 := by simp [hq,he]
  have hrel := polynomial_first_coeff_relation295 W (q*e) hqe hh
  rw [hW0',hW1'] at hrel
  apply unique_velocity_factor132
  intro x hx
  have Hx := hrel hx
  have hx0 := LinearMap.mem_ker.mp hx
  have hscale : (d.coeff 1 • pairValues B f).mulVecLin x = 0 := by
    change (d.coeff 1 • pairValues B f) *ᵥ x = 0
    rw [Matrix.smul_mulVec,show pairValues B f *ᵥ x=0 from hx0,smul_zero]
  change (d.coeff 1 • pairValues B f + pairValues B g).mulVecLin x ∈ Support131 B f at Hx
  rw [Matrix.mulVecLin_add,LinearMap.add_apply,hscale,zero_add] at Hx
  apply LinearMap.mem_ker.mpr
  change (Support131 B f).mkQ ((pairValues B g).mulVecLin x) = 0
  exact LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])

#print axioms actual_support_descent132
end
end RectangularH3.Projective.MotionLift
namespace RectangularH3.Projective.MotionLift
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
end RectangularH3.Projective.MotionLift
