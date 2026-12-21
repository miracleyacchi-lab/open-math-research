import X2LiteralDonor0134
import Mathlib.LinearAlgebra.Prod

namespace RectangularH3.X2

variable {K V Top Tail Frame : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup Top] [Module K Top]
variable [AddCommGroup Tail] [Module K Tail] [AddCommGroup Frame] [Module K Frame]

/-- Canonical quotient of vertical graph columns (A,B) on the open
top-pivot chart. The top pivot is a physical row restriction. -/
def normalizedQuot0203 (A : Frame ≃ₗ[K] Top) (B : Frame →ₗ[K] Tail) :
    Top × Tail →ₗ[K] Tail :=
  LinearMap.snd K Top Tail -
    (B.comp A.symm.toLinearMap).comp (LinearMap.fst K Top Tail)

@[simp] theorem normalized_quot_apply0203 (A : Frame ≃ₗ[K] Top) (B : Frame →ₗ[K] Tail)
    (u : Top × Tail) :
    normalizedQuot0203 A B u=u.2-B (A.symm u.1) := rfl

theorem normalized_quot_onto0203 (A : Frame ≃ₗ[K] Top) (B : Frame →ₗ[K] Tail) :
    Function.Surjective (normalizedQuot0203 A B) := by
  intro z
  exact ⟨(0,z),by simp⟩

theorem normalized_quot_ker0203 (A : Frame ≃ₗ[K] Top) (B : Frame →ₗ[K] Tail) :
    LinearMap.ker (normalizedQuot0203 A B) = LinearMap.range (A.toLinearMap.prod B) := by
  ext u
  constructor
  · intro h
    have hB : u.2=B (A.symm u.1) := sub_eq_zero.mp h
    exact ⟨A.symm u.1,Prod.ext (A.apply_symm_apply _) hB.symm⟩
  · rintro ⟨w,rfl⟩
    change B w-B (A.symm (A w))=0
    rw [A.symm_apply_apply,sub_self]

/-- Top row positions remain fixed, even though all frame columns are
relabelled. The normalized physical quotient map is literally equal. -/
theorem normalized_quot_frame_orbit0203 (A : Frame ≃ₗ[K] Top) (B : Frame →ₗ[K] Tail)
    (e : Frame ≃ₗ[K] Frame) :
    normalizedQuot0203 (e.symm.trans A) (B.comp e.symm.toLinearMap) =
      normalizedQuot0203 A B := by
  apply LinearMap.ext
  intro u
  change u.2-B (e.symm (e (A.symm u.1)))=u.2-B (A.symm u.1)
  rw [e.symm_apply_apply]

/-- Actual owner-frame columns with top block invertible after the one
fixed ambient coordinate split S. Same definition works on the tagged
sum of two used-third owner blocks. -/
def frameTop0203 (S : V ≃ₗ[K] Top × Tail) (L : Frame →ₗ[K] V) : Frame →ₗ[K] Top :=
  (LinearMap.fst K Top Tail).comp (S.toLinearMap.comp L)

def frameTail0203 (S : V ≃ₗ[K] Top × Tail) (L : Frame →ₗ[K] V) : Frame →ₗ[K] Tail :=
  (LinearMap.snd K Top Tail).comp (S.toLinearMap.comp L)

noncomputable def actualNormalizedQuot0203 (S : V ≃ₗ[K] Top × Tail)
    (L : Frame →ₗ[K] V) (h : Function.Bijective (frameTop0203 S L)) : V →ₗ[K] Tail :=
  (normalizedQuot0203 (LinearEquiv.ofBijective _ h) (frameTail0203 S L)).comp S.toLinearMap

theorem actual_normalized_quot_onto0203 (S : V ≃ₗ[K] Top × Tail)
    (L : Frame →ₗ[K] V) (h : Function.Bijective (frameTop0203 S L)) :
    Function.Surjective (actualNormalizedQuot0203 S L h) :=
  (normalized_quot_onto0203 _ _).comp S.surjective

theorem actual_normalized_quot_ker0203 (S : V ≃ₗ[K] Top × Tail)
    (L : Frame →ₗ[K] V) (h : Function.Bijective (frameTop0203 S L)) :
    LinearMap.ker (actualNormalizedQuot0203 S L h)=LinearMap.range L := by
  let A := LinearEquiv.ofBijective (frameTop0203 S L) h
  let B := frameTail0203 S L
  have he : A.toLinearMap.prod B=S.toLinearMap.comp L := by
    apply LinearMap.ext
    intro v
    rfl
  ext u
  constructor
  · intro hu
    have hh : S u ∈ LinearMap.ker (normalizedQuot0203 A B) := hu
    rw [normalized_quot_ker0203,he] at hh
    obtain ⟨v,hv⟩ := hh
    exact ⟨v,S.injective hv⟩
  · rintro ⟨v,rfl⟩
    change S (L v)∈LinearMap.ker (normalizedQuot0203 A B)
    rw [normalized_quot_ker0203,he]
    exact ⟨v,rfl⟩

theorem actual_pivot_guard_orbit0203 (S : V ≃ₗ[K] Top × Tail)
    (L : Frame →ₗ[K] V) (e : Frame ≃ₗ[K] Frame)
    (h : Function.Bijective (frameTop0203 S L)) :
    Function.Bijective (frameTop0203 S (L.comp e.symm.toLinearMap)) :=
  h.comp e.symm.bijective

theorem actual_normalized_quot_orbit0203 (S : V ≃ₗ[K] Top × Tail)
    (L : Frame →ₗ[K] V) (e : Frame ≃ₗ[K] Frame)
    (h : Function.Bijective (frameTop0203 S L)) :
    actualNormalizedQuot0203 S (L.comp e.symm.toLinearMap)
      (actual_pivot_guard_orbit0203 S L e h) = actualNormalizedQuot0203 S L h := by
  let A := LinearEquiv.ofBijective (frameTop0203 S L) h
  let B := frameTail0203 S L
  have he : LinearEquiv.ofBijective (frameTop0203 S (L.comp e.symm.toLinearMap))
      (actual_pivot_guard_orbit0203 S L e h) = e.symm.trans A := by
    ext u
    rfl
  unfold actualNormalizedQuot0203
  rw [he]
  exact congrArg (fun M : Top × Tail →ₗ[K] Tail => M.comp S.toLinearMap)
    (normalized_quot_frame_orbit0203 A B e)

#print axioms normalized_quot_ker0203
#print axioms actual_normalized_quot_onto0203
#print axioms actual_normalized_quot_ker0203
#print axioms actual_pivot_guard_orbit0203
#print axioms actual_normalized_quot_orbit0203

end RectangularH3.X2
