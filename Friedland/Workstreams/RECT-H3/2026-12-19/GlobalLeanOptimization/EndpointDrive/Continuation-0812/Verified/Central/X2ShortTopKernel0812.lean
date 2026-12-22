import X2ShortTopFamily0812
import X2ShortProjection0812
namespace RectangularH3.X2
noncomputable section
open Matrix G29OneTarget Module Submodule
open scoped TensorProduct BigOperators
variable {a b c : ℕ}
variable {B Q T W WP WC I J : Fin a→Type}
variable [∀g,Fintype (I g)] [∀g,Fintype (J g)]
local notation "F" => Site0203 B Q T
local notation "Raw" => X2RawReceiver0134 ℂ (Fin a) (Fin b) (Fin c) B Q T W WP WC
local notation "Top" => ShortTopMark0812 B Q T b c

/-- At θ=ρ=0 the actual top families cover the full true physical row
projection kernel, including the predecessor-Z strip. -/
theorem short_top_kernel0812 (R : Raw)
    (next prev outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ) (η : ℂ)
    (hNext : ∀g,next (prev g)=g)
    (P : ∀g,(Fin b→ℂ)→ₗ[ℂ](I g→ℂ))
    (Z : ∀g,(Fin c→ℂ)→ₗ[ℂ](J g→ℂ))
    (hP : ∀g, Function.Surjective (P g)) (hZ : ∀g, Function.Surjective (Z g))
    (hPY : ∀g,(P g).ker=span ℂ (Set.range (R.donor g).y))
    (hZZ : ∀g,(Z g).ker=span ℂ (Set.range (Sum.elim (R.donor g).z (R.donor (prev g)).z)))
    (hSpan : ∀g,span ℂ (Set.range (Sum.elim (R.donor g).y (R.donor (prev g)).y))=⊤) :
    (shortProjection0812 P Z).ker ≤
      span ℂ (Set.range (shortTopColumn0812 R next outA outB σ η 0 0 : Top→_)) := by
  classical
  let S := span ℂ (Set.range (shortTopColumn0812 R next outA outB σ η 0 0 : Top→_))
  let Sg (g : Fin a) := S.comap (shortHeadInsert0812 g)
  have hYOwn (g : Fin a) (h : F g) (z : Fin c→ℂ) :
      (R.donor g).y h ⊗ₜ[ℂ] z ∈ Sg g := by
    let L := TensorProduct.mk ℂ (Fin b→ℂ) (Fin c→ℂ) ((R.donor g).y h)
    have hb : span ℂ (Set.range (Pi.basisFun ℂ (Fin c))) ≤ (Sg g).comap L := by
      apply span_le.mpr
      rintro _ ⟨k,rfl⟩
      change shortHeadInsert0812 g ((R.donor g).y h ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) k)∈S
      rw [short_head_insert_pure0812]
      have hMem : shortTopColumn0812 R next outA outB σ η 0 0
          ⟨g,.inl (h,k)⟩ ∈ S := subset_span ⟨_,rfl⟩
      simpa [shortTopColumn0812,Pi.basisFun_apply] using hMem
    rw [Basis.span_eq] at hb
    exact hb Submodule.mem_top
  have hZOwn (g : Fin a) (h : F g) (y : Fin b→ℂ) :
      y ⊗ₜ[ℂ] (R.donor g).z h ∈ Sg g := by
    let L := (TensorProduct.mk ℂ (Fin b→ℂ) (Fin c→ℂ)).flip ((R.donor g).z h)
    have hb : span ℂ (Set.range (Pi.basisFun ℂ (Fin b))) ≤ (Sg g).comap L := by
      apply span_le.mpr
      rintro _ ⟨k,rfl⟩
      change shortHeadInsert0812 g (Pi.basisFun ℂ (Fin b) k ⊗ₜ[ℂ] (R.donor g).z h)∈S
      rw [short_head_insert_pure0812]
      have hMem : shortTopColumn0812 R next outA outB σ η 0 0
          ⟨g,.inr (.inl (k,h))⟩ ∈ S := subset_span ⟨_,rfl⟩
      simpa [shortTopColumn0812,Pi.basisFun_apply] using hMem
    rw [Basis.span_eq] at hb
    exact hb Submodule.mem_top
  have hZPrev (g : Fin a) (h : F (prev g)) (y : Fin b→ℂ) :
      y ⊗ₜ[ℂ] (R.donor (prev g)).z h ∈ Sg g := by
    apply predecessor_strip_complete2320 (R.donor g).y (R.donor (prev g)).y
      ((R.donor (prev g)).z h) (hSpan g) (Sg g) (fun l=>hYOwn g l _)
    intro l
    change shortHeadInsert0812 g ((R.donor (prev g)).y l ⊗ₜ[ℂ] (R.donor (prev g)).z h)∈S
    rw [short_head_insert_pure0812]
    have hMem : shortTopColumn0812 R next outA outB σ η 0 0
        ⟨prev g,.inr (.inr (l,h))⟩ ∈ S := subset_span ⟨_,rfl⟩
    simpa [shortTopColumn0812,hNext] using hMem
  apply short_projection_kernel_of_strips0812 P Z hP hZ S
  · intro g y hy z
    rw [hPY] at hy
    let L := (TensorProduct.mk ℂ (Fin b→ℂ) (Fin c→ℂ)).flip z
    have hh : span ℂ (Set.range (R.donor g).y) ≤ (Sg g).comap L :=
      span_le.mpr (by rintro _ ⟨l,rfl⟩; exact hYOwn g l z)
    have hm : L y ∈ Sg g := hh hy
    change shortHeadInsert0812 g (y⊗ₜ[ℂ]z)∈S at hm
    rwa [short_head_insert_pure0812] at hm
  · intro g z hz y
    rw [hZZ] at hz
    let L := TensorProduct.mk ℂ (Fin b→ℂ) (Fin c→ℂ) y
    have hh : span ℂ (Set.range (Sum.elim (R.donor g).z (R.donor (prev g)).z)) ≤ (Sg g).comap L := by
      apply span_le.mpr
      rintro _ ⟨l,rfl⟩
      cases l with
      | inl l=> exact hZOwn g l y
      | inr l=> exact hZPrev g l y
    have hm : L z ∈ Sg g := hh hz
    change shortHeadInsert0812 g (y⊗ₜ[ℂ]z)∈S at hm
    rwa [short_head_insert_pure0812] at hm
#print axioms short_top_kernel0812
end
end RectangularH3.X2
