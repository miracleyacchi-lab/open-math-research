import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

namespace RectangularH3.MatchingCaseThree

variable {k N D M E J : Type*} [Field k]

/-- Ordinary direct-sum coordinates for the local middle-axis chart. -/
abbrev Middle (k N D M E J : Type*) :=
  k × ((N × D) → k) × (M → k) × (E → k) × (J → k)

variable (j₀ : J)

def donor (x : Middle k N D M E J) : Prop :=
  x.2.2.2.1 = 0 ∧ x.2.2.2.2 = 0

def matchedPrivate (x : Middle k N D M E J) : Prop :=
  x.1 = 0 ∧ x.2.2.1=0 ∧ x.2.2.2.1=0

def offPrivate (h : N) (x : Middle k N D M E J) : Prop :=
  x.1 = x.2.2.2.2 j₀ ∧ ∀ i, x.2.1 (h,i) = 0

def receiverProject (x : Middle k N D M E J) : k × (M → k) × (E → k) :=
  (x.1,x.2.2.1,x.2.2.2.1)

def offProject (h : N) (r x : Middle k N D M E J) (i : D) : k :=
  x.2.1 (h,i)-(x.1-x.2.2.2.2 j₀)*r.2.1 (h,i)

theorem offPrivate_projects_onto_matched (h : N) (y : k × (M → k) × (E → k)) :
    ∃ x : Middle k N D M E J, offPrivate j₀ h x ∧ receiverProject x=y := by
  refine ⟨(y.1,0,y.2.1,y.2.2,fun _ => y.1),⟨rfl,fun _ => rfl⟩,?_⟩
  exact Prod.ext rfl (Prod.ext rfl rfl)

theorem match_kernel_is_private (x : Middle k N D M E J) :
    receiverProject x = 0 ↔ matchedPrivate x := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,congrArg (fun p => p.2.1) h,congrArg (fun p => p.2.2) h⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- Omitting the matched edge leaves a common right inverse from the
unmatched coordinate chunks, regardless of the radial vectors. -/
theorem offProject_joint_onto (r : Middle k N D M E J)
    (y : N → D → k) :
    ∃ x : Middle k N D M E J, donor x ∧ ∀ h i, offProject j₀ h r x i=y h i := by
  refine ⟨(0,fun p => y p.1 p.2,0,0,0),⟨rfl,rfl⟩,?_⟩
  intro h i
  simp [offProject]

/-- In the common donor kernel, W and every matched-only donor coordinate
are available, and the residual E coordinates really are absent. -/
theorem offKernel_project_exact (r : Middle k N D M E J)
    (y : k × (M → k) × (E → k)) :
    (∃ x : Middle k N D M E J, donor x ∧
        (∀ h i, offProject j₀ h r x i=0) ∧ receiverProject x=y) ↔ y.2.2=0 := by
  constructor
  · rintro ⟨x,hx,_,hy⟩
    exact (congrArg (fun v => v.2.2) hy).symm.trans hx.1
  · intro hy
    let x : Middle k N D M E J := (y.1,fun p => y.1*r.2.1 p,y.2.1,0,0)
    refine ⟨x,⟨rfl,rfl⟩,?_,?_⟩
    · intro h i
      simp [x,offProject]
    · exact Prod.ext rfl (Prod.ext rfl hy.symm)

/-- The private plane plus the chosen radial line is exactly the kernel
of the explicit off-matching projection. -/
theorem offProject_ker (h : N) (r x : Middle k N D M E J) (hr : donor r)
    (hr₁ : r.1=1) :
    (∀ i, offProject j₀ h r x i=0) ↔
      ∃ y : Middle k N D M E J, offPrivate j₀ h y ∧ ∃ s : k, x=y+s • r := by
  constructor
  · intro hx
    let s := x.1-x.2.2.2.2 j₀
    let y := x-s • r
    refine ⟨y,⟨?_,?_⟩,s,?_⟩
    · change x.1-s*r.1=(x.2.2.2.2-s • r.2.2.2.2) j₀
      rw [hr₁,hr.2,mul_one,smul_zero,sub_zero]
      dsimp [s]
      ring
    · intro i
      exact hx i
    · exact (sub_add_cancel x (s • r)).symm
  · rintro ⟨y,hy,s,rfl⟩ i
    have h₁ := hy.1
    have hi := hy.2 i
    change y.2.1 (h,i)+s*r.2.1 (h,i) -
      (y.1+s*r.1 - (y.2.2.2.2 j₀+s*r.2.2.2.2 j₀))*r.2.1 (h,i)=0
    rw [h₁,hi,hr₁,hr.2]
    simp

#print axioms offPrivate_projects_onto_matched
#print axioms offKernel_project_exact
#print axioms offProject_ker
end RectangularH3.MatchingCaseThree
