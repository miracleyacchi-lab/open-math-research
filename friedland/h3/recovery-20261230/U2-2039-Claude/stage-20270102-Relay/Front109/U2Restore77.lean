import U2Limit77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 36000
variable {σ I J G : Type} {m p : ℕ}

theorem reg54 (x : σ → ℂ) (Φ : C m →ₗ[ℂ] (J → ℂ)) (s : (σ → ℂ) → C m)
    (v w : C m) (u : Fin m) (reg : ∀ i,RatioAt x (fun y => s y i))
    (sep : ∀ i, i≠u → w i≠0 → s x i≠s x u) (k : J) :
    RatioAt x (fun y => eval54 Φ (s y) v w u k) := by
  simp only [eval54,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply RatioAt.sum
  intro j
  by_cases hj : j=u
  · subst j
    simp only [sub_self,zero_div,mul_zero,zero_mul]
    exact RatioAt.const _
  by_cases z : w j=0
  · simp only [z,zero_mul]
    exact RatioAt.const _
  exact ((RatioAt.const _).mul ((RatioAt.const _).div ((reg j).sub (reg u))
    (sub_ne_zero.mpr (sep j hj z)))).mul (RatioAt.const _)

theorem speed54 (Φ : C m →ₗ[ℂ] (J → ℂ)) (s w : C m) (u : Fin m) (η : ℂ)
    (hw : Supp p w) :
    eval54 Φ s (speed p η) w u = η⁻¹ • eval54 Φ s (speed p 1) w u := by
  by_cases b : u.val<p
  · rw [basic54 _ _ _ _ _ hw b,basic54 _ _ _ _ _ hw b,smul_zero]
  rw [outer54 _ _ _ _ _ hw (by omega),outer54 _ _ _ _ _ hw (by omega)]
  simp

/-- In one common output space, F and H include the tensor with the
    third vector and extension by zero into the A and B components.
    Ordinary columns are represented by w=0. -/
structure Row54 (σ J : Type) where
  m : ℕ
  p : ℕ
  s : (σ → ℂ) → C m
  v : C m
  w : C m
  u : Fin m
  F : C m →ₗ[ℂ] (J → ℂ)
  H : C m →ₗ[ℂ] (J → ℂ)
  fixed : J → ℂ
  fast : Bool
  supported : Supp p w

namespace Row54
variable (r : Row54 σ J)

def partA (y : σ → ℂ) := r.fixed + eval54 r.F (r.s y) r.v r.w r.u
def partB (y : σ → ℂ) := eval54 r.H (r.s y) (speed r.p 1) r.w r.u
def initial (y : σ → ℂ) := if r.fast then r.partB y else r.partA y
def actual (y : σ → ℂ) (η : ℂ) :=
  r.partA y + eval54 r.H (r.s y) (speed r.p η) r.w r.u

def Valid (x : σ → ℂ) :=
  (∀ i,RatioAt x (fun y => r.s y i)) ∧
  (∀ i, i≠r.u → r.w i≠0 → r.s x i≠r.s x r.u) ∧
  (r.fast=false → ∀ y, r.partB y=0)

theorem regular (x : σ → ℂ) (h : r.Valid x) (k : J) :
    RatioAt x (fun y => r.initial y k) := by
  unfold initial
  cases r.fast
  · simp only [Bool.false_eq_true,ite_false,partA,Pi.add_apply]
    exact (RatioAt.const _).add (reg54 _ _ _ _ _ _ h.1 h.2.1 k)
  simp only [ite_true,partB]
  exact reg54 _ _ _ _ _ _ h.1 h.2.1 k

theorem actual_eq (x : σ → ℂ) (h : r.Valid x) (y : σ → ℂ) (η : ℂ) :
    r.actual y η = if r.fast then r.partA y+η⁻¹ • r.partB y else r.partA y := by
  unfold actual
  rw [speed54 _ _ _ _ _ r.supported]
  change r.partA y+η⁻¹ • r.partB y = _
  cases e : r.fast
  · simp [h.2.2 e]
  simp

end Row54

/-- Algebraic return of all fast and slow difference-quotient columns,
    simultaneously for all finite tests. -/
theorem restore54 [Fintype I] [Fintype J] [Fintype G]
    (R : G → I → Row54 σ J) (x : σ → ℂ) (h : ∀ g i,(R g i).Valid x)
    {Good : (σ → ℂ) → Prop} (op : Often Good) :
    ∃ (y : σ → ℂ) (η : ℂ), Good y ∧ η≠0 ∧
      ∀ g,dim54 (fun i => (R g i).initial x) ≤ dim54 (fun i => (R g i).actual y η) := by
  let fast := fun g i => (R g i).fast
  let A := fun g y i => (R g i).partA y
  let B := fun g y i => (R g i).partB y
  have keep : Often (fun _ : Unit → ℂ => True) := ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨y,η,good,_,ne,rank⟩ := two_limits fast A B x
    (fun g i j => (R g i).regular x (h g i) j) op keep
  refine ⟨y,η (),good,ne,fun g => ?_⟩
  have e : (fun i => (R g i).actual y (η ())) = moving (fast g) (A g y) (B g y) (η ()) :=
    funext fun i => (R g i).actual_eq x (h g i) y (η ())
  rw [e]
  exact rank g

#print axioms reg54
#print axioms restore54
end
end RectangularH3.U2Jan.High77
