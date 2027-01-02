import U2Motion77
import U2Fraction
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 42000
variable {σ I J G : Type} [Fintype I] [Fintype J] [Fintype G]
open Repeat (Poly)
def dim54 (F : I → J → ℂ) := finrank ℂ ↥(span ℂ (Set.range F))

/-- A column can have its own denominator; only its value at the
    distinguished point has to be regular. -/
theorem rational54 (F : (σ → ℂ) → I → J → ℂ) (x : σ → ℂ)
    (hf : ∀ i j, RatioAt x (fun y => F y i j)) :
    Often fun y => dim54 (F x) ≤ dim54 (F y) := by
  choose p d one eq using fun i => RatioAt.scale (fun y => F y i) (hf i)
  have ev (y : σ → ℂ) (i : I) : evalRows p y i = d i y • F y i := funext (eq i y)
  have e : evalRows p x = F x := funext fun i => by rw [ev,one,one_smul]
  refine (lower p x).mono ?_
  intro y t
  unfold space at t
  rw [e] at t
  apply t.trans
  apply Submodule.finrank_mono
  rw [span_le]
  rintro _ ⟨i,rfl⟩
  rw [ev]
  exact smul_mem _ _ (subset_span ⟨i,rfl⟩)

def leading (fast : I → Bool) (A B : I → J → ℂ) (i : I) :=
  if fast i then B i else A i

def moving (fast : I → Bool) (A B : I → J → ℂ) (η : ℂ) (i : I) :=
  if fast i then A i+η⁻¹ • B i else A i

theorem return54 (fast : I → Bool) (A B : I → J → ℂ) :
    Often fun η : Unit → ℂ => dim54 (leading fast A B)≤dim54 (moving fast A B (η ())) := by
  let F : (Unit → ℂ) → I → J → ℂ := fun η i => if fast i then η () • A i+B i else A i
  have op := rational54 F 0 (by
    intro i j
    by_cases h : fast i=true
    · simp only [F,h,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact ((RatioAt.coord ()).mul (RatioAt.const _)).add (RatioAt.const _)
    simp only [F,h]
    exact RatioAt.const _)
  have ne : Often fun η : Unit → ℂ => η ()≠0 :=
    ⟨MvPolynomial.X (),MvPolynomial.X_ne_zero _,fun η hyp => by simpa using hyp⟩
  have e : F 0=leading fast A B := by ext i j; simp [F,leading]
  refine (ne.both op).mono ?_
  rintro η ⟨nz,t⟩
  rw [e] at t
  let c : I → ℂ := fun i => if fast i then η () else 1
  have h (i : I) : c i ≠ 0 := by unfold c;split <;> simp [nz]
  have eq : F η = fun i => c i • moving fast A B (η ()) i := by
    funext i
    by_cases h : fast i=true
    · simp [F,c,moving,h,smul_add,smul_inv_smul₀ nz]
    simp [F,c,moving,h]
  unfold dim54 at t
  rw [eq,Repeat.scale_span _ c h] at t
  exact t

/-- First undo the collision of the q slopes. Then use one nonzero η
    for every test. A in a fast column can be singular at collision. -/
theorem two_limits (fast : G → I → Bool) (A B : G → (σ → ℂ) → I → J → ℂ)
    (x : σ → ℂ) (hf : ∀ g i j, RatioAt x
      (fun y => leading (fast g) (A g y) (B g y) i j))
    {Good : (σ → ℂ) → Prop} (op : Often Good)
    {Keep : (Unit → ℂ) → Prop} (keep : Often Keep) :
    ∃ (y : σ → ℂ) (η : Unit → ℂ), Good y ∧ Keep η ∧ η () ≠ 0 ∧
      ∀ g, dim54 (leading (fast g) (A g x) (B g x)) ≤
        dim54 (moving (fast g) (A g y) (B g y) (η ())) := by
  have one := Often.all fun g => rational54 (fun y => leading (fast g) (A g y) (B g y)) x (hf g)
  obtain ⟨y,hy,h⟩ := (op.both one).get
  have two := Often.all fun g => return54 (fast g) (A g y) (B g y)
  have ne : Often fun η : Unit → ℂ => η ()≠0 :=
    ⟨MvPolynomial.X (),MvPolynomial.X_ne_zero _,fun η hyp => by simpa using hyp⟩
  obtain ⟨η,k,n,r⟩ := (keep.both (ne.both two)).get
  exact ⟨y,η,hy,k,n,fun g => (h g).trans (r g)⟩

#print axioms rational54
#print axioms return54
#print axioms two_limits
end
end RectangularH3.U2Jan.High77
