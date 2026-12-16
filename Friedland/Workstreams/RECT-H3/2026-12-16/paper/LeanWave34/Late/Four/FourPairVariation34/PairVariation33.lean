import PairShare32

/-! Polynomial interpolation on finite-dimensional *domains*, without
requiring that the space of tests itself be finite-dimensional. -/
namespace RectangularH3.Four.Jet
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {A V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Vary (f : (A → ℂ) → V) : Prop :=
  ∀ h : V →ₗ[ℂ] ℂ, ∃ p : MvPolynomial A ℂ, ∀ x,h (f x)=eval x p

namespace Vary
variable {f : (A → ℂ) → V} {g : (A → ℂ) → W}

theorem fixed (v : V) : Vary (A:=A) (fun _ => v) := by
  intro h
  exact ⟨C (h v),fun x => (eval_C _).symm⟩

theorem scalar (f : (A → ℂ) → ℂ) (p : MvPolynomial A ℂ) (h : ∀ x,f x=eval x p) :
    Vary f := by
  intro g
  refine ⟨p*C (g 1),fun x => ?_⟩
  have he := map_smul g (f x) (1:ℂ)
  simpa only [smul_eq_mul,mul_one,map_mul,eval_C,←h x] using he

theorem comp (h : Vary f) (L : V →ₗ[ℂ] W) : Vary (fun x => L (f x)) :=
  fun a => h (a.comp L)

theorem add {k : (A → ℂ) → V} (h : Vary f) (h' : Vary k) :
    Vary (fun x => f x+k x) := by
  intro L
  obtain ⟨p,hp⟩ := h L
  obtain ⟨q,hq⟩ := h' L
  exact ⟨p+q,fun x => by rw [map_add,hp,hq,map_add]⟩

theorem prod (h : Vary f) (h' : Vary g) : Vary (fun x => (f x,g x)) := by
  have he := (h.comp (LinearMap.inl ℂ V W)).add (h'.comp (LinearMap.inr ℂ V W))
  simpa using he

theorem scale (p : MvPolynomial A ℂ) (h : Vary f) :
    Vary (fun x => eval x p • f x) := by
  intro L
  obtain ⟨q,hq⟩ := h L
  exact ⟨p*q,fun x => by rw [map_smul,hq,smul_eq_mul,map_mul]⟩

theorem assemble {I : Type*} [Fintype I] (f : (A → ℂ) → I → V)
    (h : ∀ i,Vary (fun x => f x i)) : Vary f := by
  classical
  intro L
  choose p hp using fun i => h i (L.comp (LinearMap.single ℂ (fun _ : I => V) i))
  refine ⟨∑ i,p i,fun x => ?_⟩
  have he : f x=∑ i,LinearMap.single ℂ (fun _ : I => V) i (f x i) := by
    funext i
    simp [Pi.single_apply]
  rw [he,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => hp i x)

theorem universal (F : (A → ℂ) → V →ₗ[ℂ] W)
    (h : ∀ v,Vary (fun x => F x v)) (x : A → ℂ) [Module.Finite ℂ V]
    (hi : ∀ v,F x v=0 → v=0) : Contact.Generic (fun z => ∀ v,F z v=0 → v=0) := by
  classical
  let I := Fin (Module.finrank ℂ V)
  let d := (Module.finBasis ℂ V).equivFun
  have hj : Function.Injective (F x) := by
    intro v u hu
    exact sub_eq_zero.mp (hi (v-u) (by rw [map_sub,hu,sub_self]))
  obtain ⟨G,hG⟩ := (F x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let H := d.toLinearMap.comp G
  let T (z) := H.comp ((F z).comp d.symm.toLinearMap)
  have ht (z) (v : I → ℂ) : T z v=d (G (F z (d.symm v))) := rfl
  have he (i j : I) : ∃ p : MvPolynomial A ℂ,∀ z,
      LinearMap.toMatrix' (T z) i j=eval z p :=
    h (d.symm (Pi.single j 1)) ((LinearMap.proj i).comp H)
  choose p hp using he
  let M : Matrix I I (MvPolynomial A ℂ) := Matrix.of p
  have hm (z) (v : I → ℂ) : (M.map (eval z)).mulVec v = T z v := by
    have m : M.map (eval z) = LinearMap.toMatrix' (T z) := by
      ext i j
      exact (hp i j z).symm
    rw [m,LinearMap.toMatrix'_mulVec]
  have hx (v : I → ℂ) : (M.map (eval x)).mulVec v=v := by
    rw [hm,ht]
    have hu : G (F x (d.symm v))=d.symm v := DFunLike.congr_fun hG _
    rw [hu,LinearEquiv.apply_symm_apply]
  refine (Contact.generic_injective M ⟨x,fun u v hv => (hx u).symm.trans (hv.trans (hx v))⟩).mono ?_
  intro z hz v hv
  apply d.injective
  rw [map_zero]
  apply hz
  rw [Matrix.mulVec_zero,hm,ht,LinearEquiv.symm_apply_apply,hv,map_zero,map_zero]

#print axioms fixed
#print axioms scalar
#print axioms assemble
#print axioms universal
end Vary
end
end RectangularH3.Four.Jet

/-! A fixed comparison chart includes precisely the original diagonal
and non-collision rows. The endpoint may keep the same tests after a
change of slopes preserving the relevant inequalities. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins MvPolynomial
open scoped BigOperators
variable {I J P C A : Type*} [AddCommGroup C] [Module ℂ C]
variable (ι : J → I) (a s : I → ℂ) (y : I → P → ℂ) (z : I → C)
  (p r : ℕ) (U V : Double P C →ₗ[ℂ] Sheet P C)

def coRows : Double P C →ₗ[ℂ] (Good ι a → ℂ) where
  toFun f q := diff p (s (ι q.val.2)) (s q.val.1) * U f (y (ι q.val.2)) (z q.val.1) +
      diff r (s (ι q.val.2)) (s q.val.1) * V f (y (ι q.val.2)) (z q.val.1)
  map_add' := by
    intro f g;funext q
    simp only [map_add,LinearMap.add_apply,Pi.add_apply];ring
  map_smul' := by
    intro e f;funext q
    simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul];ring

def mask := (LinearMap.range (free ι a y)).mkQ.comp (coRows ι a s y z p r U V)

theorem mask_start : mask ι a a y z p r U V=dual ι a y z p r U V := rfl

theorem mask_zero (f : Double P C)
    (h : ∀ i j,a (ι j)≠a i → s (ι j)≠s i)
    (hm : Missing ι s y z p r (U f) (V f)) :
    mask ι a s y z p r U V f=0 := by
  rw [mask,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ,LinearMap.mem_range]
  obtain ⟨L,hL⟩ := hm
  exact ⟨L,funext fun q => (hL _ _ (q.property.imp (h _ _) id)).symm⟩

def variation (p : ℕ) (i j : A) : MvPolynomial A ℂ :=
  ∑ a ∈ Finset.range p,(X i)^a * (X j)^(p-1-a)

theorem variation_eval (p : ℕ) (i j : A) (x : A → ℂ) :
    eval x (variation p i j)=diff p (x i) (x j) := by
  simp only [variation,diff,map_sum,map_mul,map_pow,eval_X]

theorem mask_vary [Fintype I] [Fintype J] (b : I → A) (f : Double P C) :
    Vary (fun x : A → ℂ => mask ι a (x ∘ b) y z p r U V f) := by
  classical
  let F (x : A → ℂ) := coRows ι a (x ∘ b) y z p r U V f
  have hv : Vary F := by
    refine Vary.assemble F ?_
    intro q
    let i := b (ι q.val.2)
    let j := b q.val.1
    let u := U f (y (ι q.val.2)) (z q.val.1)
    let v := V f (y (ι q.val.2)) (z q.val.1)
    apply Vary.scalar (fun x => F x q) (variation p i j * MvPolynomial.C u +
      variation r i j * MvPolynomial.C v)
    intro x
    rw [map_add,map_mul,map_mul,variation_eval,variation_eval,eval_C,eval_C]
    rfl
  exact hv.comp (LinearMap.range (free ι a y)).mkQ

#print axioms mask_start
#print axioms mask_zero
#print axioms mask_vary
end
end RectangularH3.Four.Jet

/-! Polynomial direct rows in all slopes, even though the raw normal-arm
row set is indexed by the entire third space. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins MvPolynomial
variable {J S K P C A : Type*} [AddCommGroup C] [Module ℂ C]
variable (τ : S → J) (Y : J ⊕ S → P → ℂ) (Z : J ⊕ S → C) (W : K → P → ℂ) (R : K → C)
    (f : Double P C)

def hTilt : (K → ℂ) →ₗ[ℂ] (HTag J S K C → ℂ) where
  toFun T := fun
    | .normal i w => T i * f.2 (W i) w
    | _ => 0
  map_add' := by
    intro t u;funext i;cases i <;> simp [add_mul]
  map_smul' := by
    intro e t;funext i;cases i <;> simp [mul_assoc]

def gTilt : (J → ℂ) →ₗ[ℂ] (GTag J S K C τ → ℂ) where
  toFun t := fun
    | .normal i w => t (index τ i) * f.2 (Y i) w
    | .edge s => t (τ s) * f.2 (Y (.inr s)) (Z (.inl (τ s)))
    | _ => 0
  map_add' := by
    intro t u;funext i;cases i <;> simp [add_mul]
  map_smul' := by
    intro e t;funext i;cases i <;> simp [mul_assoc]

theorem slopes_vary {I : Type*} [Fintype I] (b : I → A) :
    Vary (fun x : A → ℂ => x ∘ b) := by
  refine Vary.assemble (fun x : A → ℂ => x ∘ b) ?_
  intro i
  exact Vary.scalar (fun x : A → ℂ => x (b i)) (X (b i)) (fun _ => (eval_X _).symm)

theorem hrow_vary [Fintype K] (b : K → A) :
    Vary (fun x : A → ℂ => LinearMap.pi (hRow τ (x ∘ b) Y Z W R) f) := by
  have h : (fun x : A → ℂ => LinearMap.pi (hRow τ (x ∘ b) Y Z W R) f) =
      (fun x => LinearMap.pi (hRow τ 0 Y Z W R) f + hTilt (J:=J) (S:=S) W f (x ∘ b)) := by
    funext x i
    cases i <;> simp [hRow,hTilt]
  rw [h]
  exact (Vary.fixed _).add ((slopes_vary b).comp _)

theorem grow_vary [Fintype J] (b : J → A) :
    Vary (fun x : A → ℂ => LinearMap.pi (gRow τ (x ∘ b) Y Z W R) f) := by
  have h : (fun x : A → ℂ => LinearMap.pi (gRow τ (x ∘ b) Y Z W R) f) =
      (fun x => LinearMap.pi (gRow τ 0 Y Z W R) f + gTilt (K:=K) τ Y Z f (x ∘ b)) := by
    funext x i
    cases i <;> simp [gRow,gTilt]
  rw [h]
  exact (Vary.fixed _).add ((slopes_vary b).comp _)

#print axioms hrow_vary
#print axioms grow_vary
end
end RectangularH3.Four.Jet
