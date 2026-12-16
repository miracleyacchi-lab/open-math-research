import PairFibers32
import OddAgree29
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! The direct directional rows, as explicit affine pencils in all
third factors. The divided rows are handled separately below. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins.Shape.Opposite.Asym
variable {J S K P C : Type*} [AddCommGroup C] [Module ℂ C]
abbrev Double (P C : Type*) [AddCommGroup C] [Module ℂ C] := Sheet P C × Sheet P C

def see (d : Bool) (x : P → ℂ) (z : C) : Double P C →ₗ[ℂ] ℂ where
  toFun f := if d then f.2 x z else f.1 x z
  map_add' := by intro f g;cases d <;> rfl
  map_smul' := by intro s f;cases d <;> rfl

@[simp] theorem see_zero (x : P → ℂ) (z : C) (f : Double P C) :
    see false x z f=f.1 x z := rfl
@[simp] theorem see_one (x : P → ℂ) (z : C) (f : Double P C) :
    see true x z f=f.2 x z := rfl

theorem see_line (d : Bool) (y : P → ℂ) (e : ℂ) (z z' : C) (f : Double P C) :
    see d y (line e z z') f=see d y z f+e*(see d y z' f-see d y z f) := by
  cases d <;> simp [line]

variable (τ : S → J) (t : J → ℂ) (T : K → ℂ)
    (Y : J ⊕ S → P → ℂ) (Z : J ⊕ S → C) (W : K → P → ℂ) (R : K → C)

inductive HTag (J S K C : Type*)
  | normal (i : K) (w : C)
  | hit (i : J ⊕ S) (d : Bool)
  | across (i j : K) (d : Bool)
  | next (s : S)
  | back (s : S)

def hRow : HTag J S K C → Double P C →ₗ[ℂ] ℂ
  | .normal i w => see false (W i) w + T i • see true (W i) w
  | .hit i d => see d (Y i) (Z i)
  | .across i j d => see d (W j) (R i)
  | .next s => see true (Y (.inr s)) (Z (.inl (τ s)))
  | .back s => see true (Y (.inl (τ s))) (Z (.inr s))

theorem hRow_zero (f : Double P C) :
    LinearMap.pi (hRow τ T Y Z W R) f=0 ↔
    Rad T W f.1 f.2 ∧ Hit Y Z f.1 f.2 ∧
    (∀ i j, f.1 (W j) (R i)=0 ∧ f.2 (W j) (R i)=0) ∧ Collided τ Y Z f.2 := by
  constructor
  · intro h
    exact ⟨fun i w => congrFun h (.normal i w),
      fun i => ⟨congrFun h (.hit i false),congrFun h (.hit i true)⟩,
      fun i j => ⟨congrFun h (.across i j false),congrFun h (.across i j true)⟩,
      fun s => ⟨congrFun h (.next s),congrFun h (.back s)⟩⟩
  · rintro ⟨hn,hh,ha,hc⟩
    funext r
    cases r with
    | normal i w => exact hn i w
    | hit i d => cases d;exact (hh i).1;exact (hh i).2
    | across i j d => cases d;exact (ha i j).1;exact (ha i j).2
    | next s => exact (hc s).1
    | back s => exact (hc s).2

inductive GTag (J S K C : Type*) (τ : S → J)
  | normal (i : J ⊕ S) (w : C)
  | hit (i : K) (d : Bool)
  | regular (i : J ⊕ S) (j : J) (d : Bool)
  | other (i : J ⊕ S) (s : S) (hne : i ≠ .inl (τ s)) (d : Bool)
  | edge (s : S)

def gRow : GTag J S K C τ → Double P C →ₗ[ℂ] ℂ
  | .normal i w => see false (Y i) w + t (index τ i) • see true (Y i) w
  | .hit i d => see d (W i) (R i)
  | .regular i j d => see d (Y (.inl j)) (Z i)
  | .other i s _ d => see d (Y (.inr s)) (Z i)
  | .edge s => see false (Y (.inr s)) (Z (.inl (τ s))) +
      t (τ s) • see true (Y (.inr s)) (Z (.inl (τ s)))

theorem gRow_zero (f : Double P C) :
    LinearMap.pi (gRow τ t Y Z W R) f=0 ↔
    Rad (t ∘ index τ) Y f.1 f.2 ∧ Hit W R f.1 f.2 ∧ Shadow τ t f.1 f.2 Y Z := by
  constructor
  · intro h
    exact ⟨fun i w => congrFun h (.normal i w),
      fun i => ⟨congrFun h (.hit i false),congrFun h (.hit i true)⟩,
      fun i j => ⟨congrFun h (.regular i j false),congrFun h (.regular i j true)⟩,
      fun i s he => ⟨congrFun h (.other i s he false),congrFun h (.other i s he true)⟩,
      fun s => congrFun h (.edge s)⟩
  · rintro ⟨hn,hh,hs⟩
    funext r
    cases r with
    | normal i w => exact hn i w
    | hit i d => cases d;exact (hh i).1;exact (hh i).2
    | regular i j d => cases d;exact (hs.regular i j).1;exact (hs.regular i j).2
    | other i s he d => cases d;exact (hs.other i s he).1;exact (hs.other i s he).2
    | edge s => exact hs.line s

variable (Z' : J ⊕ S → C) (R' : K → C) (e : ℂ) (f : Double P C)
theorem hRow_line : LinearMap.pi (hRow τ T Y (line e Z Z') W (line e R R')) f=
    LinearMap.pi (hRow τ T Y Z W R) f +
    e • ((LinearMap.pi (hRow τ T Y Z' W R')-LinearMap.pi (hRow τ T Y Z W R)) f) := by
  funext r
  cases r <;> simp only [LinearMap.pi_apply,LinearMap.sub_apply,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,hRow,line_app,see_line]
  ring

theorem gRow_line : LinearMap.pi (gRow τ t Y (line e Z Z') W (line e R R')) f=
    LinearMap.pi (gRow τ t Y Z W R) f +
    e • ((LinearMap.pi (gRow τ t Y Z' W R')-LinearMap.pi (gRow τ t Y Z W R)) f) := by
  funext r
  cases r <;> simp only [LinearMap.pi_apply,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    gRow,line_app,see_line] <;> ring

#print axioms hRow_zero
#print axioms gRow_zero
#print axioms hRow_line
#print axioms gRow_line
end
end RectangularH3.Four.Jet

/-! Quotient away exactly the free linear evaluations on the admissible
comparisons. Only non-colliding rows and the true diagonal are available;
the off-diagonal twin row is never postulated. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape.Opposite.Asym
variable {I J P C : Type*} [AddCommGroup C] [Module ℂ C]
variable (ι : J → I) (s : I → ℂ) (y : I → P → ℂ)
    (z z' : I → C) (p r : ℕ)

abbrev Good := {a : I × J // s (ι a.2)≠s a.1 ∨ ι a.2=a.1}

def free : (I → (P → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] (Good ι s → ℂ) where
  toFun L a := L a.val.1 (y (ι a.val.2))
  map_add' := by intro f g;rfl
  map_smul' := by intro u f;rfl

variable (U V : Double P C →ₗ[ℂ] Sheet P C)

def slope : Double P C →ₗ[ℂ] (Good ι s → ℂ) where
  toFun f a := diff p (s (ι a.val.2)) (s a.val.1) * U f (y (ι a.val.2)) (z a.val.1) +
      diff r (s (ι a.val.2)) (s a.val.1) * V f (y (ι a.val.2)) (z a.val.1)
  map_add' := by
    intro f g;funext a
    simp only [map_add,LinearMap.add_apply,Pi.add_apply];ring
  map_smul' := by
    intro e f;funext a
    simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul];ring

def dual := (LinearMap.range (free ι s y)).mkQ.comp (slope ι s y z p r U V)

theorem dual_zero (f : Double P C) : dual ι s y z p r U V f=0 ↔
    Missing ι s y z p r (U f) (V f) := by
  rw [dual,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ,LinearMap.mem_range]
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L,fun i j h' => (congrFun h ⟨(i,j),h'⟩).symm⟩
  · rintro ⟨L,h⟩
    exact ⟨L,funext (fun a => (h _ _ a.property).symm)⟩

theorem dual_line (e : ℂ) (f : Double P C) :
    dual ι s y (line e z z') p r U V f = dual ι s y z p r U V f +
      e • ((dual ι s y z' p r U V-dual ι s y z p r U V) f) := by
  have h : slope ι s y (line e z z') p r U V f = slope ι s y z p r U V f+
      e • (slope ι s y z' p r U V f-slope ι s y z p r U V f) := by
    funext a
    simp only [slope,LinearMap.coe_mk,AddHom.coe_mk,line,map_add,map_smul,
      map_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [dual,LinearMap.comp_apply,LinearMap.sub_apply,h,map_add,map_smul,map_sub]

#print axioms dual_zero
#print axioms dual_line
end
end RectangularH3.Four.Jet

/-! Intersect the two ambient tests in the *same* third factors.
This step requires no simultaneous determinant assumption. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins.Shape.Opposite.Asym

section
variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
theorem meet (F G : V →ₗ[ℂ] W) (A B : V →ₗ[ℂ] U)
    (hf : ∀ v, F v=0 → v=0) (hb : ∀ v, B v=0 → v=0) :
    ∃ e : ℂ, (∀ v, F v+e • ((G-F) v)=0 → v=0) ∧
              (∀ v, A v+e • ((B-A) v)=0 → v=0) := by
  classical
  let d := (Module.finBasis ℂ V).equivFun
  obtain ⟨e,hg,ha⟩ := two (F.comp d.symm.toLinearMap) (G.comp d.symm.toLinearMap)
    (A.comp d.symm.toLinearMap) (B.comp d.symm.toLinearMap)
    (fun x h => d.symm.injective ((hf _ h).trans (map_zero d.symm).symm))
    (fun x h => d.symm.injective ((hb _ h).trans (map_zero d.symm).symm))
  refine ⟨e,fun v h => d.injective ?_,fun v h => d.injective ?_⟩
  · rw [map_zero]
    apply hg
    simpa using h
  · rw [map_zero]
    apply ha
    simpa using h
end

variable {J S K P C : Type*} [AddCommGroup C] [Module ℂ C]
variable (τ : S → J) (t : J → ℂ) (T : K → ℂ)
    (Y : J ⊕ S → P → ℂ) (Z : J ⊕ S → C) (W : K → P → ℂ) (R : K → C)
    (p r w : ℕ)

def hm := (LinearMap.pi (hRow τ T Y Z W R)).prod
  (dual Sum.inl (t ∘ index τ) Y Z p r (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _))

def gm := (LinearMap.pi (gRow τ t Y Z W R)).prod
  (dual id T W R w 0 (LinearMap.snd ℂ _ _) 0)

theorem hm_zero : DetectH τ t T Y Z W R p r ↔ ∀ f, hm τ t T Y Z W R p r f=0 → f=0 := by
  constructor
  · intro h f hf
    have hs := (hRow_zero τ T Y Z W R f).mp (congrArg Prod.fst hf)
    have hm' := (dual_zero Sum.inl (t ∘ index τ) Y Z p r
      (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _) f).mp (congrArg Prod.snd hf)
    exact Prod.ext_iff.mpr (h _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hm')
  · intro h U V hn hh ha hc hd
    have he := h (U,V) (Prod.ext ((hRow_zero τ T Y Z W R (U,V)).mpr ⟨hn,hh,ha,hc⟩)
      ((dual_zero Sum.inl (t ∘ index τ) Y Z p r
        (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _) (U,V)).mpr hd))
    exact Prod.ext_iff.mp he

theorem gm_zero : DetectG τ t T Y Z W R w ↔ ∀ f, gm τ t T Y Z W R w f=0 → f=0 := by
  constructor
  · intro h f hf
    have hs := (gRow_zero τ t Y Z W R f).mp (congrArg Prod.fst hf)
    have hm' := (dual_zero id T W R w 0 (LinearMap.snd ℂ _ _) 0 f).mp (congrArg Prod.snd hf)
    exact Prod.ext_iff.mpr (h _ _ hs.1 hs.2.1 hs.2.2 hm')
  · intro h U V hn hh hs hd
    have he := h (U,V) (Prod.ext ((gRow_zero τ t Y Z W R (U,V)).mpr ⟨hn,hh,hs⟩)
      ((dual_zero id T W R w 0 (LinearMap.snd ℂ _ _) 0 (U,V)).mpr hd))
    exact Prod.ext_iff.mp he

variable [Fintype P] [Module.Finite ℂ C]
theorem third_meet (Z' : J ⊕ S → C) (R' : K → C)
    (hh : DetectH τ t T Y Z W R p r) (hg : DetectG τ t T Y Z' W R' w) :
    ∃ (Z₀ : J ⊕ S → C) (R₀ : K → C), DetectH τ t T Y Z₀ W R₀ p r ∧
      DetectG τ t T Y Z₀ W R₀ w := by
  obtain ⟨e,hu,hv⟩ := meet (hm τ t T Y Z W R p r) (hm τ t T Y Z' W R' p r)
    (gm τ t T Y Z W R w) (gm τ t T Y Z' W R' w)
    ((hm_zero _ _ _ _ _ _ _ _ _).mp hh) ((gm_zero _ _ _ _ _ _ _ _).mp hg)
  refine ⟨line e Z Z',line e R R',(hm_zero _ _ _ _ _ _ _ _ _).mpr ?_,
    (gm_zero _ _ _ _ _ _ _ _).mpr ?_⟩
  · intro f hf
    apply hu
    refine Eq.trans ?_ hf
    exact Prod.ext (hRow_line τ T Y Z W R Z' R' e f).symm
      (dual_line Sum.inl (t ∘ index τ) Y Z Z' p r (LinearMap.fst ℂ _ _)
        (LinearMap.snd ℂ _ _) e f).symm
  · intro f hf
    apply hv
    refine Eq.trans ?_ hf
    exact Prod.ext (gRow_line τ t Y Z W R Z' R' e f).symm
      (dual_line id T W R R' w 0 (LinearMap.snd ℂ _ _) 0 e f).symm

#print axioms meet
#print axioms hm_zero
#print axioms gm_zero
#print axioms third_meet
end
end RectangularH3.Four.Jet
