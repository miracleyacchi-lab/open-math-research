import PairFrames36
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Coordinates for lifting the augmented ordinary witness back to a
paired G witness. In particular the simultaneously chosen δ rows are
actual partner coordinates, not separate abstract functionals. -/
namespace RectangularH3.Four.Jet.Block
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite
open scoped BigOperators Classical
open Module LinearMap
variable {P E S I : Type*} [Fintype P] [Fintype E] [Fintype S] {k p l : ℕ}

structure Chart (R : (P → ℂ) →ₗ[ℂ] S → ℂ) (E : Type*) where
  pin : (S → ℂ) →ₗ[ℂ] P → ℂ
  ins : (E → ℂ) →ₗ[ℂ] P → ℂ
  out : (P → ℂ) →ₗ[ℂ] E → ℂ
  eval_pin : ∀ z,R (pin z)=z
  eval_ins : ∀ v,R (ins v)=0
  clear_pin : ∀ z,out (pin z)=0
  clear_ins : ∀ v,out (ins v)=v
  split : ∀ w,ins (out w) + pin (R w)=w

theorem chart (R : (P → ℂ) →ₗ[ℂ] S → ℂ) (r : (S → ℂ) →ₗ[ℂ] P → ℂ)
    (hr : ∀ s,R (r s)=s) (hd : Fintype.card E+Fintype.card S=Fintype.card P) :
    ∃ C : Chart R E,C.pin=r := by
  have hs : Function.Surjective R := fun z => ⟨r z,hr z⟩
  have ha := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi,Module.finrank_pi] at ha
  let e : (E → ℂ) ≃ₗ[ℂ] LinearMap.ker R :=
    LinearEquiv.ofFinrankEq (E → ℂ) (LinearMap.ker R) (by rw [Module.finrank_pi];omega)
  let d := (LinearMap.id : (P → ℂ) →ₗ[ℂ] P → ℂ)-r.comp R
  have hd' (v) : d v∈LinearMap.ker R := by
    change R (v-r (R v))=0
    rw [map_sub,hr,sub_self]
  let a := (LinearMap.ker R).subtype.comp e.toLinearMap
  let b := e.symm.toLinearMap.comp (d.codRestrict _ hd')
  have a₀ (x) : R (a x)=0 := (e x).2
  have b₀ (z) : b (r z)=0 := by
    apply e.injective
    rw [map_zero]
    change e (e.symm ⟨d (r z),hd' _⟩)=0
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change r z-r (R (r z))=0
    rw [hr,sub_self]
  have ba (x) : b (a x)=x := by
    apply e.injective
    change e (e.symm ⟨d (a x),hd' _⟩)=e x
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change a x-r (R (a x))=a x
    rw [a₀,map_zero,sub_zero]
  have ab (w) : a (b w) + r (R w)=w := by
    change (e (e.symm ⟨d w,hd' _⟩)).val + r (R w)=w
    rw [LinearEquiv.apply_symm_apply]
    exact sub_add_cancel _ _
  exact ⟨⟨r,a,b,hr,a₀,b₀,ba,ab⟩,rfl⟩

namespace Chart
variable {R : (P → ℂ) →ₗ[ℂ] S → ℂ} (C : Chart R E)

def change : (P → ℂ) →ₗ[ℂ] E ⊕ S → ℂ where
  toFun v := Sum.elim (C.out v) (R v)
  map_add' := by intro x y;funext i;cases i <;> simp
  map_smul' := by intro x y;funext i;cases i <;> simp

omit [Fintype P] [Fintype S] [Fintype E] in
theorem onto : Function.Surjective C.change := by
  intro w
  refine ⟨C.ins (w ∘ Sum.inl) + C.pin (w ∘ Sum.inr),?_⟩
  funext i
  cases i <;> simp [change,C.eval_pin,C.eval_ins,C.clear_pin,C.clear_ins]

omit [Fintype P] [Fintype S] [Fintype E] in
theorem total (y : I → P → ℂ) (hy : Submodule.span ℂ (Set.range y)=⊤) :
    Total (fun i => C.change (y i)) := by
  intro L hL
  have h₀ : Submodule.span ℂ (Set.range y) ≤ LinearMap.ker (L.comp C.change) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hL i
  rw [hy] at h₀
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := C.onto w
  exact h₀ (show v∈(⊤ : Submodule ℂ (P → ℂ)) from Submodule.mem_top)

variable {Γ : (Fin k → ℂ) →ₗ[ℂ] S → ℂ} (A : Chart Γ (Fin p))

def represent (U : (P → ℂ) →ₗ[ℂ] Fin k → ℂ) (j : Fin p) (i : E) :=
  A.out (U (C.ins (axis i))) j

omit [Fintype P] [Fintype S] in
theorem represent_read (U : (P → ℂ) →ₗ[ℂ] Fin k → ℂ)
    (hg : ∀ s,A.out (U (C.pin s))=0) (v : P → ℂ) :
    (fun j => Bins.Shape.read (C.change v ∘ Sum.inl) (represent C A U j)) =
      A.out (U v) := by
  funext j
  let f := (LinearMap.proj j).comp (A.out.comp (U.comp C.ins))
  change Bins.Shape.read (C.out v) (fun i => f (axis i))=_
  rw [evaluate]
  change A.out (U (C.ins (C.out v))) j=A.out (U v) j
  have h := congrArg (fun x => A.out (U x)) (C.split v)
  simp only [map_add,hg,add_zero] at h
  exact congrFun h j

def line (x : Cell p l → ℂ) (h : S → Fin l → ℂ) (j : Fin l) :
    (Fin k → ℂ) →ₗ[ℂ] ℂ where
  toFun v := (∑ i,A.out v i * x (i,j)) + ∑ s,Γ v s * h s j
  map_add' := by intro u v;simp [add_mul,Finset.sum_add_distrib];ring
  map_smul' := by intro u v;simp [mul_add,Finset.mul_sum,mul_assoc]

def back (x : Cell p l → ℂ) (h : S → Fin l → ℂ) (y : Cell k l) :=
  A.line x h y.2 (axis y.1)

theorem scan (z : Fin l → ℂ) (v : Fin k → ℂ) (x : Cell k l → ℂ) :
    test z v x = ∑ j,z j * Bins.Shape.read v (fun i => x (i,j)) := by
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    Bins.Shape.read,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem back_test (x : Cell p l → ℂ) (h : S → Fin l → ℂ) (v : Fin k → ℂ) (z : Fin l → ℂ) :
    test z v (A.back x h) = test z (A.out v) x +
      ∑ s, Γ v s * ∑ j,z j*h s j := by
  rw [scan,scan]
  have hv (j : Fin l) : Bins.Shape.read v (fun i => A.back x h (i,j))=A.line x h j v :=
    evaluate (A.line x h j) v
  simp only [hv]
  simp only [line,LinearMap.coe_mk,AddHom.coe_mk,mul_add,
    Finset.sum_add_distrib,Bins.Shape.read]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem back_zero (x : Cell p l → ℂ) (h : S → Fin l → ℂ) (hz : A.back x h=0) :
    x=0 ∧ h=0 := by
  have zero (v : Fin k → ℂ) (j : Fin l) : A.line x h j v=0 := by
    rw [←evaluate]
    change Bins.Shape.read v (fun i => A.back x h (i,j))=0
    simp [hz,Bins.Shape.read]
  constructor
  · funext ⟨i,j⟩
    simpa [line,A.eval_ins,A.clear_ins,axis] using zero (A.ins (axis i)) j
  · funext s j
    simpa [line,A.eval_pin,A.clear_pin,axis] using zero (A.pin (axis s)) j

#print axioms onto
#print axioms total
#print axioms represent_read
#print axioms back_test
#print axioms back_zero
end Chart
#print axioms chart
end
end RectangularH3.Four.Jet.Block


/-! Extra columns and the splitting axes. All of the augmented columns are
supported on actual label rows. The annihilating directions are chosen
independent simultaneously with independence in the ordinary cokernel. -/
namespace RectangularH3.Four.Jet.Block
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite
open scoped Classical BigOperators
variable {P I : Type*} [Fintype P] [Fintype I] {k l m J δ : ℕ}

def locate (B : Fin m → (I → ℂ) →ₗ[ℂ] (I → ℂ)) (j : Fin m) :
    (I → ℂ) →ₗ[ℂ] Output m I where
  toFun x := (0,Pi.single j (B j x))
  map_add' := by
    intro u v
    apply Prod.ext
    · exact (add_zero 0).symm
    · change (Pi.single j (B j (u+v)) : Fin m → I → ℂ)=(Pi.single j (B j u) : Fin m → I → ℂ)+(Pi.single j (B j v) : Fin m → I → ℂ)
      rw [map_add,Pi.single_add]
  map_smul' := by
    intro u v
    apply Prod.ext
    · exact (smul_zero _).symm
    · change (Pi.single j (B j (u • v)) : Fin m → I → ℂ)=u • (Pi.single j (B j v) : Fin m → I → ℂ)
      rw [map_smul,Pi.single_smul]

omit [Fintype I] in
theorem locate_spans (B : Fin m → (I → ℂ) →ₗ[ℂ] (I → ℂ))
    (hs : ∀ i,Function.Surjective (B i))
    (w : Output m I) (hw : w.1=0) :
    ∃ x : Fin m → I → ℂ, (∑ i,locate B i (x i))=w := by
  choose x hx using fun i => hs i (w.2 i)
  refine ⟨x,Prod.ext ?_ ?_⟩
  · rw [Prod.fst_sum]
    simp [locate,hw]
  · funext i
    rw [Prod.snd_sum]
    simp [locate,Pi.single_apply,hx]

def select (e : I → Fin k) (a : Fin δ → I → ℂ) :
    (Fin k → ℂ) →ₗ[ℂ] Fin δ → ℂ where
  toFun v s := ∑ j,a s j * v (e j)
  map_add' := by intro v w;ext;simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro t v
    funext s
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

def lift (U : Fin k → P → ℂ) : (P → ℂ) →ₗ[ℂ] Fin k → ℂ :=
  LinearMap.pi fun j => dot (U j)

theorem lift_at (U : Fin k → P → ℂ) (y : P → ℂ) (j : Fin k) :
    lift U y j=Bins.Shape.read y (U j) := rfl

theorem fill_axes (e : I → Fin k) (d : I → P) (U V : Fin k → P → ℂ)
    (ha : ∀ p i,Bins.Shape.read (axis (d i)) (U p)=0)
    (hs : Function.Surjective (probe e (fun i => axis (d i)) V))
    (a : Fin δ → I → ℂ) (hi : LinearIndependent ℂ a) :
    ∃ R : (Fin δ → ℂ) →ₗ[ℂ] (P → ℂ),
      (∀ x,lift U (R x)=0) ∧ (∀ x,select e a (lift V (R x))=x) := by
  let A : (I → ℂ) →ₗ[ℂ] (P → ℂ) := LinearMap.pi fun p => dot (fun j => axis (d j) p)
  have hA (i : I) : A (axis i)=axis (d i) := by
    funext p
    change (∑ j,axis i j * axis (d j) p)=_
    exact eval_axis i (fun j => axis (d j) p)
  have h₀ (x) : lift U (A x)=0 := by
    rw [←write_axis x,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,map_smul,hA,show lift U (axis (d i))=0 from funext (fun j => ha j i),
      smul_zero]
  let M := (select e a).comp ((lift V).comp A)
  have inj := LinearMap.injective_iff_surjective.mpr hs
  have onto : Function.Surjective M := by
    apply LinearMap.dualMap_injective_iff.mp
    intro X Y h
    let c : Fin δ → ℂ := fun s => (X-Y) (axis s)
    have hq : (∑ s,c s • a s)=0 := by
      apply inj
      rw [map_zero]
      funext i
      have hz : (X-Y) (M (axis i))=0 :=
        sub_eq_zero.mpr (DFunLike.congr_fun h (axis i))
      rw [←evaluate] at hz
      change Bins.Shape.read (select e a (lift V (A (axis i)))) c=0 at hz
      rw [hA] at hz
      simp only [probe_eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Bins.Shape.read,select,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul] at hz
      refine Eq.trans (Finset.sum_congr rfl ?_) hz
      intro s _
      refine Finset.sum_congr rfl ?_
      intro j _
      change c s * a s j * lift V (axis (d i)) (e j)=a s j * lift V (axis (d i)) (e j)*c s
      ring
    have hc := Fintype.linearIndependent_iff.mp hi c hq
    apply sub_eq_zero.mp
    apply LinearMap.ext
    intro v
    rw [←evaluate]
    change Bins.Shape.read v c=0
    simp [Bins.Shape.read,hc]
  obtain ⟨R,hR⟩ := M.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  exact ⟨A.comp R,fun x => h₀ _,fun x => DFunLike.congr_fun hR x⟩

namespace Layout
variable (F : Layout P k l m J)

def bus := mixRows F.t F.y F.w F.r
def app (i : Fin m) := probe F.e (F.bus i) F.V

def clear (a : Fin δ → Option (Fin J) → ℂ) (u : Fin m → Fin δ → ℂ) : Prop :=
  ∀ (x : Cell k l → ℂ) (β : Fin δ → ℂ),
    (∀ i,test (F.z i) (lift F.U (F.y i)) x=0) →
    (∀ i j,test (F.z i) (lift F.V (F.bus i j)) x+
      ∑ s,u i s * (select F.e a (lift F.V (F.bus i j)) s * β s)=0) →
    x=0 ∧ β=0

theorem augment (hd : δ≤J+1) (hc : k*l+δ≤(J+2)*m) :
    ∃ (a : Fin δ → Option (Fin J) → ℂ) (u : Fin m → Fin δ → ℂ),
      LinearIndependent ℂ a ∧ F.clear a u := by
  let M := standard F.z F.y F.bus F.U F.V
  let C := LinearMap.fst ℂ (Fin m → ℂ) (Fin m → Option (Fin J) → ℂ)
  have hr : δ ≤ Module.finrank ℂ (Output m (Option (Fin J)) ⧸ LinearMap.range M) := by
    have he := Submodule.finrank_quotient_add_finrank (LinearMap.range M)
    have hu : Function.Injective M := F.ordinary
    rw [LinearMap.finrank_range_of_inj hu] at he
    have h₀ : Module.finrank ℂ (Cell k l → ℂ)=k*l := by simp [Cell]
    have h₁ : Module.finrank ℂ (Output m (Option (Fin J)))=(J+2)*m := by
      change Module.finrank ℂ ((Fin m → ℂ) × (Fin m → Option (Fin J) → ℂ))=_
      rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype]
      simp
      ring
    rw [h₀,h₁] at he
    omega
  obtain ⟨j,a,hi,h⟩ := Paired.extend M (locate F.app) C F.ordinary F.onto
    (locate_spans F.app F.localRows) δ (by simpa using hd) hr
  let u := fun i s => if j s=i then (1:ℂ) else 0
  refine ⟨a,u,hi,?_⟩
  intro x β h₀ h₁
  apply h x β
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst]
    change primary F.z F.y F.U x + ∑ s,β s • (0 : Fin m → ℂ)=0
    simpa using (show primary F.z F.y F.U x=0 from funext h₀)
  · funext i r
    simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,Pi.add_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    refine Eq.trans (congrArg (_+·) (Finset.sum_congr rfl ?_)) (h₁ i r)
    intro s _
    change β s * ((Pi.single (j s) (F.app (j s) (a s)) : Fin m → Option (Fin J) → ℂ) i r) =
      u i s * (select F.e a (lift F.V (F.bus i r)) s * β s)
    by_cases hs : j s=i
    · rw [hs,Pi.single_eq_same,app,probe_eq,show u i s=1 from if_pos hs,one_mul]
      exact mul_comm _ _
    · rw [Pi.single_eq_of_ne (Ne.symm hs),Pi.zero_apply,mul_zero,show u i s=0 from if_neg hs,zero_mul]

#print axioms augment
end Layout
#print axioms fill_axes
end
end RectangularH3.Four.Jet.Block
