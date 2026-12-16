import PairRoom33
import PairFlat33
import PairSlopes33
import OddFrame29

/-! Atomic G-column realization at the collapsed radial witness.
The only surviving coefficient at a twin belongs to its partner axis. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins.Shape.Opposite
open scoped Classical BigOperators
variable {J S E C : Type*} [AddCommGroup C] [Module ℂ C]

def actualY (y : J → E → ℂ) : J ⊕ S → (E ⊕ S) → ℂ :=
  Sum.elim (fun j => baseIn (y j)) (fun s => axis (.inr s))

theorem actual_plane (y : J → E → ℂ) : OnPlane plane Sum.inl (actualY (S:=S) y) :=
  fun _ => rfl

variable [Fintype S]
theorem split_middle (w : (E ⊕ S) → ℂ) :
    w=baseIn (w ∘ Sum.inl) + ∑ s,w (.inr s) • axis (.inr s) := by
  classical
  funext i
  cases i <;> simp [axis,baseIn]

variable (τ : S → J) (t : J → ℂ) (y : J → E → ℂ)
    (U V : Sheet (E ⊕ S) C) (Z : J ⊕ S → C)

def amps (s : S) := V (axis (.inr s)) (Z (.inl (τ s)))

omit [Fintype S] in
theorem vanish_reg (hY : Total y)
    (hs : Shadow τ t U V (actualY (S:=S) y) Z)
    (i : J ⊕ S) (w : E → ℂ) :
    U (baseIn w) (Z i)=0 ∧ V (baseIn w) (Z i)=0 := by
  exact ⟨DFunLike.congr_fun (hY ((U.flip (Z i)).comp baseIn) (fun j => (hs.regular i j).1)) w,
    DFunLike.congr_fun (hY ((V.flip (Z i)).comp baseIn) (fun j => (hs.regular i j).2)) w⟩

theorem vanish_at (ht : ∀ s,t (τ s)=0) (hY : Total y)
    (hs : Shadow τ t U V (actualY (S:=S) y) Z)
    (i : J ⊕ S) (w : (E ⊕ S) → ℂ) : U w (Z i)=0 := by
  have h (s) : U (axis (.inr s)) (Z i)=0 := by
    by_cases hi : i=.inl (τ s)
    · subst i
      have he := hs.line s
      rw [ht,zero_mul,add_zero] at he
      exact he
    · exact (hs.other i s hi).1
  have h₀ := (vanish_reg τ t y U V Z hY hs i (w ∘ Sum.inl)).1
  rw [split_middle w,map_add,map_sum,LinearMap.add_apply,LinearMap.sum_apply,h₀,zero_add]
  exact Finset.sum_eq_zero (fun s _ => by rw [map_smul,LinearMap.smul_apply,h,smul_zero])

theorem right_at (hY : Total y) (hs : Shadow τ t U V (actualY (S:=S) y) Z)
    (i : J ⊕ S) (w : (E ⊕ S) → ℂ) :
    V w (Z i)=∑ s,w (.inr s) * V (axis (.inr s)) (Z i) := by
  have h₀ := (vanish_reg τ t y U V Z hY hs i (w ∘ Sum.inl)).2
  have h := congrArg (V.flip (Z i)) (split_middle w)
  simp only [map_add,map_sum,map_smul,LinearMap.flip_apply,smul_eq_mul,h₀,zero_add] at h
  exact h

theorem on_twin (hi : Function.Injective τ) (hY : Total y)
    (hs : Shadow τ t U V (actualY (S:=S) y) Z)
    (s : S) (w : (E ⊕ S) → ℂ) :
    V w (Z (.inl (τ s)))=w (.inr s)*amps τ V Z s := by
  rw [right_at τ t y U V Z hY hs]
  exact Finset.sum_eq_single_of_mem s (Finset.mem_univ _)
    (fun j _ hj => mul_eq_zero_of_right _ (hs.other _ j (fun he => hj (hi (Sum.inl.inj he).symm))).2)

theorem zero_amps (hY : Total y) (hs : Shadow τ t U V (actualY (S:=S) y) Z)
    (ha : amps τ V Z=0) (i : J ⊕ S) (w : (E ⊕ S) → ℂ) : V w (Z i)=0 := by
  rw [right_at τ t y U V Z hY hs]
  refine Finset.sum_eq_zero (fun j _ => mul_eq_zero_of_right _ ?_)
  by_cases hi : i=.inl (τ j)
  · subst i
    exact congrFun ha j
  · exact (hs.other i j hi).2

def attachTwin (z : C) (u : S → ℂ) := z + ∑ s,u s • Z (.inl (τ s))

theorem twin_eval (hi : Function.Injective τ) (ht : ∀ s,t (τ s)=0)
    (hY : Total y) (hs : Shadow τ t U V (actualY (S:=S) y) Z)
    (w : (E ⊕ S) → ℂ) (z : C) (u : S → ℂ) :
    U w (attachTwin τ Z z u)=U w z ∧
    V w (attachTwin τ Z z u)=V w z+∑ s,u s*(w (.inr s)*amps τ V Z s) := by
  simp only [attachTwin,map_add,map_sum,map_smul,smul_eq_mul,
    vanish_at τ t y U V Z ht hY hs,on_twin τ t y U V Z hi hY hs,mul_zero,Finset.sum_const_zero,
    add_zero,and_self]

#print axioms actual_plane
#print axioms vanish_reg
#print axioms vanish_at
#print axioms on_twin
#print axioms zero_amps
#print axioms twin_eval
end
end RectangularH3.Four.Jet

/-! Realization of a free complementary-cell G test, including the
δ additional scalar amplitudes from the prescribed twins. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite Bins.Shape.Opposite.Asym
open scoped Classical BigOperators

variable {E S K : Type*} [Fintype E] [Fintype S] {p l n c m : ℕ}
variable (Q : Projection E p) (x : Cell p l → ℂ)
    (h : S → Fin l → ℂ) (α : S → ℂ)

def freeA (w : E ⊕ S → ℂ) (z : Fin l → ℂ) :=
  (pairSheet Q x).1 (w ∘ Sum.inl) z

def freeB (w : E ⊕ S → ℂ) (z : Fin l → ℂ) (u : S → ℂ) :=
  (pairSheet Q x).2 (w ∘ Sum.inl) z +
    (∑ s,w (.inr s) * ∑ i,z i * h s i) +
    ∑ s,u s * (w (.inr s) * α s)

def RoomG (T : K → ℂ) (W : K → E ⊕ S → ℂ) (z : K → Fin l → ℂ) (u : K → S → ℂ)
    (r : ℕ) : Prop :=
  ∀ (x : Cell p l → ℂ) (h : S → Fin l → ℂ) (α : S → ℂ),
    (∀ i, freeA Q x (W i) (z i)=0) →
    (∀ i, freeB Q x h α (W i) (z i) (u i)=0) →
    (∃ L : K → Trial (E ⊕ S), ∀ i j, diff r (T j) (T i) *
      freeB Q x h α (W j) (z i) (u i)=L i (W j)) → x=0 ∧ h=0 ∧ α=0

variable (d : (Fin m ⊕ Fin l) ≃ Fin c)
    (U V : Sheet (E ⊕ S) (Fin c → ℂ))

/-! In the G direction the number of regular radial labels n is
not the number m of basis slots. The complementary subspace of size l
is still free; existing equal-size projection lemmas do not state this. -/
theorem project_regular {P : Type*} [Fintype P] {k : ℕ} (d : (Fin m ⊕ Fin l) ≃ Fin c) (T : Fin n → ℂ) (W : Fin n → P → ℂ)
    (Q : Projection P k) (hp : Presents T Q W)
    (U V : Sheet P (Fin c → ℂ)) (hn : Rad T W U V) :
    ∃ x : Cell k l → ℂ, ∀ y z, U y (push d z)=(pairSheet Q x).1 y z ∧
      V y (push d z)=(pairSheet Q x).2 y z := by
  let F (r : Fin l) j := U (axis j) (axis (d (.inr r)))
  let G (r : Fin l) j := V (axis j) (axis (d (.inr r)))
  have h (r i) : Bins.Shape.read (W i) (F r)+T i*Bins.Shape.read (W i) (G r)=0 := by
    rw [show Bins.Shape.read (W i) (F r)=U (W i) (axis (d (.inr r))) from evaluate (U.flip _) _,
      show Bins.Shape.read (W i) (G r)=V (W i) (axis (d (.inr r))) from evaluate (V.flip _) _]
    exact hn i _
  choose v h₀ h₁ using fun r => (hp (F r) (G r)).mp (h r)
  let x : Cell k l → ℂ := fun a => v a.2 a.1
  refine ⟨x,fun y z => ?_⟩
  constructor
  · rw [←on_complement d U y z]
    change sample z y F=_
    rw [funext h₀]
    exact sample_combine z y (Q 0) x
  · rw [←on_complement d V y z]
    change sample z y G=_
    rw [funext h₁]
    exact sample_combine z y (Q 1) x

theorem finish_all {P : Type*} (B : Sheet P (Fin c → ℂ))
    (h₀ : ∀ i w, B w (axis (d (.inl i)))=0)
    (h₁ : ∀ w z,B w (push d z)=0) : B=0 := by
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro z
  have ha (i : Fin c) : B y (axis i)=0 := by
    obtain ⟨j|j,rfl⟩ := d.surjective i
    · exact h₀ j y
    · have he : push d (axis j)=axis (d (.inr j)) := by
        funext i
        obtain ⟨a|a,rfl⟩ := d.surjective i <;> simp [push,axis]
      rw [←he]
      exact h₁ _ _
  change B y z=0
  rw [←write_axis z,map_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [map_smul,ha,smul_zero])

theorem split_g (y : E ⊕ S → ℂ) (z : Fin l → ℂ) :
    U y (push d z)=U (baseIn (y ∘ Sum.inl)) (push d z) +
      ∑ s,y (.inr s) * ∑ i,z i * U (axis (.inr s)) (axis (d (.inr i))) := by
  have he (s : S) : U (axis (.inr s)) (push d z) =
      ∑ i,z i * U (axis (.inr s)) (axis (d (.inr i))) := by
    simpa only [sample,eval_axis] using (on_complement d U (axis (.inr s)) z).symm
  conv_lhs => rw [split_middle y]
  simp only [map_add,map_sum,map_smul,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,he]

variable (τ : S → Fin n) (t : Fin n → ℂ) (y : Fin n → E → ℂ) (Z : Fin n ⊕ S → Fin c → ℂ)

theorem compressed_g (hT : ∀ s,t (τ s)=0) (hp : Presents t Q y)
    (hr : Rad (t ∘ index τ) (actualY y) U V) :
    ∃ (x : Cell p l → ℂ) (h : S → Fin l → ℂ), ∀ w z,
      U w (push d z)=freeA Q x w z ∧
      V w (push d z)=(pairSheet Q x).2 (w ∘ Sum.inl) z +
         ∑ s,w (.inr s) * ∑ i,z i * h s i := by
  have h₀ (s : S) (v) : U (axis (.inr s)) v=0 := by
    have hw := hr (.inr s) v
    change U (axis (.inr s)) v+t (τ s)*V (axis (.inr s)) v=0 at hw
    simpa only [hT,zero_mul,add_zero] using hw
  have h₁ : Rad t y (U.comp baseIn) (V.comp baseIn) := fun i => hr (.inl i)
  obtain ⟨a,ha⟩ := project_regular d t y Q hp _ _ h₁
  refine ⟨a,fun s i => V (axis (.inr s)) (axis (d (.inr i))),fun w z => ?_⟩
  constructor
  · rw [split_g]
    simp only [h₀,mul_zero,Finset.sum_const_zero,add_zero]
    exact (ha _ _).1
  · rw [split_g]
    exact congrArg (·+_) (ha (w ∘ Sum.inl) z).2

theorem honestG (e : (Fin n ⊕ S) ≃ Fin m) (T : K → ℂ) (W : K → E ⊕ S → ℂ)
    (z : K → Fin l → ℂ) (u : K → S → ℂ) (r : ℕ)
    (hτ : Function.Injective τ) (ht : ∀ s,t (τ s)=0) (hi : Function.Injective T)
    (hp : Presents t Q y) (hy : Total y) (hg : RoomG Q T W z u r) :
    let Z := fun i => axis (d (.inl (e i)))
    DetectG τ t T (actualY y) Z W (fun i => attachTwin τ Z (push d (z i)) (u i)) r := by
  intro Z U V hr he hs hm
  obtain ⟨x,h,hx⟩ := compressed_g Q d U V τ t y ht hp hr
  let α := amps τ V Z
  let R := fun i => attachTwin τ Z (push d (z i)) (u i)
  have ha (i : K) w : U w (R i)=freeA Q x w (z i) ∧
      V w (R i)=freeB Q x h α w (z i) (u i) := by
    have hf := twin_eval τ t y U V Z hτ ht hy hs w (push d (z i)) (u i)
    exact ⟨hf.1.trans (hx w (z i)).1,hf.2.trans (congrArg (·+_) (hx w (z i)).2)⟩
  have h₁ (i) := (ha i (W i)).1.symm.trans (he i).1
  have h₂ (i) := (ha i (W i)).2.symm.trans (he i).2
  obtain ⟨L,hL⟩ := hm
  have h₃ (i j) : diff r (T j) (T i) * freeB Q x h α (W j) (z i) (u i)=L i (W j) := by
    rw [←(ha i (W j)).2]
    have hh := hL i j ((ne_or_eq j i).imp hi.ne id)
    simpa only [id_eq,LinearMap.zero_apply,mul_zero,add_zero] using hh
  obtain ⟨h₀,h',hα⟩ := hg x h α h₁ h₂ ⟨L,h₃⟩
  rw [h₀,h'] at hx
  constructor
  · apply finish_all d U
    · intro i j
      obtain ⟨a,rfl⟩ := e.surjective i
      exact vanish_at τ t y U V Z ht hy hs a _
    · intro w l'
      simpa [freeA] using (hx w l').1
  · apply finish_all d V
    · intro i j
      obtain ⟨a,rfl⟩ := e.surjective i
      exact zero_amps τ t y U V Z hy hs hα a _
    · intro w l'
      simpa using (hx w l').2

#print axioms project_regular
#print axioms finish_all
#print axioms split_g
#print axioms compressed_g
#print axioms honestG
end
end RectangularH3.Four.Jet

namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite Bins.Shape.Opposite.Asym
open scoped Classical
variable {k l m D δ : ℕ} (H : PairData k l m D δ) (τ : Fin δ → Fin (m-δ))

def suppliesG (Q : Projection H.Seat (k+1-δ)) : Prop :=
  ∃ (T : Fin (m+1) → ℂ) (W : Fin (m+1) → Room H → ℂ)
    (z : Fin (m+1) → Fin (l+1) → ℂ) (u : Fin (m+1) → Fin δ → ℂ) (r : ℕ),
    Function.Injective T ∧ Total W ∧ RoomG Q T W z u r

theorem gateG (hτ : Function.Injective τ)
    (hg : Contact.Generic (fun q : Vars H.Seat (k+1-δ) → ℂ => suppliesG H (project q))) :
    GoalG H τ (m+1+l) := by
  obtain ⟨t,Q,y,ht,⟨T,W,z,u,r,hi,hw,hg⟩,hp,π,hπ⟩ :=
    PairedChart.radial_regular H τ hτ (suppliesG H) hg
  have hm := H.hm
  have hd := H.hd'
  let e : (Fin (m-δ) ⊕ Fin δ) ≃ Fin m := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  let d : (Fin m ⊕ Fin (l+1)) ≃ Fin (m+1+l) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  have hh := honestG Q d τ t y e T W z u r hτ ht hi hp (total_locked _ _ _ hπ) hg
  exact ⟨t,T,r,actualY y,_,W,_,actual_plane y,hw,hh⟩

#print axioms gateG
end
end RectangularH3.Four.Jet
