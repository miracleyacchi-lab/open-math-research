import PairBinRow36
import PairGOpen36
import FlexLock29
import PairCoker36

/-! The extra scalar directions can be made independent at every label.
The local test is square; its witness uses the same middle list and slopes
as the global test. -/
namespace RectangularH3.Four.Jet.Block
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite
open scoped BigOperators Classical
variable {P I : Type*} [Fintype P] [Fintype I] {k m J : ℕ}

def mixRows (t : Fin m → ℂ) (y : Fin m → P → ℂ) (w : Fin J → Fin m → ℂ) (r : ℕ)
    (i : Fin m) : Option (Fin J) → P → ℂ
  | none => y i
  | some j => ∑ h, (w j h * diff r (t h) (t i)) • y h

theorem sum_read (a : Fin m → ℂ) (y : Fin m → P → ℂ) (u : P → ℂ) :
    Bins.Shape.read (∑ h,a h • y h) u=∑ h,a h * Bins.Shape.read (y h) u := by
  simp only [Bins.Shape.read,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def dot (v : I → ℂ) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ j,x j * v j
  map_add' := by intro a b;simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intro a b;simp [mul_assoc,Finset.mul_sum]

def probe (e : I → Fin k) (a : I → P → ℂ) (R : Fin k → P → ℂ) :
    (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi fun i => dot fun j => Bins.Shape.read (a i) (R (e j))

theorem probe_eq (e : I → Fin k) (a : I → P → ℂ) (R : Fin k → P → ℂ) (x : I → ℂ) (i : I) :
    probe e a R x i=∑ j,x j*Bins.Shape.read (a i) (R (e j)) := rfl

def unroll (q : Fin k × P → ℂ) (p : Fin k) (s : P) := q (p,s)

open MvPolynomial in
theorem probe_generic (e : I → Fin k) (a : I → P → ℂ)
    (R : Fin k → P → ℂ) (h : ∀ x,probe e a R x=0 → x=0) :
    Contact.Generic (fun q => Function.Surjective (probe e a (unroll q))) := by
  have hp (x : I → ℂ) : Vary (fun q : Fin k × P → ℂ => probe e a (unroll q) x) := by
    apply Vary.assemble
    intro i
    refine Vary.scalar _ (∑ j, C (x j) * ∑ s,C (a i s) * X (e j,s)) ?_
    intro q
    simp [probe_eq,Bins.Shape.read,unroll]
  refine (Vary.universal (fun q => probe e a (unroll q)) hp
    (fun i => R i.1 i.2) h).mono ?_
  intro q hq
  apply LinearMap.injective_iff_surjective.mp
  intro x y he
  exact sub_eq_zero.mp (hq _ (by rw [map_sub,he,sub_self]))

theorem axis_generic (e : I → Fin k) (he : Function.Injective e) (d : I → P)
    (hd : Function.Injective d) :
    Contact.Generic (fun q => Function.Surjective (probe e (fun i => axis (d i)) (unroll q))) := by
  let R : Fin k → P → ℂ := Function.extend e (fun i => axis (d i)) 0
  have hR (i) : R (e i)=axis (d i) := he.extend_apply _ _ i
  apply probe_generic e _ R
  intro x hx
  funext i
  have h := congrFun hx i
  simp only [probe_eq,hR,eval_axis,axis,hd.eq_iff] at h
  simpa using h

end
end RectangularH3.Four.Jet.Block

namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open Shape (initial)
open Shape.Opposite (axis axis_eval)
open Jet.Block
open scoped BigOperators Classical
variable {b k l m D J : ℕ} [NeZero m] (S : Order k l m J) (H : Flex b k l m D J)
  (t : Fin m → ℂ) (hi : Function.Injective t) (ht : ∀ i,t i≠0)

def bus (i : Fin m) := mixRows t (S.middle H t) (fun j => row t (S.marker H j)) (S.size+1) i

def firstSeat : Option (Fin J) → S.Seat b
  | none => .inl ⟨0,H.initial_room.2.2⟩
  | some j => .inr ⟨j,⟨0,(Nat.succ_pos _).trans_le (H.stride _ (S.σ j).isLt.le).1⟩⟩

include hi in
omit [NeZero m] in
theorem bus_eval (i : Fin m) (j : Fin J) (p : S.Seat b) :
    S.bus H t i (some j) p =
    pulse (S.size+1) (S.marker H j) (S.index H p) (t i) := by
  rw [←axis_eval p (S.bus H t i (some j)), bus,mixRows,sum_read]
  change S.extract H t j (t i) (axis p)=_
  rw [S.pulse_eval H t hi]
  simp [axis]

include hi ht in
theorem all_buses (e : Option (Fin J) → Fin k) (he : Function.Injective e) :
    Contact.Generic (fun q => ∀ i,Function.Surjective (probe e (S.bus H t i) (unroll q))) := by
  let R : Fin k → S.Seat b → ℂ := Function.extend e (fun j => axis (S.firstSeat H j)) 0
  have hR (j) : R (e j)=axis (S.firstSeat H j) := he.extend_apply _ _ j
  apply Contact.generic_forall
  intro i
  apply probe_generic e _ R
  intro x hx
  have h (j) : (∑ s, x s * S.bus H t i j (S.firstSeat H s))=0 := by
    simpa only [probe_eq,hR,axis_eval,Pi.zero_apply] using congrFun hx j
  have h₁ (j : Fin J) : x (some j)=0 := by
    have hv := h (some j)
    rw [Finset.sum_eq_single_of_mem (some j) (Finset.mem_univ _)] at hv
    · rw [S.bus_eval H t hi,firstSeat,S.signal] at hv
      exact (mul_eq_zero.mp hv).resolve_right (mul_ne_zero (pow_ne_zero _ (ht i)) (pow_ne_zero _ (ht i)))
    · rintro (_|r) _ hr
      · rw [S.bus_eval H t hi,firstSeat,S.guard,mul_zero]
      · rw [S.bus_eval H t hi,firstSeat,S.isolate H j r (by simpa using hr),mul_zero]
  have h₀ : x none=0 := by
    have hv := h none
    rw [Finset.sum_eq_single_of_mem none (Finset.mem_univ _)] at hv
    · exact (mul_eq_zero.mp hv).resolve_right (origin_ne t hi i)
    · rintro (_|r) _ hr
      · exact (hr rfl).elim
      · rw [h₁,zero_mul]
  funext s
  cases s with
  | none => exact h₀
  | some j => exact h₁ j

#print axioms all_buses
end
end RectangularH3.Four.Bins.Flex.Order

namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open Shape.Opposite (axis)
open scoped Classical
variable {b k l m D J : ℕ} (S : Order k l m J) (H : Flex b k l m D J)
  (t : Fin m → ℂ) (hi : Function.Injective t)

include H in
theorem large_seats (hb : J+1+width k l m J≤b) :
    ∃ d : Option (Fin J) → S.Seat b,Function.Injective d ∧
      ∀ i,width k l m J ≤ (S.index H (d i)).val := by
  let F (s : S.Seat b) := (S.index H s).val<width k l m J
  let v : {s // F s} → Fin (width k l m J) := fun s => ⟨(S.index H s.1).val,s.2⟩
  have hv : Function.Injective v := by
    intro x y h
    exact Subtype.ext (S.index_inj H (Fin.ext (congrArg (fun i : Fin (width k l m J) => i.val) h)))
  have hf := Fintype.card_le_of_injective _ hv
  rw [Fintype.card_fin] at hf
  have hc : Fintype.card (Option (Fin J)) ≤ Fintype.card {s // ¬F s} := by
    rw [Fintype.card_subtype_compl F,S.seat_card H,Fintype.card_option,Fintype.card_fin]
    omega
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨fun i => (d i).1,fun _ _ h => d.injective (Subtype.ext h),fun i => le_of_not_gt (d i).2⟩

include H in
theorem left_slots (hf : J+1 ≤ start m l J) :
    ∃ e : Option (Fin J) → Fin k,Function.Injective e ∧ ∀ i,¬Touch m l J (e i) := by
  have hc : Fintype.card (Option (Fin J))≤Fintype.card (Fin (start m l J)) := by
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
    exact hf
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le hc
  have hx := H.floor_lt (show J≤J+1 by omega)
  let e : Option (Fin J) → Fin k := fun i => ⟨(d i).val,(d i).isLt.trans hx⟩
  refine ⟨e,fun _ _ h => d.injective (Fin.ext (congrArg (fun i : Fin k => i.val) h)),fun i hi => ?_⟩
  exact (not_le.mpr (d i).isLt) (starts_before _ _ hi)

variable [NeZero m]

theorem weak_zero (p : Fin k) (hp : ¬Touch m l J p) :
    S.arm H t J p = 0 := by
  funext q
  simp [arm,seed,coeff,hit,hp]

include hi in
theorem weak_ann (p : Fin k) (s : S.Seat b) (hs : width k l m J ≤ (S.index H s).val) :
    Bins.Shape.read (axis s) (S.arm H t J p)=0 := by
  rw [Shape.Opposite.eval_axis]
  exact seed_support t hi _ _ hs

#print axioms large_seats
#print axioms left_slots
#print axioms weak_zero
#print axioms weak_ann
end
end RectangularH3.Four.Bins.Flex.Order

/-! Simultaneous ordinary interpolation, surjectivity of the distinguished
labels, and all complementary local frames, at a single G construction. -/
namespace RectangularH3.Four.Jet.Block
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite
open scoped BigOperators Classical
variable {P I : Type*} [Fintype P] [Fintype I] {k l m J : ℕ}

abbrev Output (m : ℕ) (I : Type*) := (Fin m → ℂ) × (Fin m → I → ℂ)

def primary (z : Fin m → Fin l → ℂ) (y : Fin m → P → ℂ) (U : Fin k → P → ℂ) :
    (Cell k l → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  LinearMap.pi (fun i => test (z i) (fun p => Bins.Shape.read (y i) (U p)))

def standard (z : Fin m → Fin l → ℂ) (y : Fin m → P → ℂ)
    (f : Fin m → I → P → ℂ) (U V : Fin k → P → ℂ) :
    (Cell k l → ℂ) →ₗ[ℂ] Output m I :=
  (primary z y U).prod (LinearMap.pi (fun i =>
    LinearMap.pi fun j => test (z i) (fun p => Bins.Shape.read (f i j) (V p))))

omit [Fintype I] in
theorem standard_iff (z : Fin m → Fin l → ℂ) (y : Fin m → P → ℂ)
    (f : Fin m → I → P → ℂ) (U V : Fin k → P → ℂ) (x : Cell k l → ℂ) :
    standard z y f U V x=0 ↔
      (∀ i,test (z i) (fun p => Bins.Shape.read (y i) (U p)) x=0) ∧
      (∀ i j,test (z i) (fun p => Bins.Shape.read (f i j) (V p)) x=0) := by
  exact ⟨fun h => ⟨fun i => congrFun (congrArg Prod.fst h) i,
    fun i j => congrFun (congrFun (congrArg Prod.snd h) i) j⟩,
    fun h => Prod.ext (funext h.1) (funext (fun i => funext (h.2 i)))⟩

open MvPolynomial in
theorem standard_open (z : Fin m → Fin l → ℂ) (y : Fin m → P → ℂ)
    (f : Fin m → I → P → ℂ) (U V : Fin k → P → ℂ)
    (h : ∀ x,standard z y f U V x=0 → x=0) :
    Contact.Generic (fun q => Function.Injective (standard z y f U (unroll q))) := by
  have hv (x : Cell k l → ℂ) :
      Vary (fun q : Fin k × P → ℂ => standard z y f U (unroll q) x) := by
    let a (q : Fin k × P → ℂ) (i : Fin m) (j : I) :=
      test (z i) (fun p => Bins.Shape.read (f i j) (unroll q p)) x
    have h₀ : Vary a := by
      apply Vary.assemble
      intro i
      apply Vary.assemble
      intro j
      refine Vary.scalar _ (∑ u : Cell k l,(∑ s,C (f i j s) * X (u.1,s)) *
         C (z i u.2) * C (x u)) ?_
      intro q
      simp [a,test,Bins.Shape.read,unroll]
    exact (Vary.fixed (primary z y U x)).prod h₀
  refine (Vary.universal (fun q => standard z y f U (unroll q)) hv
    (fun i => V i.1 i.2) h).mono ?_
  intro q hq x y' he
  exact sub_eq_zero.mp (hq _ (by rw [map_sub,he,sub_self]))

structure Layout (P : Type*) [Fintype P] (k l m J : ℕ) where
  t : Fin m → ℂ
  z : Fin m → Fin l → ℂ
  y : Fin m → P → ℂ
  w : Fin J → Fin m → ℂ
  r : ℕ
  U : Fin k → P → ℂ
  V : Fin k → P → ℂ
  e : Option (Fin J) → Fin k
  d : Option (Fin J) → P
  inj : Function.Injective t
  span : Submodule.span ℂ (Set.range y)=⊤
  cancel : ∀ j,∑ i,w j i • y i=0
  ordinary : Function.Injective (standard z y (mixRows t y w r) U V)
  onto : Function.Surjective (primary z y U)
  front : ∀ i,U (e i)=0
  anchor : ∀ p i,Bins.Shape.read (axis (d i)) (U p)=0
  localRows : ∀ i,Function.Surjective (probe e (mixRows t y w r i) V)
  anchorRows : Function.Surjective (probe e (fun j => axis (d j)) V)

end
end RectangularH3.Four.Jet.Block

namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open scoped BigOperators
open Shape (Separate Projection test value scaled)
variable {b k l m D J : ℕ} [NeZero m] (S : Order k l m J) (H : Flex b k l m D J)
    (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
    (hi : Function.Injective t) (ht : ∀ i, t i≠0)

include hi ht in
theorem fixed_coded (h : Interpolates k (J+2) t z) :
    ∃ Q : Projection (S.Seat b) k,Q 1=S.arm H t J ∧
      Separate t z (S.middle H t) (fun j => row t (S.marker H j)) (S.size+1) Q := by
  obtain ⟨r,hr,kill⟩ := S.perturb H t z h
  refine ⟨S.code H t r,by funext p;rw [code,if_neg (by decide : (1:Fin 2)≠0)],?_⟩
  intro v A R
  apply kill v
  intro j i
  let u := fun p => value m l j.val (t i) p + r * S.leak H t j i p
  have cancel (c : ℂ) (hc : c≠0) (a : Fin k → ℂ) (he : ∀ p, a p=c*u p)
      (ha : test (z i) a v=0) : test (z i) u v=0 := by
    rw [show a=(fun p => c*u p) from funext he,scaled] at ha
    exact (mul_eq_zero.mp ha).resolve_left hc
  by_cases h₁ : j.val=J+1
  · refine cancel _ (origin_ne t hi i) _ ?_ (A 0 i)
    intro p
    rw [S.code_direct H t hi]
    simp only [u,leak,h₁,if_true,mul_add]
    rw [mul_left_comm (col t i 0) r,←mul_assoc (col t i 0),mul_inv_cancel₀ (origin_ne t hi i),one_mul]
  have hu (p) : u p=value m l j.val (t i) p := by simp [u,leak,h₁]
  by_cases h₀ : j.val=J
  · refine cancel _ (origin_ne t hi i) _ ?_ (A 1 i)
    intro p
    rw [S.code_other H t hi,hu,h₀]
  let a : Fin J := S.σ.symm ⟨j.val,by omega⟩
  have ha : (S.σ a).val=j.val := by simp [a]
  refine cancel _ (mul_ne_zero hr (pow_ne_zero (S.size-width k l m (S.σ a).val) (ht i))) _ ?_ (R a i)
  intro p
  rw [hu,←ha]
  exact S.code_deriv H t hi r a (t i) p

open Jet.Block

include hi ht in
theorem global_open (h : Interpolates k (J+2) t z) :
    Contact.Generic (fun q => Function.Injective
      (standard z (S.middle H t) (S.bus H t) (S.arm H t J) (unroll q))) := by
  obtain ⟨Q,hQ,hsep⟩ := S.fixed_coded H t z hi ht h
  apply standard_open _ _ _ _ (Q 0)
  intro x hx
  obtain ⟨h₁,h₂⟩ := (standard_iff _ _ _ _ _ _).mp hx
  apply hsep x
  · intro a i
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · exact h₂ i none
    · rw [hQ]
      exact h₁ i
  · intro j i
    have hv := h₂ i (some j)
    simp only [bus,mixRows,sum_read] at hv
    exact hv

include hi in
theorem primary_onto (h : Direct (k:=k) (J:=J) t z) :
    Function.Surjective (primary z (S.middle H t) (S.arm H t J)) := by
  intro x
  obtain ⟨v,hv⟩ := h (fun i => x i / col t i 0)
  refine ⟨v,?_⟩
  funext i
  change test (z i) (fun p => Shape.read (S.middle H t i) (S.arm H t J p)) v=x i
  simp only [S.active H t hi J (Or.inr rfl)]
  rw [scaled,hv,mul_div_cancel₀ _ (origin_ne t hi i)]

include H in
omit [NeZero m] in
theorem grid_layout (hf : J+1 ≤ start m l J) (hb : J+1+width k l m J≤b) :
    Nonempty (Layout (S.Seat b) k l m J) := by
  let _ : NeZero m := ⟨H.positive.ne'⟩
  obtain ⟨t,z,hi,ht,hg,hz⟩ := H.both_bins
  obtain ⟨e,he,he'⟩ := left_slots H hf
  obtain ⟨d,hd,hd'⟩ := S.large_seats H hb
  have g₁ := S.global_open H t z hi ht hg
  have g₂ := S.all_buses H t hi ht e he
  have g₃ := axis_generic e he d hd
  obtain ⟨q,h₁,h₂,h₃⟩ := (g₁.and (g₂.and g₃)).nonempty
  exact ⟨t,z,S.middle H t,fun j => row t (S.marker H j),S.size+1,
    S.arm H t J,unroll q,e,d,hi,S.spans H t hi,S.zero_rows H t hi,h₁,
    S.primary_onto H t z hi hz,fun i => S.weak_zero H t _ (he' i),
    fun p i => S.weak_ann H t hi p _ (hd' i),h₂,h₃⟩

#print axioms global_open
#print axioms primary_onto
#print axioms grid_layout
end
end RectangularH3.Four.Bins.Flex.Order
