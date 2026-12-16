import PairRoom33
import PairSlopes33
import PairActions34

/-! The single omitted derivative produces exactly one scalar error,
shared by every moment at that partner. This fact remains valid for
compressed systems as well as for the literal first jet. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins
open scoped BigOperators
variable {I J S P C : Type*} [AddCommGroup C] [Module ℂ C] [Fintype J]
variable (τ : S → J) (t : J → ℂ)
    (Y : J ⊕ S → P → ℂ) (Z : J ⊕ S → C)
    (p r : ℕ) (U V : Sheet P C)

def potential (i : J ⊕ S) (j : J) :=
  diff p (t j) (t (index τ i)) * U (Y (.inl j)) (Z i) +
  diff r (t j) (t (index τ i)) * V (Y (.inl j)) (Z i)

def regularMoment (i : J ⊕ S) (w : J → ℂ) :=
  ∑ j,w j * potential τ t Y Z p r U V i j

theorem missing_moments (hi : Function.Injective t)
    (h : Missing Sum.inl (t ∘ index τ) Y Z p r U V) :
    ∃ β : S → ℂ, ∀ w : J → ℂ, (∑ j,w j • Y (.inl j))=0 →
      (∀ i,regularMoment τ t Y Z p r U V (.inl i) w=0) ∧
      (∀ s,regularMoment τ t Y Z p r U V (.inr s) w=w (τ s)*β s) := by
  classical
  obtain ⟨L,hL⟩ := h
  let f (i : J ⊕ S) (j) := potential τ t Y Z p r U V i j-L i (Y (.inl j))
  have aux (i) (j) (h : j ≠ index τ i ∨ Sum.inl j=i) : f i j=0 :=
    sub_eq_zero.mpr (hL i j (h.imp hi.ne id))
  refine ⟨fun s => f (.inr s) (τ s),fun w hw => ?_⟩
  have back (i) : regularMoment τ t Y Z p r U V i w = ∑ j,w j*f i j := by
    have hz := congrArg (L i) hw
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hz
    simp only [f,mul_sub,Finset.sum_sub_distrib,hz,sub_zero,regularMoment]
  constructor
  · intro i
    rw [back]
    exact Finset.sum_eq_zero (fun j _ => mul_eq_zero_of_right _ (aux (.inl i) j
      ((ne_or_eq j i).imp id (congrArg Sum.inl))))
  · intro s
    rw [back]
    exact Finset.sum_eq_single_of_mem (τ s) (Finset.mem_univ _)
      (fun j _ hj => mul_eq_zero_of_right _ (aux (.inr s) j (Or.inl hj)))

#print axioms missing_moments
end
end RectangularH3.Four.Jet

/-! The projected row test uses the very same omitted-row scalar
as the literal marker relations, not a separately imposed condition. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite Bins.PairData
open scoped Classical BigOperators
variable {k l m D δ : ℕ}

theorem combine_test {I : Type*} [Fintype I] (z : Fin l → ℂ)
    (w u v : I → ℂ) (f g : I → Fin k → ℂ) (x : Cell k l → ℂ) :
    ∑ i,w i * (u i*test z (f i) x + v i*test z (g i) x)=
    test z (fun j => ∑ i,w i*(u i*f i j + v i*g i j)) x := by
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,←Finset.sum_add_distrib,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

variable (H : PairData k l m D δ) (τ : Fin δ → Fin (m-δ)) (t : Fin (m-δ) → ℂ)
    (z : Group m δ → Fin l → ℂ)
    (A B : Fin k → H.Seat → ℂ) (U V : Fin δ → Fin k → ℂ)

def blockShare : Projection (Room H) k := fun a p =>
  if a=0 then Sum.elim (A p) (fun s => U s p) else Sum.elim (B p) (fun s => V s p)

theorem on_left (i : Fin (m-δ)) (a : Fin 2) (p : Fin k) :
    Bins.Shape.read (chosen H t (.inl i)) (blockShare H A B U V a p) =
      if a=0 then H.reg t A i p else H.reg t B i p := by
  rw [Bins.Shape.read,Fintype.sum_sum_type]
  by_cases h : a=0 <;> simp [blockShare,chosen,baseIn,h,reg,Bins.Shape.read]

theorem on_right (s : Fin δ) (a : Fin 2) (p : Fin k) :
    Bins.Shape.read (chosen H t (.inr s)) (blockShare H A B U V a p) =
      if a=0 then U s p else V s p := by
  rw [Bins.Shape.read,Fintype.sum_sum_type]
  by_cases h : a=0 <;> simp [blockShare,chosen,h,Pi.single_apply]

theorem first_sheet {P : Type*} [Fintype P] (Q : Projection P k)
    (x : Cell k l → ℂ) (y : P → ℂ) (v : Fin l → ℂ) :
    (pairSheet Q x).1 y v=test v (fun p => Bins.Shape.read y (Q 0 p)) x := rfl

theorem second_sheet {P : Type*} [Fintype P] (Q : Projection P k)
    (x : Cell k l → ℂ) (y : P → ℂ) (v : Fin l → ℂ) :
    (pairSheet Q x).2 y v=test v (fun p => Bins.Shape.read y (Q 1 p)) x := rfl

theorem moment_row (x : Cell k l → ℂ) (j : Fin D) (i : Group m δ) :
    regularMoment τ t (chosen H t) z (m/l+3) 3
      (pairSheet (blockShare H A B U V) x).1 (pairSheet (blockShare H A B U V) x).2
      i (row t (H.marker j)) =
      test (z i) (H.pulseRow t A B j (index τ i)) x := by
  let u := fun j => diff (m/l+3) (t j) (t (index τ i))
  let v := fun j => diff 3 (t j) (t (index τ i))
  have h := combine_test (z i) (row t (H.marker j)) u v (H.reg t A) (H.reg t B) x
  simp only [regularMoment,potential,first_sheet,second_sheet,on_left,if_true,
    show (1:Fin 2)≠0 by decide,if_false]
  exact h

theorem compressed_gate (hi : Function.Injective t) (hg : H.PartnerGate τ t z A B U V) :
    RoomH τ t (chosen H t) z (m/l+3) 3 (blockShare H A B U V) := by
  intro x hx
  obtain ⟨hd,hc,hm⟩ := (compressed_zero _ _ _ _ _ _ _ _).mp hx
  obtain ⟨β,hβ⟩ := missing_moments _ _ _ _ _ _ _ _ hi hm
  have rows (j : Fin D) := hβ (row t (H.marker j)) (chosen_moments H t hi j)
  have regs (i : Fin (m-δ)) := hd (.inl i)
  have partners (s : Fin δ) := hd (.inr s)
  unfold Collided at hc
  simp only [first_sheet,second_sheet,on_left,on_right,if_true,
    show (1:Fin 2)≠0 by decide,if_false] at regs partners hc
  refine (hg x β (fun i => (regs i).1) (fun i => (regs i).2)
    (fun s => (partners s).1) (fun s => (partners s).2)
    (fun s => (hc s).1) (fun s => (hc s).2) ?_ ?_).1
  · intro j i
    exact (moment_row H τ t z A B U V x j (.inl i)).symm.trans ((rows j).1 i)
  · intro j s
    exact (moment_row H τ t z A B U V x j (.inr s)).symm.trans ((rows j).2 s)

theorem gateH (hi : Function.Injective t) (hn : ∀ i,t i≠0)
    (h : sound k l m D (index τ) (twin τ) t z) : GoalH H τ (m+1+l) := by
  have hd := H.hd'
  have hm := H.hm
  let _ : NeZero (m-δ) := ⟨by omega⟩
  obtain ⟨A,B,U,V,hg⟩ := H.partner_solution τ t z hi hn h
  have he := compressed_gate H τ t z A B U V hi hg
  let T : Fin (m+1) → ℂ := fun j => j.val
  have hT : Function.Injective T := fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨Z,W,R,hz⟩ := room_lift τ t (chosen H t) z (m/l+3) 3 (blockShare H A B U V) T D
      (by rw [room_card];omega) (by omega) (c:=m+1+l) rfl hT he
  exact ⟨t,T,Z,W,R,hi,hn,hz⟩

#print axioms combine_test
#print axioms on_left
#print axioms on_right
#print axioms moment_row
#print axioms compressed_gate
#print axioms gateH
end
end RectangularH3.Four.Jet
