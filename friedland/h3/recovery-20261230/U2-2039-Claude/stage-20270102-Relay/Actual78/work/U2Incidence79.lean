import U2Uniform79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] {m d r : ℕ}

variable {p h : ℕ}

variable {k:ℕ}
open Receiver79
def Incidence79 (k:ℕ) (U V H : Submodule ℂ Y) (p d h : ℕ) (s : C m) (x y : ℂ) :=
  ∃ W E : Submodule ℂ (C m), E≤W ∧ finrank ℂ ↥W=d ∧ finrank ℂ ↥E=h ∧
    (∀ v∈W, ∀ i : Fin m, p ≤ i.val → v i=0) ∧ (∀ i : Fin m, Pi.single i (1:ℂ)∉W) ∧
    Uniform p d s y W E ∧
    let W0 := W.map (diagonal (weight s x))
    let Ws := W.map (diagonal (weight s y))
    let Es := E.map (diagonal (weight s y))
    Disjoint W Es ∧ Disjoint W0 Es ∧
      ∃ φ, Sends W W0 Ws Es U V H d (d-h) φ ∧ min k (d+(d-h)) ≤ SumSize W φ H s x y

theorem incidence79 (base : Slots m p d h) (U V H : Submodule ℂ Y)
    (ab : Disjoint (U ⊓ V) (U ⊓ H)) (ad : finrank ℂ ↥(U ⊓ V)=d)
    (room : h≤finrank ℂ ↥(U ⊓ H)) (size : finrank ℂ ↥U=m)
    (dk:d≤k) (pk:k+h≤p) (cap:k+finrank ℂ ↥(U ⊓ H)≤m)
    {s : C m} {x y : ℂ} (ss : Slopes s x y) :
    Incidence79 k U V H p d h s x y := by
  by_cases short:p≤2*d
  · obtain ⟨W,E,u,v,w,su,no,rest⟩:=incidence78 base U V H ab ad room size dk pk cap ss
    refine ⟨W,E,u,v,w,su,no,?_,rest⟩
    intro I hi
    have emp:I=∅:=Finset.card_eq_zero.mp (by omega)
    subst I
    have e:baseCols (∅:Finset (Fin m)) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,_⟩
      exact (Finset.notMem_empty _ i.2).elim
    exact disjoint_bot_left.mono_left e
  have bd:2*d<p:=by omega
  let j:=min d (k+h-d)
  have hd:=base.he
  have hj:h≤j := by unfold j;omega
  have jd:j≤d:=min_le_left _ _
  have hu:=ss.1
  have ny:=ss.2.2.1
  have ax : ∀i, weight s x i≠0 := fun i => inv_ne_zero (sub_ne_zero.mpr (ss.2.1 i))
  have ay : ∀i, weight s y i≠0 := fun i => inv_ne_zero (sub_ne_zero.mpr (ny i))
  let W:=odds p s y d
  let P:=odds p s y h
  let J:=odds p s y j
  have w:finrank ℂ ↥W=d:=odds_dim base.hm bd.le hu y
  have pd:finrank ℂ ↥P=h:=odds_dim base.hm (by omega) hu y
  have e:finrank ℂ ↥J=j:=odds_dim base.hm (by omega) hu y
  have p0:P≤J:=odd_mono hj
  have jw:J≤W:=odd_mono jd
  have a0:Disjoint W (W.map (diagonal (weight s y))):=by
    rw [show W=odds p s y d from rfl,shift_down ny]
    exact alternating base.hm bd.le hu y
  have a:=a0.mono_right (Submodule.map_mono (f:=diagonal (weight s y)) jw)
  have b:=(two_weights W ss a0).mono_right (Submodule.map_mono (f:=diagonal (weight s y)) jw)
  have dim (P : Submodule ℂ (C m)) {z : C m} (nz : ∀i,z i≠0) :
      finrank ℂ ↥(P.map (diagonal z))=finrank ℂ ↥P :=
    (Submodule.equivMapOfInjective _ (inj z nz) P).finrank_eq.symm
  let D0:=diagonal (weight s x)
  let D1:=diagonal (weight s y)
  have sub:P≤W:=p0.trans jw
  have mono:P.map D1≤J.map D1:=Submodule.map_mono p0
  have rP:finrank ℂ ↥(P.map D1)=h := (dim _ ay).trans pd
  have rJ:finrank ℂ ↥(J.map D1)=j := (dim _ ay).trans e
  refine ⟨W,P,sub,w,pd,odd_support,odd_no_axis base.hm bd hu y,
    odd_uniform base.hm hu ny hd,a.mono_right mono,b.mono_right mono,?_⟩
  have space:d+finrank ℂ ↥(J.map D1)+finrank ℂ ↥(U ⊓ H)≤finrank ℂ (C m)+finrank ℂ ↥(P.map D1):=by
    rw [finrank_pi,Fintype.card_fin,rJ,rP]
    unfold j;omega
  obtain ⟨φ,hφ,high⟩:=place78 W (W.map D0) (W.map D1) (P.map D1) (J.map D1) U V H
    (r:=d-h) w ((dim _ ax).trans w) ((dim _ ay).trans w) (by omega) (Submodule.map_mono sub)
    (a.mono_right mono) b mono (Submodule.map_mono jw) space ab ad
    (rP.le.trans room) (by rw [finrank_pi,Fintype.card_fin,size])
  refine ⟨φ,hφ,?_⟩
  rw [rJ,rP] at high
  change min k (d+(d-h))≤rankAt H ((W.map D0 ⊔ W.map D1).map φ)
  unfold j at high
  omega

#print axioms incidence79
end
end RectangularH3.U2Jan.High77

