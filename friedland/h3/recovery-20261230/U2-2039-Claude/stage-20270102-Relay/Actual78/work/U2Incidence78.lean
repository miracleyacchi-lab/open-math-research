import U2Place78
import U2Move81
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
def SumSize (W:Submodule ℂ (C m)) (φ:C m →ₗ[ℂ] Y) (H:Submodule ℂ Y) (s:C m) (x y:ℂ) :=
  rankAt H (((W.map (diagonal (weight s x))) ⊔ (W.map (diagonal (weight s y)))).map φ)

def Incidence78 (k:ℕ) (U V H : Submodule ℂ Y) (p d h : ℕ) (s : C m) (x y : ℂ) :=
  ∃ W E : Submodule ℂ (C m), E≤W ∧ finrank ℂ ↥W=d ∧ finrank ℂ ↥E=h ∧
    (∀ v∈W, ∀ i : Fin m, p ≤ i.val → v i=0) ∧ (∀ i : Fin m, Pi.single i (1:ℂ)∉W) ∧
    let W0 := W.map (diagonal (weight s x))
    let Ws := W.map (diagonal (weight s y))
    let Es := E.map (diagonal (weight s y))
    Disjoint W Es ∧ Disjoint W0 Es ∧
      ∃ φ, Sends W W0 Ws Es U V H d (d-h) φ ∧ min k (d+(d-h)) ≤ SumSize W φ H s x y

theorem incidence78 (base : Slots m p d h) (U V H : Submodule ℂ Y)
    (ab : Disjoint (U ⊓ V) (U ⊓ H)) (ad : finrank ℂ ↥(U ⊓ V)=d)
    (room : h≤finrank ℂ ↥(U ⊓ H)) (size : finrank ℂ ↥U=m)
    (dk:d≤k) (pk:k+h≤p) (cap:k+finrank ℂ ↥(U ⊓ H)≤m)
    {s : C m} {x y : ℂ} (ss : Slopes s x y) :
    Incidence78 k U V H p d h s x y := by
  let j:=min d (k+h-d)
  have hd:=base.he
  have hj:h≤j := by unfold j;omega
  have jd:j≤d:=min_le_left _ _
  have u:Slots m p d j:=⟨base.hm,base.hd,by unfold j;omega,jd⟩
  obtain ⟨hu,nx,ny,ne⟩ := ss
  have ax : ∀i, weight s x i≠0 := fun i => inv_ne_zero (sub_ne_zero.mpr (nx i))
  have ay : ∀i, weight s y i≠0 := fun i => inv_ne_zero (sub_ne_zero.mpr (ny i))
  obtain ⟨f,g⟩ := sep s hu x y ne
  have id : diagonal (1 : C m)=LinearMap.id := by ext i j; simp [diagonal]
  have a := u.separated (fun i => (show (1 : C m) i≠0 from one_ne_zero)) f
  rw [id,Submodule.map_id] at a
  have b := u.separated ax g
  have w : finrank ℂ ↥u.vectors.range=d := by
    rw [LinearMap.finrank_range_of_inj u.inj,finrank_pi,Fintype.card_fin]
  have e : finrank ℂ ↥u.small=j := by
    unfold Slots.small
    have hf : Function.Injective (u.vectors.comp (trim d j)) := fun _ _ eq => trim_inj u.he (u.inj eq)
    rw [LinearMap.finrank_range_of_inj hf,finrank_pi,Fintype.card_fin]
  have dim (P : Submodule ℂ (C m)) {z : C m} (nz : ∀i,z i≠0) :
      finrank ℂ ↥(P.map (diagonal z))=finrank ℂ ↥P :=
    (Submodule.equivMapOfInjective _ (inj z nz) P).finrank_eq.symm
  obtain ⟨P,p0,pd⟩:=smaller81 u.small (n:=h) (by omega)
  let W:=u.vectors.range
  let D0:=diagonal (weight s x)
  let D1:=diagonal (weight s y)
  have sub:P≤W:=p0.trans u.contained
  have mono:P.map D1≤u.small.map D1:=Submodule.map_mono p0
  have rP:finrank ℂ ↥(P.map D1)=h := (dim _ ay).trans pd
  have rJ:finrank ℂ ↥(u.small.map D1)=j := (dim _ ay).trans e
  refine ⟨W,P,sub,w,pd,?_,u.no_single,a.mono_right mono,b.mono_right mono,?_⟩
  · rintro _ ⟨v,rfl⟩ i hi
    exact u.supported v i hi
  have space:d+finrank ℂ ↥(u.small.map D1)+finrank ℂ ↥(U ⊓ H)≤finrank ℂ (C m)+finrank ℂ ↥(P.map D1):=by
    rw [finrank_pi,Fintype.card_fin,rJ,rP]
    unfold j;omega
  obtain ⟨φ,hφ,high⟩:=place78 W (W.map D0) (W.map D1) (P.map D1) (u.small.map D1) U V H
    (r:=d-h) w ((dim _ ax).trans w) ((dim _ ay).trans w) (by omega) (Submodule.map_mono sub)
    (a.mono_right mono) b mono (Submodule.map_mono u.contained) space ab ad
    (rP.le.trans room) (by rw [finrank_pi,Fintype.card_fin,size])
  refine ⟨φ,hφ,?_⟩
  rw [rJ,rP] at high
  change min k (d+(d-h))≤rankAt H ((W.map D0 ⊔ W.map D1).map φ)
  unfold j at high
  omega

#print axioms incidence78
end
end RectangularH3.U2Jan.High77
