import U2Diagonal77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] {m d r : ℕ}

variable {p h : ℕ}

def Slopes (s : C m) (x y : ℂ) :=
  Function.Injective s ∧ (∀i,s i≠x) ∧ (∀i,s i≠y) ∧ x≠y

theorem slopes (m : ℕ) : ∃ (s : C m) (x y : ℂ), Slopes s x y := by
  refine ⟨fun i => (i.val+2:ℕ),0,1,?_,?_,?_,zero_ne_one⟩
  · intro i j h
    apply Fin.ext
    exact Nat.add_right_cancel (Nat.cast_injective (R:=ℂ) h)
  · intro i
    exact Nat.cast_ne_zero.mpr (by omega)
  intro i a
  have : i.val+2=1 := Nat.cast_injective (R:=ℂ) (a.trans (Nat.cast_one (R:=ℂ)).symm)
  omega

def Incidence (U V H : Submodule ℂ Y) (p d h : ℕ) (s : C m) (x y : ℂ) :=
  ∃ W E : Submodule ℂ (C m), E≤W ∧ finrank ℂ ↥W=d ∧ finrank ℂ ↥E=h ∧
    (∀ v∈W, ∀ i : Fin m, p ≤ i.val → v i=0) ∧ (∀ i : Fin m, Pi.single i (1:ℂ)∉W) ∧
    let W0 := W.map (diagonal (weight s x))
    let Ws := W.map (diagonal (weight s y))
    let Es := E.map (diagonal (weight s y))
    Disjoint W Es ∧ Disjoint W0 Es ∧
      ∃ φ, Sends W W0 Ws Es U V H d (d-h) φ

theorem incidence (u : Slots m p d h) (U V H : Submodule ℂ Y)
    (ab : Disjoint (U ⊓ V) (U ⊓ H)) (ad : finrank ℂ ↥(U ⊓ V)=d)
    (room : h≤finrank ℂ ↥(U ⊓ H)) (size : finrank ℂ ↥U=m)
    {s : C m} {x y : ℂ} (ss : Slopes s x y) :
    Incidence U V H p d h s x y := by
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
  have e : finrank ℂ ↥u.small=h := by
    unfold Slots.small
    have hf : Function.Injective (u.vectors.comp (trim d h)) := fun _ _ eq => trim_inj u.he (u.inj eq)
    rw [LinearMap.finrank_range_of_inj hf,finrank_pi,Fintype.card_fin]
  have dim (P : Submodule ℂ (C m)) {z : C m} (nz : ∀i,z i≠0) :
      finrank ℂ ↥(P.map (diagonal z))=finrank ℂ ↥P :=
    (Submodule.equivMapOfInjective _ (inj z nz) P).finrank_eq.symm
  refine ⟨_,_,u.contained,w,e,?_,u.no_single,a,b,?_⟩
  · rintro _ ⟨v,rfl⟩ i hi
    exact u.supported v i hi
  apply place _ _ _ _ _ _ _ w ((dim _ ax).trans w) ((dim _ ay).trans w) ?_
    (Submodule.map_mono u.contained) a b ab ad ?_ ?_
  · rw [dim _ ay,e,Nat.add_sub_of_le u.he]
  · rwa [dim _ ay,e]
  rw [finrank_pi,Fintype.card_fin,size]

#print axioms incidence
#print axioms slopes
end
end RectangularH3.U2Jan.High77
