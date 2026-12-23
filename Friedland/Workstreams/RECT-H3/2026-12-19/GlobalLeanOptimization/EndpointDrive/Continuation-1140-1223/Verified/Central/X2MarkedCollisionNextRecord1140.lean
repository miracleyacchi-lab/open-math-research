import X2CollisionNextPhysical1059
import X2ShortPrimaryPhysicalNonzero1059
import X2MarkedPhysicalRecord0450
namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
variable {k H A V : Type*} [Field k]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup A] [Module k A] [FiniteDimensional k A]
  [AddCommGroup V] [Module k V]
omit [FiniteDimensional k H] [FiniteDimensional k A] in
private theorem plane_inf_map1140
    (Ui O : Submodule k H) (Jp : A→ₗ[k] H)
    (hJR : Jp.range=Ui) (N : Submodule k A)
    (hKer : (O.mkQ.comp Jp).ker=N) :
    O⊓Ui=N.map Jp := by
  ext x
  constructor
  · rintro ⟨hxO,hxU⟩
    rw [←hJR] at hxU
    obtain ⟨y,rfl⟩ := hxU
    refine ⟨y,?_,rfl⟩
    rw [←hKer]
    change Submodule.Quotient.mk (Jp y)=0
    exact (Submodule.Quotient.mk_eq_zero O).mpr hxO
  · rintro ⟨y,hy,rfl⟩
    rw [←hKer] at hy
    change Submodule.Quotient.mk (Jp y)=0 at hy
    exact ⟨(Submodule.Quotient.mk_eq_zero O).mp hy,hJR ▸ LinearMap.mem_range_self Jp y⟩

private theorem old_out_rank1140
    (Ui Ug O : Submodule k H) (P : H→ₗ[k]V) (Jp : A→ₗ[k]H) (N : Submodule k A)
    (hP : P.ker=Ug) (hJR : Jp.range=Ui)
    (hK : (O.mkQ.comp Jp).ker=N) (hUi : O⊔Ui=⊤) (hUg : O⊔Ug=⊤) :
    finrank k Ui ≤ finrank k Ug + finrank k (N.map (P.comp Jp)) := by
  let S := N.map Jp
  have hInf : O⊓Ui=S := plane_inf_map1140 Ui O Jp hJR N hK
  have hS : S≤O := by rw [←hInf]; exact inf_le_left
  have hA : O⊔(Ug⊔S)=⊤ := top_unique (by
    rw [←hUg]; exact sup_le le_sup_left (le_sup_left.trans le_sup_right))
  have hB := Submodule.finrank_sup_add_finrank_inf_eq O (Ug⊔S)
  rw [hA,finrank_top] at hB
  have hC := Submodule.finrank_sup_add_finrank_inf_eq O Ui
  rw [hUi,finrank_top,hInf] at hC
  have hInc := Submodule.finrank_mono (le_inf hS le_sup_right : S≤O⊓(Ug⊔S))
  have hRank : finrank k Ui≤finrank k (Ug⊔S : Submodule k H) := by omega
  let L := P.comp (Ug⊔S : Submodule k H).subtype
  have hLK : L.ker = Ug.comap (Ug⊔S : Submodule k H).subtype := by
    change (P.comp (Ug⊔S : Submodule k H).subtype).ker = _
    rw [LinearMap.ker_comp,hP]
  have hKR : finrank k L.ker = finrank k Ug := by
    rw [hLK,← Submodule.finrank_map_subtype_eq (Ug⊔S : Submodule k H)]
    rw [Submodule.map_comap_subtype,inf_of_le_right le_sup_left]
  have hMP : Ug.map P = ⊥ := by
    apply le_antisymm _ bot_le
    rintro z ⟨x,hx,rfl⟩
    change P x = 0
    rw [←hP] at hx
    exact hx
  have hLR : L.range = N.map (P.comp Jp) := by
    change (P.comp (Ug⊔S : Submodule k H).subtype).range = _
    rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_sup,hMP,bot_sup_eq]
    exact (Submodule.map_comp Jp P N).symm
  have hh := L.finrank_range_add_finrank_ker
  rw [hKR,hLR] at hh
  omega

variable {B Qi Ti C Qj Tj I J : Type*}
  [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj]
local notation "Fi" => B⊕(Qi⊕Ti)
local notation "Fj" => C⊕(Qj⊕Tj)

/-- Restore actual next collision on the original marked short record. The
primary H0 and both donor frames remain unchanged; only Next and Out are
replaced by simultaneous physical planes. -/
theorem x2_marked_collision_next_record1140
    (d r dj rj m dNext dOut : ℕ)
    (Ui Ug : Submodule k H) (P : H→ₗ[k](I→k))
    (sl : Fi→k) (sj : Fj→k) (sI sJ : k) (starJ : Tj)
    (phys : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starJ)
    (hPU : P.ker=Ug) (hUi : finrank k Ui=finrank k (Fi→k))
    (hGap : finrank k Ui≤finrank k Ug+1)
    (hsl : Function.Injective sl) (hd : 0<d) (hr : r≤d) (hB : Nonempty B)
    (hBudget : m+(finrank k Ug+dNext-finrank k H)≤finrank k Ui) :
    ∃ pnew : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starJ,
      pnew.Jp=phys.Jp ∧ pnew.Jj=phys.Jj ∧ pnew.N=phys.N ∧
      pnew.Di=phys.Di ∧ pnew.z'=phys.z' ∧ pnew.w=phys.w ∧ pnew.v=phys.v ∧
      pnew.Next⊔Ug=⊤ ∧ Disjoint (Ug⊓pnew.Out) (Ug⊓pnew.Next) := by
  classical
  let Jp := phys.Jp
  let W := span k (Set.range (nativeBasicLift0203 (K:=k) (B:=B) (E:=Qi⊕Ti) ∘ phys.w))
  have hJR : Jp.range=Ui := phys.hJpRange
  have hR := Jp.finrank_range_add_finrank_ker
  rw [hJR,hUi] at hR
  have hJI : Function.Injective Jp :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hRankN := old_out_rank1140 Ui Ug phys.Out P Jp phys.N hPU hJR phys.hOutKer phys.hOutUi phys.hOutUg
  let Dj : LiteralDonor0134 k C (Qj⊕Tj) I J := ⟨sj,sj,(P.comp phys.Jj)∘ownerCoordinate0453,phys.z'⟩
  have hAll : LinearIndependent k (literalCoreColumn0134 phys.Di Dj phys.w
      (fun l : Fin (d-r)=>phys.w (.inl l)) sJ phys.v (fun l : Fin rj=>phys.v (.inr l))) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_sum]
    exact phys.hH0.symm
  have hLead := hAll.comp Sum.inl Sum.inl_injective
  let j : Fin (d-r)⊕Fin r := if h : d-r>0 then .inl ⟨0,h⟩ else .inr ⟨0,by omega⟩
  let b : B := Classical.choice hB
  have hNZ := x2_short_primary_physical_nonzero1059 phys.Di phys.w (fun l : Fin (d-r)=>phys.w (.inl l))
    Jp P phys.hYi (phys.hSi.symm ▸ hsl) (phys.hVi.trans phys.hSi.symm) hLead j b
  have hpos : 0<finrank k (W.map (P.comp Jp)) := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨(P.comp Jp) (nativeBasicLift0203 (K:=k) (E:=Qi⊕Ti) (phys.w j)),
        ⟨_,Submodule.subset_span ⟨j,rfl⟩,rfl⟩⟩,fun h=>hNZ (congrArg Subtype.val h)⟩
  have hRankW : finrank k Ui≤finrank k Ug+finrank k (W.map (P.comp Jp)) := by omega
  have hWi : finrank k W=d := phys.hWi
  have hWN : Disjoint W phys.N := phys.hNW.symm
  have hDimN : dNext=d+(finrank k H-finrank k Ui) := by
    have hi := plane_inf_map1140 Ui phys.Next Jp hJR W phys.hNextKer
    have hh := Submodule.finrank_sup_add_finrank_inf_eq phys.Next Ui
    rw [sup_comm,phys.hUiNext,finrank_top,hi,
        ←(Submodule.equivMapOfInjective Jp hJI W).finrank_eq,hWi,phys.hNextDim] at hh
    have hU := Submodule.finrank_le Ui
    omega
  have hDimO : dOut=m+(finrank k H-finrank k Ui) := by
    have hi := plane_inf_map1140 Ui phys.Out Jp hJR phys.N phys.hOutKer
    have hh := Submodule.finrank_sup_add_finrank_inf_eq phys.Out Ui
    rw [phys.hOutUi,finrank_top,hi,←(Submodule.equivMapOfInjective Jp hJI phys.N).finrank_eq,phys.hN,phys.hOutDim] at hh
    have hU := Submodule.finrank_le Ui
    omega
  obtain ⟨Nt,Ot,hNt,hOt,hNk,hOk,hNtU,hNtG,hOtU,hOtG,hSep⟩ :=
    x2_collision_next_physical1059 Ui Ug P Jp W phys.N hJI hJR hPU hWN hRankW hRankN
      (by rw [hWi,phys.hN,←hDimN]; exact hBudget)
  let pn : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starJ :=
    { phys with
      Next:=Nt
      Out:=Ot
      hNextDim:= hNt.trans (by rw [hWi,←hDimN])
      hOutDim:= hOt.trans (by rw [phys.hN,←hDimO])
      hUiNext:= (sup_comm _ _).trans hNtU
      hOutUi:=hOtU
      hOutUg:=hOtG
      hNextKer:=hNk
      hOutKer:=hOk }
  exact ⟨pn,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hNtG,hSep⟩
#print axioms x2_marked_collision_next_record1140
end RectangularH3.X2
