import X2FixedOutgoingReceiverCollisionNext1059
import X2ConcreteOutNext2033
import Mathlib.Tactic.FinCases
namespace RectangularH3.X2
open Module Submodule LinearMap
variable {K H A B V : Type*} [Field K] [Infinite K]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup V] [Module K V]
omit [FiniteDimensional K B] in
/-- Simultaneous physical plane extension for each genuine repeated receiver
owner. No primary/secondary frame moves. The chosen next plane and all
three possible repeated owner planes share the same actual projection P. -/
theorem x2_collision_planes1140 (t : Fin 3)
    (Ui Ug : Submodule K H) (P : H→ₗ[K]V)
    (Jp : A→ₗ[K]H) (Jj : B→ₗ[K]H) (W N : Submodule K A)
    (hJ : Function.Injective Jp) (hU : Jp.range=Ui) (hP : P.ker=Ug)
    (hWN : Disjoint W N) (hSepN : Disjoint N (P.comp Jp).ker)
    (hTopI : Ui⊔Ug=⊤) (hTopJ : Jj.range⊔Ug=⊤)
    (hJdis : Disjoint (P.comp Jj).ker (Ui.mkQ.comp Jj).ker)
    (hRankW : finrank K Ui ≤ finrank K Ug + finrank K (W.map (P.comp Jp)))
    (hRankN : finrank K Ui ≤ finrank K Ug + finrank K (N.map (P.comp Jp)))
    (hBudget : finrank K N+(finrank K Ug+
      (![finrank K Jj.range,finrank K Ui,finrank K W+(finrank K H-finrank K Ui)] : Fin 3→ℕ) t-
      finrank K H)≤finrank K Ui) :
    ∃ Next Out : Submodule K H,
      let GO := (![Jj.range,Ui,Next] : Fin 3→Submodule K H) t
      finrank K Next=finrank K W+(finrank K H-finrank K Ui) ∧
      finrank K Out=finrank K N+(finrank K H-finrank K Ui) ∧
      (Next.mkQ.comp Jp).ker=W ∧ (Out.mkQ.comp Jp).ker=N ∧
      Next⊔Ui=⊤ ∧ Out⊔Ui=⊤ ∧ Out⊔Ug=⊤ ∧ GO⊔Ug=⊤ ∧
      Disjoint (Ug⊓Out) (Ug⊓GO) := by
  obtain ⟨Next,hNext,hWK,hNextUi,hNextUg⟩ :=
    x2_concrete_out_next2033 Ui Ug W Jp hJ hU P hP (P.comp Jp) rfl hRankW
  let GO := (![Jj.range,Ui,Next] : Fin 3→Submodule K H) t
  have hGOT : GO⊔Ug=⊤ := by
    fin_cases t
    · exact hTopJ
    · exact hTopI
    · exact hNextUg
  have hGOD : finrank K GO =
      (![finrank K Jj.range,finrank K Ui,finrank K W+(finrank K H-finrank K Ui)] : Fin 3→ℕ) t := by
    fin_cases t
    · rfl
    · rfl
    · exact hNext
  let S := N.map Jp
  have hS : S≤Ui := by rintro x ⟨y,_,rfl⟩; rw [←hU]; exact LinearMap.mem_range_self Jp y
  have hSD : finrank K S=finrank K N := (Submodule.equivMapOfInjective Jp hJ N).finrank_eq.symm
  have hDis : Disjoint S (Ug⊓GO) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    fin_cases t
    · change x∈Ug⊓Jj.range at hy
      obtain ⟨z,rfl⟩ := hy.2
      have h0 : z∈(P.comp Jj).ker := by
        change P (Jj z)=0
        rw [←hP] at hy
        exact hy.1
      have h1 : z∈(Ui.mkQ.comp Jj).ker := by
        change Submodule.Quotient.mk (Jj z)=0
        exact (Submodule.Quotient.mk_eq_zero Ui).mpr (hS hx)
      rw [Submodule.disjoint_def.mp hJdis z h0 h1,map_zero]
    · obtain ⟨y,hyN,rfl⟩ := hx
      have hyK : y∈(P.comp Jp).ker := by
        change P (Jp y)=0
        have hz := hy.1
        rw [←hP] at hz
        exact hz
      rw [Submodule.disjoint_def.mp hSepN y hyN hyK,map_zero]
    · obtain ⟨y,hyN,rfl⟩ := hx
      have hyW : y∈W := by
        rw [←hWK]
        change Submodule.Quotient.mk (Jp y)=0
        exact (Submodule.Quotient.mk_eq_zero Next).mpr hy.2
      rw [Submodule.disjoint_def.mp hWN y hyW hyN,map_zero]
  have hT := Submodule.finrank_sup_add_finrank_inf_eq Ug GO
  rw [sup_comm,hGOT,finrank_top,hGOD] at hT
  have hBud : finrank K S+finrank K (Ug⊓GO : Submodule K H)≤finrank K Ui := by
    rw [hSD]
    omega
  let L := P.comp (Ug⊔S : Submodule K H).subtype
  have hLK : L.ker=Ug.comap (Ug⊔S : Submodule K H).subtype := by
    change (P.comp (Ug⊔S : Submodule K H).subtype).ker=_
    rw [LinearMap.ker_comp,hP]
  have hKR : finrank K L.ker=finrank K Ug := by
    rw [hLK,←Submodule.finrank_map_subtype_eq (Ug⊔S : Submodule K H)]
    rw [Submodule.map_comap_subtype,inf_of_le_right le_sup_left]
  have hMP : Ug.map P=⊥ := by
    apply le_antisymm _ bot_le
    rintro z ⟨x,hx,rfl⟩
    change P x=0
    rw [←hP] at hx
    exact hx
  have hLR : L.range=N.map (P.comp Jp) := by
    change (P.comp (Ug⊔S : Submodule K H).subtype).range=_
    rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_sup,hMP,bot_sup_eq]
    exact (Submodule.map_comp Jp P N).symm
  have hh := L.finrank_range_add_finrank_ker
  rw [hKR,hLR] at hh
  obtain ⟨Out,_,hO,hInf,hOU,hOG,hSep⟩ :=
    x2_fixed_outgoing_receiver_collision_next1059 Ui Ug GO S hS hDis hBud (by omega)
  rw [hSD] at hO
  refine ⟨Next,Out,hNext,hO,hWK,?_,hNextUi,hOU,hOG,hGOT,hSep⟩
  ext x
  change (Submodule.Quotient.mk (Jp x) : H⧸Out)=0 ↔ x∈N
  rw [Submodule.Quotient.mk_eq_zero]
  have hxU : Jp x∈Ui := hU ▸ LinearMap.mem_range_self Jp x
  constructor
  · intro hx
    have hi : Jp x∈Out⊓Ui := ⟨hx,hxU⟩
    rw [hInf] at hi
    obtain ⟨y,hy,hxy⟩ := hi
    exact hJ hxy ▸ hy
  · intro hx
    have hi : Jp x∈S := ⟨x,hx,rfl⟩
    rw [←hInf] at hi
    exact hi.1
#print axioms x2_collision_planes1140
end RectangularH3.X2
