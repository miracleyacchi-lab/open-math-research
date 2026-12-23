import X2FixedOutgoingReceiverCollisionNext1059
import X2ConcreteOutNext2033

namespace RectangularH3.X2
open Module Submodule LinearMap
variable {K H A V : Type*} [Field K] [Infinite K]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup V] [Module K V]

/-- At the collision out(g)=next(i), construct the physical Next before
Out, but do not alter J, W, or N. Both planes span together with Ug and
their receiver intersections are disjoint. The budget here is the actual
intersection lower bound, not an abstract matrix independence premise. -/
theorem x2_collision_next_physical1059
    (Ui Ug : Submodule K H) (P : H →ₗ[K] V)
    (J : A →ₗ[K] H) (W N : Submodule K A)
    (hJ : Function.Injective J) (hU : J.range=Ui) (hP : P.ker=Ug)
    (hWN : Disjoint W N)
    (hRankW : finrank K Ui ≤ finrank K Ug + finrank K (W.map (P.comp J)))
    (hRankN : finrank K Ui ≤ finrank K Ug + finrank K (N.map (P.comp J)))
    (hBudget : finrank K N + (finrank K Ug +
        (finrank K W + (finrank K H-finrank K Ui)) - finrank K H) ≤ finrank K Ui) :
    ∃ Next Out : Submodule K H,
      finrank K Next=finrank K W+(finrank K H-finrank K Ui) ∧
      finrank K Out=finrank K N+(finrank K H-finrank K Ui) ∧
      (Next.mkQ.comp J).ker=W ∧ (Out.mkQ.comp J).ker=N ∧
      Next⊔Ui=⊤ ∧ Next⊔Ug=⊤ ∧ Out⊔Ui=⊤ ∧ Out⊔Ug=⊤ ∧
      Disjoint (Ug⊓Out) (Ug⊓Next) := by
  obtain ⟨Next,hNext,hWK,hNextUi,hNextUg⟩ :=
    x2_concrete_out_next2033 Ui Ug W J hJ hU P hP (P.comp J) rfl hRankW
  let S := N.map J
  have hS : S ≤ Ui := by
    rintro x ⟨y,_,rfl⟩
    rw [←hU]
    exact LinearMap.mem_range_self J y
  have hSD : finrank K S = finrank K N :=
    (Submodule.equivMapOfInjective J hJ N).finrank_eq.symm
  have hDis : Disjoint S (Ug ⊓ Next) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    obtain ⟨y,hyN,rfl⟩ := hx
    have hyW : y ∈ W := by
      rw [←hWK]
      change Submodule.Quotient.mk (J y)=0
      exact Submodule.Quotient.mk_eq_zero Next |>.mpr hy.2
    have hyzero := Submodule.disjoint_def.mp hWN y hyW hyN
    rw [hyzero,map_zero]
  have hT := Submodule.finrank_sup_add_finrank_inf_eq Ug Next
  rw [sup_comm,hNextUg,finrank_top,hNext] at hT
  have hBud : finrank K S + finrank K (Ug⊓Next : Submodule K H) ≤ finrank K Ui := by
    rw [hSD]
    omega
  let L := P.comp (Ug⊔S : Submodule K H).subtype
  have hLK : L.ker = Ug.comap (Ug⊔S : Submodule K H).subtype := by
    change (P.comp (Ug⊔S : Submodule K H).subtype).ker = _
    rw [LinearMap.ker_comp,hP]
  have hKR : finrank K L.ker = finrank K Ug := by
    rw [hLK,← Submodule.finrank_map_subtype_eq (Ug⊔S : Submodule K H)]
    rw [Submodule.map_comap_subtype,inf_of_le_right le_sup_left]
  have hMP : Ug.map P = ⊥ := by
    apply le_antisymm _ bot_le
    rintro z ⟨x,hx,rfl⟩
    change P x = 0
    rw [←hP] at hx
    exact hx
  have hLR : L.range = N.map (P.comp J) := by
    change (P.comp (Ug⊔S : Submodule K H).subtype).range = _
    rw [LinearMap.range_comp,Submodule.range_subtype]
    rw [Submodule.map_sup,hMP,bot_sup_eq]
    exact (Submodule.map_comp J P N).symm
  have hA := L.finrank_range_add_finrank_ker
  rw [hKR,hLR] at hA
  obtain ⟨Out,_,hOut,hInf,hOutUi,hOutUg,hSep⟩ :=
    x2_fixed_outgoing_receiver_collision_next1059 Ui Ug Next S hS hDis hBud (by omega)
  rw [hSD] at hOut
  refine ⟨Next,Out,hNext,hOut,hWK,?_,hNextUi,hNextUg,hOutUi,hOutUg,hSep⟩
  ext x
  change (Submodule.Quotient.mk (J x) : H ⧸ Out) = 0 ↔ x∈N
  rw [Submodule.Quotient.mk_eq_zero]
  have hxU : J x ∈ Ui := hU ▸ LinearMap.mem_range_self J x
  constructor
  · intro hx
    have hi : J x ∈ Out⊓Ui := ⟨hx,hxU⟩
    rw [hInf] at hi
    obtain ⟨y,hy,hxy⟩ := hi
    exact hJ hxy ▸ hy
  · intro hx
    have hi : J x ∈ S := ⟨x,hx,rfl⟩
    rw [←hInf] at hi
    exact hi.1
#print axioms x2_collision_next_physical1059
end RectangularH3.X2
