import G29OneTargetNativeGroup
import G29OneTargetGroupKernel

namespace RectangularH3.G29OneTarget
open Matrix

theorem native_group_end_le2342 (i : Fin 25) (G : Group) (hG : G∈roster[i.val]!.toList) :
    G.start+G.coords.size ≤ M i.val := by
  have hp := (group_legal i _ (Array.mem_toList_iff.mp hG)).1.2.2.2.1
  have hmem : G.start + G.coords.size - 1 ∈ localLabels2342 G := by
    apply List.mem_range'_1.mpr
    omega
  have hu : G.start + G.coords.size - 1 ∈ List.range (M i.val) := by
    rw [←donor_labels i,List.mem_flatMap]
    exact ⟨G,hG,hmem⟩
  have he := List.mem_range.mp hu
  omega

def native_group_embedding2342 (i : Fin 25) (G : Group) (hG : G∈roster[i.val]!.toList) :
    Fin G.coords.size ↪ Fin (M i.val) where
  toFun u := ⟨G.start+u.val, Nat.add_lt_add_left u.isLt _ |>.trans_le
    (native_group_end_le2342 i G hG)⟩
  inj' := by
    intro a b h
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun j : Fin (M i.val) => j.val) h))

def native_group_support2342 (i : Fin 25) (G : Group) (hG : G∈roster[i.val]!.toList) :
    Finset (Fin (M i.val)) :=
  Finset.univ.map (native_group_embedding2342 i G hG)

theorem native_group_support_iff2342 (i : Fin 25) (G : Group) (hG : G∈roster[i.val]!.toList)
    (u : Fin (M i.val)) :
    u ∈ native_group_support2342 i G hG ↔ u.val ∈ localLabels2342 G := by
  rw [native_group_support2342,Finset.mem_map,List.mem_range'_1]
  constructor
  · rintro ⟨v,_,rfl⟩
    change G.start ≤ G.start+v.val ∧ G.start+v.val < G.start+G.coords.size
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left v.isLt _⟩
  · rintro ⟨ha,hb⟩
    refine ⟨⟨u.val-G.start,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
    change G.start+(u.val-G.start)=u.val
    omega

theorem native_group_coefficient_capacity2342 (i : Fin 25) (G : Group)
    (hG : G∈roster[i.val]!.toList) (u : Fin (M i.val))
    (hu : u.val ∈ localLabels2342 G) :
      ((native_group_support2342 i G hG).erase u)ᶜ.card ≤ 47-M (next i.val) := by
  classical
  rw [Finset.card_compl, Fintype.card_fin, Finset.card_erase_of_mem
    ((native_group_support_iff2342 i G hG u).mpr hu)]
  have hsize : (native_group_support2342 i G hG).card = G.coords.size := by
    simp [native_group_support2342]
  rw [hsize]
  have hg := (group_legal i _ (Array.mem_toList_iff.mp hG)).1.2.2.2.1
  have hn : 47 ≤ M i.val + M (next i.val) := by
    have hn' := (cyclic_dimensions i).2.2.1
    unfold d at hn'
    omega
  unfold d at hg
  omega

theorem native_actual_group_kernel2342 (i : Fin 25) (u : Fin (M i.val)) {w : Nat}
    (F : Matrix (Fin (47-M (next i.val))) (Fin (M i.val)) ℂ)
    (N : Matrix (Fin (M i.val)) (Fin w) ℂ)
    (hF : ∀ e : Fin (47-M (next i.val)) ↪ Fin (M i.val),
      Function.Injective (F.submatrix id e).mulVec)
    (hN : Function.Injective N.mulVec) (hker : ∀ x, F.mulVec (N.mulVec x)=0) :
    LinearIndependent ℂ (fun j (a : {v : Fin (M i.val) // nativeGroup2342 i v = nativeGroup2342 i u ∧ v≠u}) =>
      N a.val j) := by
  let G := rosterGroup2342 i u
  have hG : G∈roster[i.val]!.toList := (rosterGroup_spec2342 i u).1
  let S := (native_group_support2342 i G hG).erase u
  have hc : Sᶜ.card ≤ 47-M (next i.val) :=
    native_group_coefficient_capacity2342 i G hG u (rosterGroup_spec2342 i u).2
  have hkm : 47-M (next i.val) ≤ M i.val := by
    have h := (cyclic_dimensions i).2.2.1
    unfold d at h
    omega
  have hS := native_truncated_kernel_independent hkm F hF S hc N hN hker
  have hiff (v : Fin (M i.val)) :
      v ∈ S ↔ nativeGroup2342 i v = nativeGroup2342 i u ∧ v≠u := by
    simp [S,G,Finset.mem_erase,native_group_support_iff2342,native_group_iff2342,and_comm]
  let e : {v : Fin (M i.val) // nativeGroup2342 i v = nativeGroup2342 i u ∧ v≠u} ≃ S :=
    Equiv.subtypeEquivRight fun v => (hiff v).symm
  exact hS.map' (LinearEquiv.funCongrLeft ℂ ℂ e).toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ e).injective

#print axioms native_actual_group_kernel2342
end RectangularH3.G29OneTarget
