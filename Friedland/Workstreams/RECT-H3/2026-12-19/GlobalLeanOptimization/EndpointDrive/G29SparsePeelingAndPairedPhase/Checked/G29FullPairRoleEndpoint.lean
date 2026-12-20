import G29FullPairRoleRead
namespace RectangularH3.External.G29.FullPairRoles
open RectangularH3.Packet FullPair1011
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem slab0 (s : Fin 2) : slab 0 s=axisOfSide s := by
  apply Fin.ext
  change 10+0+s.val=s.val+10
  omega

theorem slabBack_read (b : Fin 32) (s : Fin 2) :
    slabBack b (slabEquiv b s)=slabEquiv 0 s := by
  change slabEquiv 0 ((slabEquiv b).symm (slabEquiv b s)) = slabEquiv 0 s
  rw [Equiv.symm_apply_apply]

theorem move_axis (b : Fin 32) (s : Fin 2) :
    transportZ b (axis (axisOfSide s)) = axis (slab b s) := by
  funext k
  unfold transportZ
  by_cases h : classify k=group b
  · rw [dif_pos h]
    have he : axisOfSide s = (slabBack b ⟨k,h⟩).val ↔ slab b s=k := by
      constructor
      · intro hv
        have hh : slabBack b (slabEquiv b s) = slabBack b ⟨k,h⟩ := by
          apply Subtype.ext
          rw [slabBack_read]
          change slab 0 s = _
          rw [slab0,hv]
        exact congrArg Subtype.val ((slabBack b).injective hh)
      · intro hv
        have hh : slabEquiv b s=⟨k,h⟩ := Subtype.ext hv
        rw [← hh,slabBack_read]
        exact (slab0 s).symm
    simp [axis,he]
  · rw [dif_neg h]
    have hn : slab b s ≠ k := fun he => h (he ▸ slab_group b s)
    simp [axis,hn]

theorem transportZ_add (b : Fin 32) (u v : Coords 75) :
    transportZ b (u+v)=transportZ b u+transportZ b v := by
  funext k
  by_cases h : classify k=group b <;> simp [transportZ,h]

theorem move_role (b : Fin 32) {n : Nat} (i : Fin 26) (h : n=i.val) :
    relabel b (labOf ⟨n%608,Nat.mod_lt _ (by decide)⟩) = firstRole b i := by
  have he : (⟨n%608,Nat.mod_lt _ (by decide)⟩ : Fin 608)=Fin.castAdd 582 i := by
    apply Fin.ext
    change n%608=i.val
    have := i.isLt
    rw [h,Nat.mod_eq_of_lt (by omega)]
  rw [he,relabel_first]

theorem move_ordinary_allowed (b : Fin 32) (P : ListOf 608 75)
    (hStar : ∀ s, P (firstRole b (centerRole s))=axis (slab b s))
    (s : Fin 2) (j : Fin 607) :
    WideBlockAllowed owner P exp01 (movedRows b (relabel b) (.inl (.inl (s,j)))) := by
  let l := (ordinaryRead s j).1
  let r := (ordinaryRead s j).2.1
  let i := relabel b (labOf ⟨l%608,Nat.mod_lt _ (by decide)⟩)
  let k := relabel b (labOf ⟨r%608,Nat.mod_lt _ (by decide)⟩)
  change WideBlockAllowed owner P exp01 ((.inl i,.inl k),transportZ b (axis (axisOfSide s)))
  rw [move_axis]
  have hv := read_ordRoleCase s j
  change l=r ∨ (∃ a : Fin 4,l=(centerRole s).val ∧ r=(leafRole s a).val) ∨
              (∃ a : Fin 4,r=(centerRole s).val ∧ l=(leafRole s a).val) at hv
  rcases hv with he|⟨a,hl,hr⟩|⟨a,hr,hl⟩
  · have he' : i=k := by dsimp [i,k]; rw [he]
    rw [he']
    exact .radial _ _
  · have hi : i=firstRole b (centerRole s) := move_role b _ hl
    have hk : k=firstRole b (leafRole s a) := move_role b _ hr
    rw [hi,hk,← hStar]
    exact .cross _ _ (all_star b s a).1 (Nat.succ_lt_succ (all_star b s a).2)
  · have hi : i=firstRole b (leafRole s a) := move_role b _ hl
    have hk : k=firstRole b (centerRole s) := move_role b _ hr
    rw [hi,hk,← hStar]
    exact .transpose _ _ (all_star b s a).1 (Nat.succ_lt_succ (all_star b s a).2)

theorem move_shared_allowed (b : Fin 32) (P : ListOf 608 75)
    (hShared : P (firstRole b 23)=axis (slab b 0)+axis (slab b 1))
    (s : Fin 2) :
    WideBlockAllowed owner P exp01 (movedRows b (relabel b) (.inl (.inr s))) := by
  have h66 : relabel b 66 = firstRole b 23 := by
    rw [← sharedLabels.1]
    exact relabel_first b 23
  have h67 : relabel b 67 = firstRole b 24 := by
    rw [← sharedLabels.2]
    exact relabel_first b 24
  by_cases hs : s=0
  · subst s
    change WideBlockAllowed owner P exp01
      ((.inl (relabel b 66),.inl (relabel b 67)),transportZ b (axis 10+axis 11))
    rw [h66,h67,transportZ_add,show axis 10 = axis (axisOfSide 0) from rfl,
      show axis 11 = axis (axisOfSide 1) from rfl,move_axis,move_axis,← hShared]
    exact .cross _ _ (all_shared b).1 (Nat.succ_lt_succ (all_shared b).2)
  · change WideBlockAllowed owner P exp01
      ((.inl (relabel b (if s=0 then 66 else 67)),.inl (relabel b (if s=0 then 67 else 66))),
        transportZ b (axis 10+axis 11))
    rw [if_neg hs,if_neg hs,h66,h67,transportZ_add,show axis 10 = axis (axisOfSide 0) from rfl,
      show axis 11 = axis (axisOfSide 1) from rfl,move_axis,move_axis,← hShared]
    exact .transpose _ _ (all_shared b).1 (Nat.succ_lt_succ (all_shared b).2)

theorem relabel_owner (b : Fin 32) (s : Fin 2) (i : Fin 9) :
    owner (relabel b (originalOwnerLabel s i))=slab b s := by
  have h : relabel b (originalOwnerLabel s i) = firstRole b (realizedOwnerRole s i) :=
    relabel_first b (realizedOwnerRole s i)
  rw [h]
  exact all_owner b s i

theorem moved_allowed (b : Fin 32) (P : ListOf 608 75)
    (hStar : ∀ s, P (firstRole b (centerRole s))=axis (slab b s))
    (hShared : P (firstRole b 23)=axis (slab b 0)+axis (slab b 1)) (j : Column) :
    WideBlockAllowed owner P exp01 (movedRows b (relabel b) j) := by
  rcases j with (o|s)|(⟨s,i,u⟩|⟨s,i,v⟩)
  · exact move_ordinary_allowed b P hStar o.1 o.2
  · exact move_shared_allowed b P hShared s
  · change WideBlockAllowed owner P exp01
      ((.inr u,.inl (relabel b (originalOwnerLabel s i))),transportZ b (axis (axisOfSide s)))
    rw [move_axis,← relabel_owner b s i]
    exact .first _ _
  · change WideBlockAllowed owner P exp01
      ((.inl (relabel b (originalOwnerLabel s i)),.inr v),transportZ b (axis (axisOfSide s)))
    rw [move_axis,← relabel_owner b s i]
    exact .second _ _

theorem all_full_full_endpoint (b : Fin 32) (P : ListOf 608 75)
    (hStar : ∀ s, P (firstRole b (centerRole s))=axis (slab b s))
    (hShared : P (firstRole b 23)=axis (slab b 0)+axis (slab b 1)) :
    (∀ j, WideBlockAllowed owner P exp01 (movedRows b (relabel b) j)) ∧
    (∀ j k, classify k ≠ group b → (movedRows b (relabel b) j).2 k = 0) ∧
    ∃ x y, Function.Surjective (wideBlock classify (group b) (movedRows b (relabel b)) x y).mulVec :=
  ⟨moved_allowed b P hStar hShared,movedRows_support b (relabel b),_,_,movedRows_surjective b (relabel b)⟩

#print axioms all_full_full_endpoint
end
end RectangularH3.External.G29.FullPairRoles
