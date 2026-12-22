import X2OrdinaryFullFree0245
namespace RectangularH3.X2
open Module RectangularH3.X1
open scoped BigOperators
variable {K G I J S : Type*} [Field K] [Fintype S]
variable {B Q T W WP WC : G→Type*}
/-- The literal selected basic injection produces precisely a K-set on
one owner, not a new choice of marks. Free-third saturation is supplied
on the original roster from its actual projected second frame. -/
theorem x2_selected_basic_roster0411
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (u : G) (pick : S↪B u)
    (roster : Finset (rawBasic0134 (B:=B)))
    (hPick : ∀ l : S,(⟨u,pick l⟩ : rawBasic0134 (B:=B))∈roster)
    (hY : Function.Surjective (Fintype.linearCombination K
      (fun l : S => (A.donor u).y (.inl (pick l))))) :
    ∃ s : Finset (rawBasic0134 (B:=B)),s⊆roster ∧
      (∀ l∈s,l.1=u) ∧ s.card=Fintype.card S ∧
      Function.Surjective (Fintype.linearCombination K (fun l : s => A.freeBasicY l)) := by
  classical
  let i : S ↪ rawBasic0134 (B:=B) := ⟨fun l=>⟨u,pick l⟩,fun l r h=>pick.injective
    ((eq_of_heq (Sigma.mk.inj_iff.mp h).2))⟩
  let s := Finset.univ.map i
  let e : S≃s := Equiv.ofBijective
    (fun l=>⟨i l,Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun l r h=>i.injective (congrArg Subtype.val h),fun x=>by
      obtain ⟨l,_,hl⟩ := Finset.mem_map.mp x.property
      exact ⟨l,Subtype.ext hl⟩⟩
  refine ⟨s,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hx
    exact hPick l
  · intro x hx
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hx
    rfl
  · simp [s,Finset.card_map]
  · intro y
    obtain ⟨c,hc⟩ := hY y
    refine ⟨c ∘ e.symm,?_⟩
    rw [Fintype.linearCombination_apply] at hc ⊢
    rw [← hc,← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro l _
    rw [Function.comp_apply,e.symm_apply_apply]
    rfl
#print axioms x2_selected_basic_roster0411
end RectangularH3.X2
