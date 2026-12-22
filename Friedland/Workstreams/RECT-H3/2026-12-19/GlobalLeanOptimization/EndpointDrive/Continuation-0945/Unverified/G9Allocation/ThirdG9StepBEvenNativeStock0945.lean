import ThirdG9StepBSpecialMass0945
import ThirdG9StepBFullStock0945

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

theorem g9_mem_donor_union_iff0945 {J : Type*} [DecidableEq J]
    (j : J) (bs : List (Finset J)) :
    j∈g9DonorUnion0922 bs ↔ ∃ B∈bs,j∈B := by
  induction bs with
  | nil => simp
  | cons B bs ih =>
    simp only [g9_donor_union_cons0922,Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (h|⟨S,hs,h⟩)
      · exact ⟨B,Or.inl rfl,h⟩
      · exact ⟨S,Or.inr hs,h⟩
    · rintro ⟨S,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨S,hs,h⟩

/-- The actual Step B ordinary stock, with the only exceptional donor
moved to carry and no other indices or weights changed. The special stock
is retained and included exactly once at the start. -/
theorem g9_even_native_stock0945 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 3≤t) (hs : 0<s) (hst : s≤t)
    (k : Fin v → ℕ) (hk : ∀ d, k d<t)
    (exc : Option (Fin v)) (hExc : ∀ d, exc≠some d → k d=0 ∨ 3≤k d) :
    let wt := g9NativeTwoSizeWeight0945 hR hc
    let T := t*(t-1)/2
    let B := fun d => g9NativeDonorStock0922 hR (by omega) d (k d)
    let S := g9NativeSpecialStock0945 hR
    let carry := exc.elim ∅ B
    let bs := S :: ((List.finRange v).map (fun d => if exc=some d then ∅ else B d))
    let all := (List.finRange v).map B
    bs.Pairwise Disjoint ∧
    (∀ b∈bs, G9CompleteStarSums0857 wt b) ∧
    (∀ b∈bs, ∑ j∈b, wt j≤T) ∧
    (∑ j∈carry,wt j)≤T ∧
    Disjoint carry (g9DonorUnion0922 bs) ∧
    carry∪g9DonorUnion0922 bs = S∪g9DonorUnion0922 all ∧
    (∑ j∈carry∪g9DonorUnion0922 bs,wt j)+(∑ d,k d)=v*T+s*(s-1)/2 ∧
    (∀ j∈carry∪g9DonorUnion0922 bs, u≤(g9NativePhysicalOwners0331 hR hc j).val) := by
  classical
  dsimp only
  let ht0 : 0<t := by omega
  let wt := g9NativeTwoSizeWeight0945 hR hc
  let T := t*(t-1)/2
  let B (d : Fin v) := g9NativeDonorStock0922 hR ht0 d (k d)
  let S := g9NativeSpecialStock0945 hR
  let C (d : Fin v) := if exc=some d then ∅ else B d
  let carry := exc.elim ∅ B
  let bs := S :: ((List.finRange v).map C)
  let all := (List.finRange v).map B
  have hDis (d e : Fin v) (hne : d≠e) : Disjoint (B d) (B e) :=
    g9_native_stock_disjoint0922 hR hc ht0 d e hne (k d) (k e)
  have hCS (d : Fin v) : C d ⊆ B d := by
    dsimp [C]
    split <;> simp
  have hSB (d : Fin v) : Disjoint S (B d) := by
    apply Finset.disjoint_left.mpr
    intro j hj hb
    have h1 := (g9_native_special_stock_mem0945 hR hc j).mp hj
    have h2 := g9_native_stock_owner0945 hR hc ht0 d (k d) j hb
    have he := congrArg Fin.val (h2.symm.trans h1.1)
    change u+1+d.val=u at he
    omega
  have hMust (d : Fin v) : (∑ j∈B d,wt j)+k d=T :=
    g9_native_stock_two_size_exact_mass0945 hR hc ht0 d _ (hk d)
  have hS := g9_native_special_stock_mass_complete0945 hR hc hs
  have hList : ((List.finRange v).map C).Pairwise Disjoint := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange v).imp fun {_ _} h =>
      (hDis _ _ (Fin.ne_of_lt h)).mono (hCS _) (hCS _)
  have hPair : bs.Pairwise Disjoint := by
    rw [show bs=S::((List.finRange v).map C) from rfl,List.pairwise_cons]
    refine ⟨?_,hList⟩
    intro b hb
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
    exact (hSB d).mono_right (hCS d)
  have hFull : ∀ b∈bs, G9CompleteStarSums0857 wt b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hS.2
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
      by_cases he : exc=some d
      · rw [show C d=∅ from if_pos he]
        intro n hn
        have : n=0 := by simpa using hn
        subst n
        exact ⟨∅,by simp,by simp⟩
      · rw [show C d=B d from if_neg he]
        exact g9_native_nonexceptional_complete0945 hR hc ht d _ (hExc d he)
  have hCap : ∀ b∈bs, ∑ j∈b,wt j≤T := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · change (∑ j∈S,wt j)≤t*(t-1)/2
      rw [hS.1]
      exact Nat.div_le_div_right (Nat.mul_le_mul hst (by omega))
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
      exact (Finset.sum_le_sum_of_subset (f:=wt) (hCS d)).trans (by have := hMust d; omega)
  have hCarry : (∑ j∈carry,wt j)≤T := by
    cases hx : exc with
    | none => simp [carry,hx]
    | some d =>
      rw [show carry=B d by simp [carry,hx]]
      have hm := hMust d
      omega
  have hDisC : Disjoint carry (g9DonorUnion0922 bs) := by
    cases hx : exc with
    | none => simp [carry,hx]
    | some e =>
      rw [show carry=B e by simp [carry,hx]]
      apply Finset.disjoint_left.mpr
      intro j hj hb
      obtain ⟨b,hb,hm⟩ := (g9_mem_donor_union_iff0945 j bs).mp hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Finset.disjoint_left.mp (hSB e) hm hj
      · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
        by_cases he : e=d
        · subst d
          have hz : C e=∅ := if_pos hx
          exact Finset.notMem_empty j (hz ▸ hm)
        · exact Finset.disjoint_left.mp (hDis e d he) hj (hCS _ hm)
  have hU : carry∪g9DonorUnion0922 bs=S∪g9DonorUnion0922 all := by
    ext j
    simp only [Finset.mem_union,g9_mem_donor_union_iff0945]
    constructor
    · rintro (h|⟨b,hb,hm⟩)
      · cases hx : exc with
        | none => simp [carry,hx] at h
        | some e =>
          right
          exact ⟨B e,List.mem_map.mpr ⟨e,by simp,rfl⟩,by simpa [carry,hx] using h⟩
      · rcases List.mem_cons.mp hb with rfl|hb
        · exact Or.inl hm
        · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
          exact Or.inr ⟨B d,List.mem_map.mpr ⟨d,by simp,rfl⟩,hCS _ hm⟩
    · rintro (h|⟨b,hb,hm⟩)
      · exact Or.inr ⟨S,by simp [bs],h⟩
      · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
        by_cases he : exc=some d
        · exact Or.inl (by simpa [carry,he] using hm)
        · exact Or.inr ⟨C d,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,by simp,rfl⟩),
            by simpa [C,he] using hm⟩
  refine ⟨hPair,hFull,hCap,hCarry,hDisC,hU,?_,?_⟩
  · rw [hU,Finset.sum_union (Finset.disjoint_left.mpr ?_),hS.1]
    · have hPairAll : all.Pairwise Disjoint := by
        rw [show all=(List.finRange v).map B from rfl,List.pairwise_map]
        exact (List.pairwise_lt_finRange v).imp fun {_ _} h => hDis _ _ (Fin.ne_of_lt h)
      rw [g9_donor_union_sum_eq_of_disjoint0922 wt all hPairAll]
      have hm : (all.map (fun b => ∑ j∈b,wt j)).sum = ∑ d : Fin v,∑ j∈B d,wt j := by
        simp only [all,List.map_map]
        rw [←List.sum_toFinset _ (List.nodup_finRange v),List.toFinset_finRange]
        rfl
      rw [hm,Nat.add_assoc,←Finset.sum_add_distrib]
      simp_rw [hMust]
      simp [T,Nat.add_comm]
    · intro j hj hk'
      obtain ⟨b,hb,hm⟩ := (g9_mem_donor_union_iff0945 j all).mp hk'
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
      exact Finset.disjoint_left.mp (hSB d) hj hm
  · intro j hj
    rw [hU] at hj
    rcases Finset.mem_union.mp hj with h|h
    · have h' := (g9_native_special_stock_mem0945 hR hc j).mp h
      rw [h'.1]
      exact Nat.le_refl _
    · obtain ⟨b,hb,hm⟩ := (g9_mem_donor_union_iff0945 j all).mp h
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
      rw [g9_native_stock_owner0945 hR hc ht0 d (k d) j hm]
      change u≤u+1+d.val
      omega

end
end RectangularH3.ThirdG9
