import LowerOddShape0143
import ThirdPurePlanOfGroupedNext

namespace RectangularH3.EarlyTransport46.LowerOdd0143
open scoped BigOperators

def M (h m : ℕ) (i : G h) : ℕ := m+U i
def chunk {h : ℕ} (m : ℕ) (hh : 3≤h) (g : G h) : ℕ :=
  if g=Ione h hh then m+1-(h-1)*(h-1) else if g.val%2=1 then h-1 else 0
def alloc {h : ℕ} (m : ℕ) (hh : 3≤h) (i g : G h) : ℕ :=
  if i=Iend h then chunk m hh g else if g=rho h i then M h m i else 0
def Q {h : ℕ} (m : ℕ) (hh : 3≤h) (j : Fin 2) (g : G h) : ℕ :=
  ∑ i : {i : G h // D i=j}, alloc m hh i.val g

theorem chunk_sum {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) :
    (∑ g, chunk m hh g)=m+1 := by
  classical
  have hform (g : G h) : chunk m hh g=(if g=Ione h hh then m+1-(h-1)*(h-1) else 0)+
      (if g.val≠1 ∧ g.val%2=1 then h-1 else 0) := by
    by_cases hg : g=Ione h hh
    · subst g
      simp [chunk,Ione]
    · have hval : g.val≠1 := fun eq => hg (Fin.ext eq)
      simp [chunk,hg,hval]
  simp_rw [hform]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hRest : (∑ g : G h, if g.val≠1 ∧ g.val%2=1 then h-1 else 0) = (h-1)*(h-1) := by
    calc
      _ = ∑ _ : {g : G h // g.val≠1 ∧ g.val%2=1}, (h-1) := by
        rw [←Finset.subtype_univ (fun g : G h => g.val≠1 ∧ g.val%2=1),
          Finset.sum_subtype_eq_sum_filter (fun _ : G h => h-1),Finset.sum_filter]
      _ = ∑ _ : Fin (h-1), (h-1) := Fintype.sum_equiv (oddRestEquiv h).symm (fun _ => h-1) (fun _ => h-1) (fun _=>rfl)
      _ = _ := by simp
  rw [hRest]
  have hle : (h-1)*(h-1)≤h*(h-1) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem alloc_row {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) (i : G h) :
    (∑ g, alloc m hh i g)=M h m i := by
  classical
  by_cases hi : i=Iend h
  · subst i
    unfold alloc
    simp only [if_true]
    rw [chunk_sum hh hm]
    simp [M,U,Iend]
  · unfold alloc
    simp only [hi,if_false,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem D_one {h : ℕ} (i : G h) : D i=1 ↔ i=Iend h := by
  unfold D
  split_ifs <;> simp_all

theorem D_zero {h : ℕ} (i : G h) : D i=0 ↔ i≠Iend h := by
  unfold D
  split_ifs <;> simp_all

theorem q_one {h m : ℕ} (hh : 3≤h) (g : G h) : Q m hh 1 g=chunk m hh g := by
  classical
  unfold Q
  let T := {i : G h // D i=1}
  let r : T := ⟨Iend h, (D_one _).2 rfl⟩
  rw [Finset.sum_eq_single r]
  · simp [alloc,r]
  · intro i _ hi
    exact False.elim (hi (Subtype.ext ((D_one _).1 i.property)))
  · intro hf
    exact False.elim (hf (Finset.mem_univ _))

theorem q_zero {h m : ℕ} (hh : 3≤h) (g : G h) :
    Q m hh 0 g=if (rho h).symm g=Iend h then 0 else M h m ((rho h).symm g) := by
  classical
  unfold Q
  let T := {i : G h // D i=0}
  let u := (rho h).symm g
  have hu (i : G h) : g=rho h i ↔ i=u := by
    constructor
    · intro e
      change i=(rho h).symm g
      rw [e,Equiv.symm_apply_apply]
    · intro e
      rw [e]
      exact (Equiv.apply_symm_apply _ _).symm
  by_cases hU : u=Iend h
  · rw [if_pos hU]
    apply Finset.sum_eq_zero
    intro i _
    have hn : i.val≠Iend h := (D_zero _).1 i.property
    have hv : g≠rho h i.val := fun he => hn ((hu _).1 he |>.trans hU)
    simp [alloc,hn,hv]
  · rw [if_neg hU,Finset.sum_eq_single (⟨u,(D_zero _).2 hU⟩ : T)]
    · simp [alloc,hU,u]
    · intro i _ hi
      have hn : i.val≠Iend h := (D_zero _).1 i.property
      have hv : g≠rho h i.val := fun he => hi (Subtype.ext ((hu _).1 he))
      simp [alloc,hn,hv]
    · intro hf
      exact False.elim (hf (Finset.mem_univ _))

theorem chunk_bounds {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) (g : G h) :
    chunk m hh g≤m+1 ∧
      (g.val%2=1 → h-1≤chunk m hh g) ∧
      (g.val%2=0 → chunk m hh g=0) := by
  have he : h*(h-1)=(h-1)*(h-1)+(h-1) := by
    calc
      _ = ((h-1)+1)*(h-1) := by rw [show h-1+1=h by omega]
      _ = _ := by simp [Nat.add_mul]
  unfold chunk
  by_cases hg : g=Ione h hh
  · subst g
    simp only [if_true, Ione, Nat.reduceMod, one_ne_zero, false_implies, and_true, true_implies]
    omega
  · rw [if_neg hg]
    split_ifs with hp <;> omega

theorem alloc_chunks {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) (hM : 2≤m)
    (i g : G h) : alloc m hh i g=0 ∨ (D i).val+1≤alloc m hh i g := by
  classical
  by_cases hi : i=Iend h
  · subst i
    rw [show D (Iend h)=1 by exact (D_one _).2 rfl]
    change alloc m hh (Iend h) g=0 ∨ 2≤alloc m hh (Iend h) g
    rw [show alloc m hh (Iend h) g=chunk m hh g by simp [alloc]]
    have hb := chunk_bounds hh hm g
    by_cases he : g.val%2=1
    · exact Or.inr (by have := hb.2.1 he; omega)
    · exact Or.inl (hb.2.2 (by omega))
  · have hD := (D_zero _).2 hi
    simp only [alloc,hi,if_false,hD]
    split_ifs
    · exact Or.inr (by dsimp [M]; omega)
    · exact Or.inl rfl

theorem alloc_legal {h m : ℕ} (hh : 3≤h) (hm : h*(h-1)≤m+1) (i g : G h)
    (hp : 0<alloc m hh i g) : i≠g ∧ finRotate (A h) i≠g := by
  by_cases hi : i=Iend h
  · subst i
    simp only [alloc,if_true] at hp
    have hab := chunk_bounds hh hm g
    have ho : g.val%2≠0 := fun he => by rw [hab.2.2 he] at hp; omega
    constructor
    · intro he
      exact ho (by rw [←he]; simp [Iend])
    · intro he
      rw [next_end hh] at he
      exact ho (by rw [←he]; rfl)
  · simp only [alloc,hi,if_false] at hp
    by_cases hg : g=rho h i
    · rw [hg]
      exact rho_legal hh i
    · rw [if_neg hg] at hp
      omega

#print axioms alloc_row
#print axioms q_zero
#print axioms q_one
#print axioms alloc_chunks
#print axioms alloc_legal
end RectangularH3.EarlyTransport46.LowerOdd0143
