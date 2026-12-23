import EarlyGroupedGate0411

namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

private theorem rot0 : finRotate 4 (0:Fin 4)=1 := by decide
private theorem rot1 : finRotate 4 (1:Fin 4)=2 := by decide
private theorem rot2 : finRotate 4 (2:Fin 4)=3 := by decide
private theorem rot3 : finRotate 4 (3:Fin 4)=0 := by decide
private theorem prev0 : (finRotate 4).symm (0:Fin 4)=3 := by decide
private theorem prev1 : (finRotate 4).symm (1:Fin 4)=0 := by decide
private theorem prev2 : (finRotate 4).symm (2:Fin 4)=1 := by decide
private theorem prev3 : (finRotate 4).symm (3:Fin 4)=2 := by decide

private theorem two_le_sum4 (f : Fin 4→ℕ) {i k : Fin 4} (hne : i≠k) :
    f i+f k≤∑ p,f p := by
  simp only [Fin.sum_univ_four]
  fin_cases i <;> fin_cases k <;> simp at hne ⊢
  all_goals omega

private theorem four_legal_pair_mass0933 (M : Fin 4→ℕ) {i k g : Fin 4}
    (hi : i≠g ∧ finRotate 4 i≠g) (hk : k≠g ∧ finRotate 4 k≠g) (hne : i≠k) :
    (finRotate 4 i=k ∨ finRotate 4 k=i) ∧
    M i+M k+M g+M ((finRotate 4).symm g)=∑ p,M p := by
  fin_cases i <;> fin_cases k <;> fin_cases g <;>
    simp [Fin.sum_univ_four,show (-1:Fin 4)=3 by decide] at hi hk hne ⊢
  all_goals omega

/-- The literal number of paid slots for one class, not a relaxed
continuous capacity. The two reciprocal widths sum to three. -/
theorem s1_short_group_slots_per_width1015 {n : ℕ}
    (M : Fin 4→ℕ) (d : Fin 4→Fin n) (A : Fin 4→Fin 4→ℕ)
    (h : GroupedBudget0411 6 13 15 M d A) (j : Fin n) :
    (Finset.univ.filter (fun i : Fin 4 => d i=j ∧ 0<M i)).card ≤
      ∑ g : Fin 4, (groupedQuota0411 d A j g +
        (13-(M g+M ((finRotate 4).symm g)))-1)/
        (13-(M g+M ((finRotate 4).symm g))) := by
  classical
  obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hS,hK,hX⟩ := h
  let T (g : Fin 4) := 13-(M g+M ((finRotate 4).symm g))
  let Q (g : Fin 4) := groupedQuota0411 d A j g
  let N (g : Fin 4) := (Q g+T g-1)/T g
  let I : Finset (Fin 4) := Finset.univ.filter (fun i => d i=j ∧ 0<M i)
  change I.card ≤ ∑ g,N g
  have hT (g : Fin 4) : 0<T g := by dsimp [T]; exact Nat.sub_pos_of_lt (hct g)
  have hpair (i : Fin 4) : M i+M (finRotate 4 i)=6+(d i).val := by
    have hc := hclass i
    have hm := hM (finRotate 4 i)
    omega
  have hR' := hR
  simp only [Fin.sum_univ_four] at hR'
  have h01 := hpair 0
  have h12 := hpair 1
  have h23 := hpair 2
  have h30 := hpair 3
  rw [rot0] at h01
  rw [rot1] at h12
  rw [rot2] at h23
  rw [rot3] at h30
  have hop02 : (d 0).val+(d 2).val=3 := by omega
  have hop13 : (d 1).val+(d 3).val=3 := by omega
  have hc02 : (if d 0=j∧0<M 0 then 1 else 0)+(if d 2=j∧0<M 2 then 1 else 0)≤2-1 := by
    split_ifs with h0 h2
    · have he := congrArg Fin.val (h0.1.trans h2.1.symm)
      omega
    all_goals omega
  have hc13 : (if d 1=j∧0<M 1 then 1 else 0)+(if d 3=j∧0<M 3 then 1 else 0)≤2-1 := by
    split_ifs with h0 h2
    · have he := congrArg Fin.val (h0.1.trans h2.1.symm)
      omega
    all_goals omega
  have hI2 : I.card≤2 := by
    unfold I
    rw [Finset.card_filter]
    simp only [Fin.sum_univ_four]
    omega
  have hA (i g : Fin 4) (hi : d i=j) : A i g≤Q g := by
    unfold Q groupedQuota0411
    have hh := Finset.single_le_sum (f:=fun k : Fin 4 => if d k=j then A k g else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa [hi] using hh
  have hQN (g : Fin 4) : Q g≤N g*T g := by
    have hh : (Q g+T g-1)/T g<N g+1 := by dsimp [N]; omega
    have hh' := (Nat.div_lt_iff_lt_mul (hT g)).mp hh
    rw [Nat.add_mul] at hh'
    omega
  have hpos (i g : Fin 4) (hi : d i=j) (ha : 0<A i g) : 0<N g := by
    have hh := hA i g hi
    have hq := hQN g
    by_contra! hz
    have hn : N g=0 := by omega
    rw [hn,zero_mul] at hq
    omega
  have hMem (i : Fin 4) (hi : i∈I) : d i=j ∧ 0<M i := by
    simpa [I] using hi
  have hExists (i : Fin 4) (hi : i∈I) : ∃ g,0<A i g := by
    by_contra! hn
    have hz (g : Fin 4) : A i g=0 := by have hh := hn g; omega
    have hh := hrow i
    simp [hz] at hh
    have hm := (hMem i hi).2
    omega
  by_contra! hbad
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<I.card by omega)
  obtain ⟨g,hg⟩ := hExists i hi
  have hgpos := hpos i g (hMem i hi).1 hg
  have hNg := Finset.single_le_sum (f:=N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  have hTot : (∑ p,N p)=1 := by omega
  obtain ⟨i,hi,k,hk,hne⟩ := Finset.one_lt_card.mp (show 1<I.card by omega)
  have hOne (i : Fin 4) (hi : i∈I) (p : Fin 4) (hp : p≠g) : A i p=0 := by
    by_contra! hApos
    have hNp := hpos i p (hMem i hi).1 (by omega)
    have hh := two_le_sum4 N hp
    omega
  have hAll (i : Fin 4) (hi : i∈I) : A i g=M i := by
    rw [←hrow i]
    symm
    apply Finset.sum_eq_single g
    · intro p _ hp
      exact hOne i hi p hp
    · simp
  have hiAll := hAll i hi
  have hkAll := hAll k hk
  have hiL := hlegal i g (by rw [hiAll]; exact (hMem i hi).2)
  have hkL := hlegal k g (by rw [hkAll]; exact (hMem k hk).2)
  obtain ⟨hadj,hTotal⟩ := four_legal_pair_mass0933 M hiL hkL hne
  rw [hR] at hTotal
  have hMass : M i+M k=6+j.val := by
    rcases hadj with h'|h'
    · have hh := hpair i
      rw [h',(hMem i hi).1] at hh
      exact hh
    · have hh := hpair k
      rw [h',(hMem k hk).1] at hh
      omega
  have hTg : T g+2=M i+M k := by dsimp [T]; omega
  have hQA : A i g+A k g≤Q g := by
    simpa [Q,groupedQuota0411,(hMem i hi).1,(hMem k hk).1] using
      two_le_sum4 (fun p => if d p=j then A p g else 0) hne
  have hg1 : N g=1 := by omega
  have hq := hQN g
  rw [hg1,one_mul] at hq
  omega

#print axioms s1_short_group_slots_per_width1015
end RectangularH3.Backwards107
