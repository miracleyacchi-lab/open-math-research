import EarlyGroupedGate0411
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

theorem band91_sum_defect11_0411 {M : Fin 13→ℕ} (hm : ∀ i,M i≤11)
    (hR : (∑ i,M i)=134) : (∑ i, (11-M i))=9 := by
  have h : (∑ i : Fin 13, ((11-M i)+M i)) = (∑ _i : Fin 13,11) := by
    apply Finset.sum_congr rfl
    intro i _
    have hh:=hm i
    omega
  rw [Finset.sum_add_distrib,hR] at h
  norm_num at h
  omega

theorem band91_adjacent_le_one0411 (s : Fin 13→ℕ)
    (hs : (∑ i,s i)=9) : ∃ i, s i+s (finRotate 13 i)≤1 := by
  by_contra! h
  have hb : (∑ _i : Fin 13,2) ≤ ∑ i, (s i+s (finRotate 13 i)) :=
    Finset.sum_le_sum (fun i _=>by have hh:=h i;omega)
  rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate 13) s, hs] at hb
  norm_num at hb

def band91BadPair0411 (s : Fin 13→ℕ) (i : Fin 13) : ℕ :=
  if s i=0 ∧ s (finRotate 13 i)=0 then 0 else 1

theorem band91_bad_pair_count0411 (s : Fin 13→ℕ)
    (hs : (∑ i,s i)=9) (g : Fin 13) :
    (∑ i, band91BadPair0411 s i) + 2*s g ≤ 20 := by
  let b : Fin 13→ℕ := fun i => if s i=0 then 0 else 1
  have hp (i : Fin 13) : b i+(if i=g then s g else 0) ≤ s i+(if i=g then 1 else 0) := by
    by_cases hi : i=g
    · subst i
      by_cases hz : s g=0
      · simp [b,hz]
      · simp [b,hz]
        omega
    · by_cases hz : s i=0
      · simp [b,hi,hz]
      · simp [b,hi,hz];omega
  have hs1 := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hp i)
  have hs2 : (∑ i,b i)+s g≤10 := by
    simpa [Finset.sum_add_distrib,hs] using hs1
  have hpair (i : Fin 13) : band91BadPair0411 s i≤b i+b (finRotate 13 i) := by
    by_cases hi : s i=0 <;> simp [band91BadPair0411,b,hi]
  have hb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpair i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp (finRotate 13) b] at hb
  omega

theorem band91_adjacent_zero_of_heavy0411 (s : Fin 13→ℕ)
    (hs : (∑ i,s i)=9) {g : Fin 13} (hg : 7≤s g) :
    ∃ i, s i=0 ∧ s (finRotate 13 i)=0 := by
  have hcount:=band91_bad_pair_count0411 s hs g
  by_contra! h
  have hb (i : Fin 13) : band91BadPair0411 s i=1 := by
    unfold band91BadPair0411
    exact if_neg (by intro hh;exact h i hh.1 hh.2)
  simp only [hb] at hcount
  norm_num at hcount
  omega

#print axioms band91_sum_defect11_0411
#print axioms band91_adjacent_le_one0411
#print axioms band91_bad_pair_count0411
#print axioms band91_adjacent_zero_of_heavy0411
end RectangularH3.Backwards107
