import GroupedBalance0411
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

private theorem rot5 (g : Fin 5) : finRotate 5 g=(![1,2,3,4,0] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel
private theorem prev5 (g : Fin 5) : (finRotate 5).symm g=(![4,0,1,2,3] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel

/-- All actual grouped deliveries at the exceptional even gap-four rank
are forced to use two unit-width sources and a fixed total weighted mass.
No finite claim about the geometric rank is involved. -/
theorem five_gap_four_grouped_mass0711 {m n : ℕ} (_hm : 4≤m)
    (M : Fin 5→ℕ) (d : Fin 5→Fin n) (A : Fin 5→Fin 5→ℕ)
    (h : GroupedBudget0411 (2*m) (2*m+4) (5*m+1) M d A) :
    (∀ i : Fin 5,(d i).val≤1) ∧ (∑ i : Fin 5,(d i).val)=2 ∧
    (∀ i,M i+M (finRotate 5 i)=2*m+(d i).val) ∧
    (∑ g : Fin 5, ((2*m-M g)*(2*m+4-(M g+M ((finRotate 5).symm g)))-
      (5*m+1-M g-M ((finRotate 5).symm g))))≤(∑ i : Fin 5,(d i).val*M i) := by
  obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hsize2,hK,hX⟩ := h
  have hd (i : Fin 5) : M i+M (finRotate 5 i)=2*m+(d i).val := by
    have h := hclass i
    have hb := hM (finRotate 5 i)
    omega
  have hdsum : (∑ i : Fin 5,(d i).val)=2 := by
    have htotal := congrArg (fun f : Fin 5→ℕ => ∑ i,f i) (funext hd)
    change (∑ i : Fin 5,(M i+M (finRotate 5 i)))=∑ i : Fin 5,(2*m+(d i).val) at htotal
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at htotal
    rw [Equiv.sum_comp (finRotate 5) M,hR] at htotal
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
    omega
  have hdpos (i : Fin 5) : 0<(d i).val → 0<M i := by
    intro hi
    have hd' := hd i
    have hb := hM (finRotate 5 i)
    omega
  have hwidth (i : Fin 5) : (d i).val≤1 := by
    by_contra! hi
    have hp := hdpos i (by omega)
    have hg : ∃ g,0<A i g := by
      by_contra! hn
      have hz : ∀ g,A i g=0 := fun g => by have hh := hn g;omega
      have hh := hrow i
      simp only [hz,Finset.sum_const_zero] at hh
      omega
    obtain ⟨g,hg⟩ := hg
    have hq : 0<groupedQuota0411 d A (d i) g := by
      unfold groupedQuota0411
      have hs : (if d i=d i then A i g else 0)≤∑ j : Fin 5,if d j=d i then A j g else 0 :=
        Finset.single_le_sum (f := fun j : Fin 5 => if d j=d i then A j g else 0) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      rw [if_pos rfl] at hs
      exact hg.trans_le hs
    have hs := hsize2 g (d i) hq
    have hf := hfull g
    omega
  refine ⟨hwidth,hdsum,hd,?_⟩
  have hN (g : Fin 5) : (2*m-M g)*(2*m+4-(M g+M ((finRotate 5).symm g)))-
      (5*m+1-M g-M ((finRotate 5).symm g))≤
      ∑ j : Fin n,j.val*groupedQuota0411 d A j g := by
    have hh := hX g
    dsimp at hh
    omega
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun g (_ : g∈(Finset.univ:Finset (Fin 5)))=>hN g)
  rw [grouped_weight_total0411 M d A hrow] at hsum
  exact hsum

#print axioms five_gap_four_grouped_mass0711
end RectangularH3.Backwards107
