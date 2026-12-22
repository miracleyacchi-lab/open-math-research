import M3FiniteCheck0534
namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat

def packetMass0615 (W : Fin 7→ℕ) (ρ : Fin 7→Fin 7) (g : Fin 7) : ℕ :=
  ∑ i, if ρ i=g then W i else 0

theorem two_caps_bound0615 (N W : Fin 7→ℕ) (ρ : Fin 7→Fin 7)
    (p q : Fin 7) (C : ℕ) (hpq : p≠q) (hN : ∀ g,g≠p→g≠q→N g≤C) :
    (∑ g,min (N g) (packetMass0615 W ρ g))≤
      min (N p) (packetMass0615 W ρ p)+min (N q) (packetMass0615 W ρ q)+
        ∑ i,if ρ i≠p ∧ ρ i≠q ∧ 0<W i then C else 0 := by
  classical
  let U (g : Fin 7) := min (N g) (packetMass0615 W ρ g)
  let B (g : Fin 7) := ∑ i : Fin 7,if ρ i=g ∧ g≠p ∧ g≠q ∧ 0<W i then C else 0
  have hlocal (g : Fin 7) (hgp : g≠p) (hgq : g≠q) : U g≤B g := by
    by_cases hm : packetMass0615 W ρ g=0
    · simp [U,hm]
    have hex : ∃ i : Fin 7, 0<(if ρ i=g then W i else 0) := by
      by_contra! hn
      have hz (i : Fin 7) : (if ρ i=g then W i else 0)=0 := Nat.eq_zero_of_le_zero (hn i)
      apply hm
      exact Finset.sum_eq_zero (fun i _=>hz i)
    obtain ⟨i,hi⟩:=hex
    have he : ρ i=g := by by_contra! hne; simp [hne] at hi
    have hw : 0<W i := by simpa [he] using hi
    calc
      U g ≤ N g := min_le_left _ _
      _ ≤ C := hN g hgp hgq
      _ ≤ B g := by
        have hh := Finset.single_le_sum
          (f:=fun i : Fin 7=>if ρ i=g ∧ g≠p ∧ g≠q ∧ 0<W i then C else 0)
          (fun i _=>Nat.zero_le _) (Finset.mem_univ i)
        simpa [he,hgp,hgq,hw,B] using hh
  have hpt (g : Fin 7) : U g≤(if g=p then U p else 0)+(if g=q then U q else 0)+B g := by
    by_cases hp : g=p
    · subst g
      simp [hpq]
    by_cases hq : g=q
    · subst g
      simp [Ne.symm hpq]
    · simpa [hp,hq] using hlocal g hp hq
  have hB : (∑ g : Fin 7,B g)=
      ∑ i : Fin 7,if ρ i≠p ∧ ρ i≠q ∧ 0<W i then C else 0 := by
    unfold B
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (ρ i)]
    · simp
    · intro g _ hne
      have h : ρ i≠g := Ne.symm hne
      simp [h]
    · simp
  change (∑ g,U g)≤_
  calc
    _ ≤ ∑ g : Fin 7,((if g=p then U p else 0)+(if g=q then U q else 0)+B g) :=
      Finset.sum_le_sum (fun g _=>hpt g)
    _ = U p+U q+(∑ g : Fin 7,B g) := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    _ = _ := by rw [hB]

#print axioms two_caps_bound0615
end RectangularH3.Backwards107.M3Check0534
