import M3TwoCaps0615
namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat

private def v0 : Fin 7→ℕ := wordVector0615 [2,1,1,2,1,1,1]

private theorem unsplit0 : unsplit v0 := by decide +kernel
private theorem capOther0 : ∀ g : Fin 7,g≠2→g≠0→need (owner v0) g≤6 := by decide +kernel
private theorem needSum0 : (∑ g,need (owner v0) g)=37 := by decide +kernel
private theorem lowSum0 : lowTotal (owner v0) v0=20 := by decide +kernel

private theorem mass0 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v0) v0 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 3=g then 10 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤1 ∧ ρ 1=g then 5 else 0)+((if 2≤1 ∧ ρ 2=g then 3 else 0)+((if 2≤2 ∧ ρ 3=g then 10 else 0)+((if 2≤1 ∧ ρ 4=g then 4 else 0)+((if 2≤1 ∧ ρ 5=g then 4 else 0)+((if 2≤1 ∧ ρ 6=g then 4 else 0)))))))=_
  simp

private theorem outside0 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠2 ∧ ρ i≠0 ∧ 0<(if 2≤v0 i then v0 i*owner v0 i else 0) then 6 else 0) =
      (if ρ 0≠2 ∧ ρ 0≠0 then 6 else 0) + (if ρ 3≠2 ∧ ρ 3≠0 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠2 ∧ ρ 0≠0 ∧ 0<8 then 6 else 0)+((if ρ 1≠2 ∧ ρ 1≠0 ∧ 0<0 then 6 else 0)+((if ρ 2≠2 ∧ ρ 2≠0 ∧ 0<0 then 6 else 0)+((if ρ 3≠2 ∧ ρ 3≠0 ∧ 0<10 then 6 else 0)+((if ρ 4≠2 ∧ ρ 4≠0 ∧ 0<0 then 6 else 0)+((if ρ 5≠2 ∧ ρ 5≠0 ∧ 0<0 then 6 else 0)+((if ρ 6≠2 ∧ ρ 6≠0 ∧ 0<0 then 6 else 0)))))))=_
  simp

private theorem capCheck0 : ∀ z0 z3 : Fin 3,
    20+(min 15 ((if z0=0 then 8 else 0) + (if z3=0 then 10 else 0))+
        min 6 ((if z0=1 then 8 else 0) + (if z3=1 then 10 else 0))+
        ((if z0=2 then 6 else 0) + (if z3=2 then 6 else 0)))<37 := by decide +kernel

theorem profile0_0615 : unsplit (wordVector0615 [2,1,1,2,1,1,1]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,1,1,2,1,1,1]) ρ := by
  refine ⟨unsplit0,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v0 ρ 2 0 6 (by decide) capOther0 hρ
  rw [needSum0,lowSum0,mass0 ρ 2,mass0 ρ 0,outside0] at hh
  change 37≤20+(min 15 ((if ρ 0=2 then 8 else 0) + (if ρ 3=2 then 10 else 0))+
    min 6 ((if ρ 0=0 then 8 else 0) + (if ρ 3=0 then 10 else 0))+
    ((if ρ 0≠2 ∧ ρ 0≠0 then 6 else 0) + (if ρ 3≠2 ∧ ρ 3≠0 then 6 else 0))) at hh
  have hbad := capCheck0 (routeCode0615 2 0 (ρ 0)) (routeCode0615 2 0 (ρ 3))
  have hpq : (2:Fin 7)≠0 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile0_0615

private def v1 : Fin 7→ℕ := wordVector0615 [2,2,0,1,2,1,1]

private theorem unsplit1 : unsplit v1 := by decide +kernel
private theorem capOther1 : ∀ g : Fin 7,g≠3→g≠0→need (owner v1) g≤6 := by decide +kernel
private theorem needSum1 : (∑ g,need (owner v1) g)=38 := by decide +kernel
private theorem lowSum1 : lowTotal (owner v1) v1=11 := by decide +kernel

private theorem mass1 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v1) v1 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 1=g then 10 else 0) + (if ρ 4=g then 10 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤0 ∧ ρ 2=g then 0 else 0)+((if 2≤1 ∧ ρ 3=g then 3 else 0)+((if 2≤2 ∧ ρ 4=g then 10 else 0)+((if 2≤1 ∧ ρ 5=g then 4 else 0)+((if 2≤1 ∧ ρ 6=g then 4 else 0)))))))=_
  simp; omega

private theorem outside1 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠3 ∧ ρ i≠0 ∧ 0<(if 2≤v1 i then v1 i*owner v1 i else 0) then 6 else 0) =
      (if ρ 0≠3 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠3 ∧ ρ 1≠0 then 6 else 0) + (if ρ 4≠3 ∧ ρ 4≠0 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠3 ∧ ρ 0≠0 ∧ 0<8 then 6 else 0)+((if ρ 1≠3 ∧ ρ 1≠0 ∧ 0<10 then 6 else 0)+((if ρ 2≠3 ∧ ρ 2≠0 ∧ 0<0 then 6 else 0)+((if ρ 3≠3 ∧ ρ 3≠0 ∧ 0<0 then 6 else 0)+((if ρ 4≠3 ∧ ρ 4≠0 ∧ 0<10 then 6 else 0)+((if ρ 5≠3 ∧ ρ 5≠0 ∧ 0<0 then 6 else 0)+((if ρ 6≠3 ∧ ρ 6≠0 ∧ 0<0 then 6 else 0)))))))=_
  simp; omega

private theorem capCheck1 : ∀ z0 z1 z4 : Fin 3,
    11+(min 18 ((if z0=0 then 8 else 0) + (if z1=0 then 10 else 0) + (if z4=0 then 10 else 0))+
        min 6 ((if z0=1 then 8 else 0) + (if z1=1 then 10 else 0) + (if z4=1 then 10 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0) + (if z4=2 then 6 else 0)))<38 := by decide +kernel

theorem profile1_0615 : unsplit (wordVector0615 [2,2,0,1,2,1,1]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,0,1,2,1,1]) ρ := by
  refine ⟨unsplit1,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v1 ρ 3 0 6 (by decide) capOther1 hρ
  rw [needSum1,lowSum1,mass1 ρ 3,mass1 ρ 0,outside1] at hh
  change 38≤11+(min 18 ((if ρ 0=3 then 8 else 0) + (if ρ 1=3 then 10 else 0) + (if ρ 4=3 then 10 else 0))+
    min 6 ((if ρ 0=0 then 8 else 0) + (if ρ 1=0 then 10 else 0) + (if ρ 4=0 then 10 else 0))+
    ((if ρ 0≠3 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠3 ∧ ρ 1≠0 then 6 else 0) + (if ρ 4≠3 ∧ ρ 4≠0 then 6 else 0))) at hh
  have hbad := capCheck1 (routeCode0615 3 0 (ρ 0)) (routeCode0615 3 0 (ρ 1)) (routeCode0615 3 0 (ρ 4))
  have hpq : (3:Fin 7)≠0 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile1_0615

private def v2 : Fin 7→ℕ := wordVector0615 [2,2,1,0,1,2,1]

private theorem unsplit2 : unsplit v2 := by decide +kernel
private theorem capOther2 : ∀ g : Fin 7,g≠4→g≠0→need (owner v2) g≤6 := by decide +kernel
private theorem needSum2 : (∑ g,need (owner v2) g)=38 := by decide +kernel
private theorem lowSum2 : lowTotal (owner v2) v2=11 := by decide +kernel

private theorem mass2 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v2) v2 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 1=g then 10 else 0) + (if ρ 5=g then 10 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤1 ∧ ρ 2=g then 4 else 0)+((if 2≤0 ∧ ρ 3=g then 0 else 0)+((if 2≤1 ∧ ρ 4=g then 3 else 0)+((if 2≤2 ∧ ρ 5=g then 10 else 0)+((if 2≤1 ∧ ρ 6=g then 4 else 0)))))))=_
  simp; omega

private theorem outside2 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠4 ∧ ρ i≠0 ∧ 0<(if 2≤v2 i then v2 i*owner v2 i else 0) then 6 else 0) =
      (if ρ 0≠4 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠4 ∧ ρ 1≠0 then 6 else 0) + (if ρ 5≠4 ∧ ρ 5≠0 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠4 ∧ ρ 0≠0 ∧ 0<8 then 6 else 0)+((if ρ 1≠4 ∧ ρ 1≠0 ∧ 0<10 then 6 else 0)+((if ρ 2≠4 ∧ ρ 2≠0 ∧ 0<0 then 6 else 0)+((if ρ 3≠4 ∧ ρ 3≠0 ∧ 0<0 then 6 else 0)+((if ρ 4≠4 ∧ ρ 4≠0 ∧ 0<0 then 6 else 0)+((if ρ 5≠4 ∧ ρ 5≠0 ∧ 0<10 then 6 else 0)+((if ρ 6≠4 ∧ ρ 6≠0 ∧ 0<0 then 6 else 0)))))))=_
  simp; omega

private theorem capCheck2 : ∀ z0 z1 z5 : Fin 3,
    11+(min 18 ((if z0=0 then 8 else 0) + (if z1=0 then 10 else 0) + (if z5=0 then 10 else 0))+
        min 6 ((if z0=1 then 8 else 0) + (if z1=1 then 10 else 0) + (if z5=1 then 10 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0) + (if z5=2 then 6 else 0)))<38 := by decide +kernel

theorem profile2_0615 : unsplit (wordVector0615 [2,2,1,0,1,2,1]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,1,0,1,2,1]) ρ := by
  refine ⟨unsplit2,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v2 ρ 4 0 6 (by decide) capOther2 hρ
  rw [needSum2,lowSum2,mass2 ρ 4,mass2 ρ 0,outside2] at hh
  change 38≤11+(min 18 ((if ρ 0=4 then 8 else 0) + (if ρ 1=4 then 10 else 0) + (if ρ 5=4 then 10 else 0))+
    min 6 ((if ρ 0=0 then 8 else 0) + (if ρ 1=0 then 10 else 0) + (if ρ 5=0 then 10 else 0))+
    ((if ρ 0≠4 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠4 ∧ ρ 1≠0 then 6 else 0) + (if ρ 5≠4 ∧ ρ 5≠0 then 6 else 0))) at hh
  have hbad := capCheck2 (routeCode0615 4 0 (ρ 0)) (routeCode0615 4 0 (ρ 1)) (routeCode0615 4 0 (ρ 5))
  have hpq : (4:Fin 7)≠0 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile2_0615
end RectangularH3.Backwards107.M3Check0534
