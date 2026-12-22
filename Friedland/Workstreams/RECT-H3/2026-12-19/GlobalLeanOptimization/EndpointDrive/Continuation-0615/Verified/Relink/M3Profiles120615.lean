import M3TwoCaps0615
namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat

private def v3 : Fin 7→ℕ := wordVector0615 [2,2,1,1,1,1,1]

private theorem unsplit3 : unsplit v3 := by decide +kernel
private theorem capOther3 : ∀ g : Fin 7,g≠0→g≠3→need (owner v3) g≤6 := by decide +kernel
private theorem needSum3 : (∑ g,need (owner v3) g)=34 := by decide +kernel
private theorem lowSum3 : lowTotal (owner v3) v3=20 := by decide +kernel

private theorem mass3 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v3) v3 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 1=g then 10 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤1 ∧ ρ 2=g then 4 else 0)+((if 2≤1 ∧ ρ 3=g then 4 else 0)+((if 2≤1 ∧ ρ 4=g then 4 else 0)+((if 2≤1 ∧ ρ 5=g then 4 else 0)+((if 2≤1 ∧ ρ 6=g then 4 else 0)))))))=_
  simp

private theorem outside3 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠0 ∧ ρ i≠3 ∧ 0<(if 2≤v3 i then v3 i*owner v3 i else 0) then 6 else 0) =
      (if ρ 0≠0 ∧ ρ 0≠3 then 6 else 0) + (if ρ 1≠0 ∧ ρ 1≠3 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠0 ∧ ρ 0≠3 ∧ 0<8 then 6 else 0)+((if ρ 1≠0 ∧ ρ 1≠3 ∧ 0<10 then 6 else 0)+((if ρ 2≠0 ∧ ρ 2≠3 ∧ 0<0 then 6 else 0)+((if ρ 3≠0 ∧ ρ 3≠3 ∧ 0<0 then 6 else 0)+((if ρ 4≠0 ∧ ρ 4≠3 ∧ 0<0 then 6 else 0)+((if ρ 5≠0 ∧ ρ 5≠3 ∧ 0<0 then 6 else 0)+((if ρ 6≠0 ∧ ρ 6≠3 ∧ 0<0 then 6 else 0)))))))=_
  simp

private theorem capCheck3 : ∀ z0 z1 : Fin 3,
    20+(min 6 ((if z0=0 then 8 else 0) + (if z1=0 then 10 else 0))+
        min 6 ((if z0=1 then 8 else 0) + (if z1=1 then 10 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0)))<34 := by decide +kernel

theorem profile3_0615 : unsplit (wordVector0615 [2,2,1,1,1,1,1]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,1,1,1,1,1]) ρ := by
  refine ⟨unsplit3,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v3 ρ 0 3 6 (by decide) capOther3 hρ
  rw [needSum3,lowSum3,mass3 ρ 0,mass3 ρ 3,outside3] at hh
  change 34≤20+(min 6 ((if ρ 0=0 then 8 else 0) + (if ρ 1=0 then 10 else 0))+
    min 6 ((if ρ 0=3 then 8 else 0) + (if ρ 1=3 then 10 else 0))+
    ((if ρ 0≠0 ∧ ρ 0≠3 then 6 else 0) + (if ρ 1≠0 ∧ ρ 1≠3 then 6 else 0))) at hh
  have hbad := capCheck3 (routeCode0615 0 3 (ρ 0)) (routeCode0615 0 3 (ρ 1))
  have hpq : (0:Fin 7)≠3 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile3_0615

private def v4 : Fin 7→ℕ := wordVector0615 [2,2,1,1,2,1,0]

private theorem unsplit4 : unsplit v4 := by decide +kernel
private theorem capOther4 : ∀ g : Fin 7,g≠6→g≠0→need (owner v4) g≤6 := by decide +kernel
private theorem needSum4 : (∑ g,need (owner v4) g)=39 := by decide +kernel
private theorem lowSum4 : lowTotal (owner v4) v4=13 := by decide +kernel

private theorem mass4 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v4) v4 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 1=g then 10 else 0) + (if ρ 4=g then 8 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤1 ∧ ρ 2=g then 4 else 0)+((if 2≤1 ∧ ρ 3=g then 4 else 0)+((if 2≤2 ∧ ρ 4=g then 8 else 0)+((if 2≤1 ∧ ρ 5=g then 5 else 0)+((if 2≤0 ∧ ρ 6=g then 0 else 0)))))))=_
  simp; omega

private theorem outside4 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠6 ∧ ρ i≠0 ∧ 0<(if 2≤v4 i then v4 i*owner v4 i else 0) then 6 else 0) =
      (if ρ 0≠6 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠0 then 6 else 0) + (if ρ 4≠6 ∧ ρ 4≠0 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠6 ∧ ρ 0≠0 ∧ 0<8 then 6 else 0)+((if ρ 1≠6 ∧ ρ 1≠0 ∧ 0<10 then 6 else 0)+((if ρ 2≠6 ∧ ρ 2≠0 ∧ 0<0 then 6 else 0)+((if ρ 3≠6 ∧ ρ 3≠0 ∧ 0<0 then 6 else 0)+((if ρ 4≠6 ∧ ρ 4≠0 ∧ 0<8 then 6 else 0)+((if ρ 5≠6 ∧ ρ 5≠0 ∧ 0<0 then 6 else 0)+((if ρ 6≠6 ∧ ρ 6≠0 ∧ 0<0 then 6 else 0)))))))=_
  simp; omega

private theorem capCheck4 : ∀ z0 z1 z4 : Fin 3,
    13+(min 15 ((if z0=0 then 8 else 0) + (if z1=0 then 10 else 0) + (if z4=0 then 8 else 0))+
        min 8 ((if z0=1 then 8 else 0) + (if z1=1 then 10 else 0) + (if z4=1 then 8 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0) + (if z4=2 then 6 else 0)))<39 := by decide +kernel

theorem profile4_0615 : unsplit (wordVector0615 [2,2,1,1,2,1,0]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,1,1,2,1,0]) ρ := by
  refine ⟨unsplit4,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v4 ρ 6 0 6 (by decide) capOther4 hρ
  rw [needSum4,lowSum4,mass4 ρ 6,mass4 ρ 0,outside4] at hh
  change 39≤13+(min 15 ((if ρ 0=6 then 8 else 0) + (if ρ 1=6 then 10 else 0) + (if ρ 4=6 then 8 else 0))+
    min 8 ((if ρ 0=0 then 8 else 0) + (if ρ 1=0 then 10 else 0) + (if ρ 4=0 then 8 else 0))+
    ((if ρ 0≠6 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠0 then 6 else 0) + (if ρ 4≠6 ∧ ρ 4≠0 then 6 else 0))) at hh
  have hbad := capCheck4 (routeCode0615 6 0 (ρ 0)) (routeCode0615 6 0 (ρ 1)) (routeCode0615 6 0 (ρ 4))
  have hpq : (6:Fin 7)≠0 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile4_0615

private def v5 : Fin 7→ℕ := wordVector0615 [2,2,1,2,1,0,1]

private theorem unsplit5 : unsplit v5 := by decide +kernel
private theorem capOther5 : ∀ g : Fin 7,g≠5→g≠6→need (owner v5) g≤6 := by decide +kernel
private theorem needSum5 : (∑ g,need (owner v5) g)=39 := by decide +kernel
private theorem lowSum5 : lowTotal (owner v5) v5=13 := by decide +kernel

private theorem mass5 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v5) v5 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 1=g then 10 else 0) + (if ρ 3=g then 8 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤1 ∧ ρ 2=g then 4 else 0)+((if 2≤2 ∧ ρ 3=g then 8 else 0)+((if 2≤1 ∧ ρ 4=g then 5 else 0)+((if 2≤0 ∧ ρ 5=g then 0 else 0)+((if 2≤1 ∧ ρ 6=g then 4 else 0)))))))=_
  simp; omega

private theorem outside5 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠5 ∧ ρ i≠6 ∧ 0<(if 2≤v5 i then v5 i*owner v5 i else 0) then 6 else 0) =
      (if ρ 0≠5 ∧ ρ 0≠6 then 6 else 0) + (if ρ 1≠5 ∧ ρ 1≠6 then 6 else 0) + (if ρ 3≠5 ∧ ρ 3≠6 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠5 ∧ ρ 0≠6 ∧ 0<8 then 6 else 0)+((if ρ 1≠5 ∧ ρ 1≠6 ∧ 0<10 then 6 else 0)+((if ρ 2≠5 ∧ ρ 2≠6 ∧ 0<0 then 6 else 0)+((if ρ 3≠5 ∧ ρ 3≠6 ∧ 0<8 then 6 else 0)+((if ρ 4≠5 ∧ ρ 4≠6 ∧ 0<0 then 6 else 0)+((if ρ 5≠5 ∧ ρ 5≠6 ∧ 0<0 then 6 else 0)+((if ρ 6≠5 ∧ ρ 6≠6 ∧ 0<0 then 6 else 0)))))))=_
  simp; omega

private theorem capCheck5 : ∀ z0 z1 z3 : Fin 3,
    13+(min 15 ((if z0=0 then 8 else 0) + (if z1=0 then 10 else 0) + (if z3=0 then 8 else 0))+
        min 8 ((if z0=1 then 8 else 0) + (if z1=1 then 10 else 0) + (if z3=1 then 8 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0) + (if z3=2 then 6 else 0)))<39 := by decide +kernel

theorem profile5_0615 : unsplit (wordVector0615 [2,2,1,2,1,0,1]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,1,2,1,0,1]) ρ := by
  refine ⟨unsplit5,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v5 ρ 5 6 6 (by decide) capOther5 hρ
  rw [needSum5,lowSum5,mass5 ρ 5,mass5 ρ 6,outside5] at hh
  change 39≤13+(min 15 ((if ρ 0=5 then 8 else 0) + (if ρ 1=5 then 10 else 0) + (if ρ 3=5 then 8 else 0))+
    min 8 ((if ρ 0=6 then 8 else 0) + (if ρ 1=6 then 10 else 0) + (if ρ 3=6 then 8 else 0))+
    ((if ρ 0≠5 ∧ ρ 0≠6 then 6 else 0) + (if ρ 1≠5 ∧ ρ 1≠6 then 6 else 0) + (if ρ 3≠5 ∧ ρ 3≠6 then 6 else 0))) at hh
  have hbad := capCheck5 (routeCode0615 5 6 (ρ 0)) (routeCode0615 5 6 (ρ 1)) (routeCode0615 5 6 (ρ 3))
  have hpq : (5:Fin 7)≠6 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile5_0615
end RectangularH3.Backwards107.M3Check0534

namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat

private def v6 : Fin 7→ℕ := wordVector0615 [2,2,1,2,2,0,0]

private theorem unsplit6 : unsplit v6 := by decide +kernel
private theorem capOther6 : ∀ g : Fin 7,g≠6→g≠0→need (owner v6) g≤6 := by decide +kernel
private theorem needSum6 : (∑ g,need (owner v6) g)=40 := by decide +kernel
private theorem lowSum6 : lowTotal (owner v6) v6=4 := by decide +kernel

private theorem mass6 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v6) v6 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 1=g then 10 else 0) + (if ρ 3=g then 8 else 0) + (if ρ 4=g then 10 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤1 ∧ ρ 2=g then 4 else 0)+((if 2≤2 ∧ ρ 3=g then 8 else 0)+((if 2≤2 ∧ ρ 4=g then 10 else 0)+((if 2≤0 ∧ ρ 5=g then 0 else 0)+((if 2≤0 ∧ ρ 6=g then 0 else 0)))))))=_
  simp; omega

private theorem outside6 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠6 ∧ ρ i≠0 ∧ 0<(if 2≤v6 i then v6 i*owner v6 i else 0) then 6 else 0) =
      (if ρ 0≠6 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠0 then 6 else 0) + (if ρ 3≠6 ∧ ρ 3≠0 then 6 else 0) + (if ρ 4≠6 ∧ ρ 4≠0 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠6 ∧ ρ 0≠0 ∧ 0<8 then 6 else 0)+((if ρ 1≠6 ∧ ρ 1≠0 ∧ 0<10 then 6 else 0)+((if ρ 2≠6 ∧ ρ 2≠0 ∧ 0<0 then 6 else 0)+((if ρ 3≠6 ∧ ρ 3≠0 ∧ 0<8 then 6 else 0)+((if ρ 4≠6 ∧ ρ 4≠0 ∧ 0<10 then 6 else 0)+((if ρ 5≠6 ∧ ρ 5≠0 ∧ 0<0 then 6 else 0)+((if ρ 6≠6 ∧ ρ 6≠0 ∧ 0<0 then 6 else 0)))))))=_
  simp; omega

private theorem capCheck6 : ∀ z0 z1 z3 z4 : Fin 3,
    4+(min 18 ((if z0=0 then 8 else 0) + (if z1=0 then 10 else 0) + (if z3=0 then 8 else 0) + (if z4=0 then 10 else 0))+
        min 8 ((if z0=1 then 8 else 0) + (if z1=1 then 10 else 0) + (if z3=1 then 8 else 0) + (if z4=1 then 10 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0) + (if z3=2 then 6 else 0) + (if z4=2 then 6 else 0)))<40 := by decide +kernel

theorem profile6_0615 : unsplit (wordVector0615 [2,2,1,2,2,0,0]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,1,2,2,0,0]) ρ := by
  refine ⟨unsplit6,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v6 ρ 6 0 6 (by decide) capOther6 hρ
  rw [needSum6,lowSum6,mass6 ρ 6,mass6 ρ 0,outside6] at hh
  change 40≤4+(min 18 ((if ρ 0=6 then 8 else 0) + (if ρ 1=6 then 10 else 0) + (if ρ 3=6 then 8 else 0) + (if ρ 4=6 then 10 else 0))+
    min 8 ((if ρ 0=0 then 8 else 0) + (if ρ 1=0 then 10 else 0) + (if ρ 3=0 then 8 else 0) + (if ρ 4=0 then 10 else 0))+
    ((if ρ 0≠6 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠0 then 6 else 0) + (if ρ 3≠6 ∧ ρ 3≠0 then 6 else 0) + (if ρ 4≠6 ∧ ρ 4≠0 then 6 else 0))) at hh
  have hbad := capCheck6 (routeCode0615 6 0 (ρ 0)) (routeCode0615 6 0 (ρ 1)) (routeCode0615 6 0 (ρ 3)) (routeCode0615 6 0 (ρ 4))
  have hpq : (6:Fin 7)≠0 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile6_0615

private def v7 : Fin 7→ℕ := wordVector0615 [2,2,2,1,0,1,1]

private theorem unsplit7 : unsplit v7 := by decide +kernel
private theorem capOther7 : ∀ g : Fin 7,g≠4→g≠5→need (owner v7) g≤6 := by decide +kernel
private theorem needSum7 : (∑ g,need (owner v7) g)=39 := by decide +kernel
private theorem lowSum7 : lowTotal (owner v7) v7=13 := by decide +kernel

private theorem mass7 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v7) v7 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 1=g then 10 else 0) + (if ρ 2=g then 8 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤2 ∧ ρ 2=g then 8 else 0)+((if 2≤1 ∧ ρ 3=g then 5 else 0)+((if 2≤0 ∧ ρ 4=g then 0 else 0)+((if 2≤1 ∧ ρ 5=g then 4 else 0)+((if 2≤1 ∧ ρ 6=g then 4 else 0)))))))=_
  simp; omega

private theorem outside7 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠4 ∧ ρ i≠5 ∧ 0<(if 2≤v7 i then v7 i*owner v7 i else 0) then 6 else 0) =
      (if ρ 0≠4 ∧ ρ 0≠5 then 6 else 0) + (if ρ 1≠4 ∧ ρ 1≠5 then 6 else 0) + (if ρ 2≠4 ∧ ρ 2≠5 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠4 ∧ ρ 0≠5 ∧ 0<8 then 6 else 0)+((if ρ 1≠4 ∧ ρ 1≠5 ∧ 0<10 then 6 else 0)+((if ρ 2≠4 ∧ ρ 2≠5 ∧ 0<8 then 6 else 0)+((if ρ 3≠4 ∧ ρ 3≠5 ∧ 0<0 then 6 else 0)+((if ρ 4≠4 ∧ ρ 4≠5 ∧ 0<0 then 6 else 0)+((if ρ 5≠4 ∧ ρ 5≠5 ∧ 0<0 then 6 else 0)+((if ρ 6≠4 ∧ ρ 6≠5 ∧ 0<0 then 6 else 0)))))))=_
  simp; omega

private theorem capCheck7 : ∀ z0 z1 z2 : Fin 3,
    13+(min 15 ((if z0=0 then 8 else 0) + (if z1=0 then 10 else 0) + (if z2=0 then 8 else 0))+
        min 8 ((if z0=1 then 8 else 0) + (if z1=1 then 10 else 0) + (if z2=1 then 8 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0) + (if z2=2 then 6 else 0)))<39 := by decide +kernel

theorem profile7_0615 : unsplit (wordVector0615 [2,2,2,1,0,1,1]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,2,1,0,1,1]) ρ := by
  refine ⟨unsplit7,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v7 ρ 4 5 6 (by decide) capOther7 hρ
  rw [needSum7,lowSum7,mass7 ρ 4,mass7 ρ 5,outside7] at hh
  change 39≤13+(min 15 ((if ρ 0=4 then 8 else 0) + (if ρ 1=4 then 10 else 0) + (if ρ 2=4 then 8 else 0))+
    min 8 ((if ρ 0=5 then 8 else 0) + (if ρ 1=5 then 10 else 0) + (if ρ 2=5 then 8 else 0))+
    ((if ρ 0≠4 ∧ ρ 0≠5 then 6 else 0) + (if ρ 1≠4 ∧ ρ 1≠5 then 6 else 0) + (if ρ 2≠4 ∧ ρ 2≠5 then 6 else 0))) at hh
  have hbad := capCheck7 (routeCode0615 4 5 (ρ 0)) (routeCode0615 4 5 (ρ 1)) (routeCode0615 4 5 (ρ 2))
  have hpq : (4:Fin 7)≠5 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile7_0615

private def v8 : Fin 7→ℕ := wordVector0615 [2,2,2,1,1,0,1]

private theorem unsplit8 : unsplit v8 := by decide +kernel
private theorem capOther8 : ∀ g : Fin 7,g≠6→g≠4→need (owner v8) g≤6 := by decide +kernel
private theorem needSum8 : (∑ g,need (owner v8) g)=38 := by decide +kernel
private theorem lowSum8 : lowTotal (owner v8) v8=11 := by decide +kernel

private theorem mass8 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v8) v8 ρ g = (if ρ 0=g then 10 else 0) + (if ρ 1=g then 8 else 0) + (if ρ 2=g then 10 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 10 else 0)+((if 2≤2 ∧ ρ 1=g then 8 else 0)+((if 2≤2 ∧ ρ 2=g then 10 else 0)+((if 2≤1 ∧ ρ 3=g then 4 else 0)+((if 2≤1 ∧ ρ 4=g then 4 else 0)+((if 2≤0 ∧ ρ 5=g then 0 else 0)+((if 2≤1 ∧ ρ 6=g then 3 else 0)))))))=_
  simp; omega

private theorem outside8 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠6 ∧ ρ i≠4 ∧ 0<(if 2≤v8 i then v8 i*owner v8 i else 0) then 6 else 0) =
      (if ρ 0≠6 ∧ ρ 0≠4 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠4 then 6 else 0) + (if ρ 2≠6 ∧ ρ 2≠4 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠6 ∧ ρ 0≠4 ∧ 0<10 then 6 else 0)+((if ρ 1≠6 ∧ ρ 1≠4 ∧ 0<8 then 6 else 0)+((if ρ 2≠6 ∧ ρ 2≠4 ∧ 0<10 then 6 else 0)+((if ρ 3≠6 ∧ ρ 3≠4 ∧ 0<0 then 6 else 0)+((if ρ 4≠6 ∧ ρ 4≠4 ∧ 0<0 then 6 else 0)+((if ρ 5≠6 ∧ ρ 5≠4 ∧ 0<0 then 6 else 0)+((if ρ 6≠6 ∧ ρ 6≠4 ∧ 0<0 then 6 else 0)))))))=_
  simp; omega

private theorem capCheck8 : ∀ z0 z1 z2 : Fin 3,
    11+(min 18 ((if z0=0 then 10 else 0) + (if z1=0 then 8 else 0) + (if z2=0 then 10 else 0))+
        min 6 ((if z0=1 then 10 else 0) + (if z1=1 then 8 else 0) + (if z2=1 then 10 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0) + (if z2=2 then 6 else 0)))<38 := by decide +kernel

theorem profile8_0615 : unsplit (wordVector0615 [2,2,2,1,1,0,1]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,2,1,1,0,1]) ρ := by
  refine ⟨unsplit8,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v8 ρ 6 4 6 (by decide) capOther8 hρ
  rw [needSum8,lowSum8,mass8 ρ 6,mass8 ρ 4,outside8] at hh
  change 38≤11+(min 18 ((if ρ 0=6 then 10 else 0) + (if ρ 1=6 then 8 else 0) + (if ρ 2=6 then 10 else 0))+
    min 6 ((if ρ 0=4 then 10 else 0) + (if ρ 1=4 then 8 else 0) + (if ρ 2=4 then 10 else 0))+
    ((if ρ 0≠6 ∧ ρ 0≠4 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠4 then 6 else 0) + (if ρ 2≠6 ∧ ρ 2≠4 then 6 else 0))) at hh
  have hbad := capCheck8 (routeCode0615 6 4 (ρ 0)) (routeCode0615 6 4 (ρ 1)) (routeCode0615 6 4 (ρ 2))
  have hpq : (6:Fin 7)≠4 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile8_0615
end RectangularH3.Backwards107.M3Check0534
