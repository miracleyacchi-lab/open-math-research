import M3Canonical0615
import M3Profiles00615
import M3Profiles120615
namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat

private def v9 : Fin 7→ℕ := wordVector0615 [2,2,2,2,0,0,1]

private theorem unsplit9 : unsplit v9 := by decide +kernel
private theorem capOther9 : ∀ g : Fin 7,g≠5→g≠6→need (owner v9) g≤6 := by decide +kernel
private theorem needSum9 : (∑ g,need (owner v9) g)=40 := by decide +kernel
private theorem lowSum9 : lowTotal (owner v9) v9=4 := by decide +kernel

private theorem mass9 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v9) v9 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 1=g then 10 else 0) + (if ρ 2=g then 8 else 0) + (if ρ 3=g then 10 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤2 ∧ ρ 2=g then 8 else 0)+((if 2≤2 ∧ ρ 3=g then 10 else 0)+((if 2≤0 ∧ ρ 4=g then 0 else 0)+((if 2≤0 ∧ ρ 5=g then 0 else 0)+((if 2≤1 ∧ ρ 6=g then 4 else 0)))))))=_
  simp; omega

private theorem outside9 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠5 ∧ ρ i≠6 ∧ 0<(if 2≤v9 i then v9 i*owner v9 i else 0) then 6 else 0) =
      (if ρ 0≠5 ∧ ρ 0≠6 then 6 else 0) + (if ρ 1≠5 ∧ ρ 1≠6 then 6 else 0) + (if ρ 2≠5 ∧ ρ 2≠6 then 6 else 0) + (if ρ 3≠5 ∧ ρ 3≠6 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠5 ∧ ρ 0≠6 ∧ 0<8 then 6 else 0)+((if ρ 1≠5 ∧ ρ 1≠6 ∧ 0<10 then 6 else 0)+((if ρ 2≠5 ∧ ρ 2≠6 ∧ 0<8 then 6 else 0)+((if ρ 3≠5 ∧ ρ 3≠6 ∧ 0<10 then 6 else 0)+((if ρ 4≠5 ∧ ρ 4≠6 ∧ 0<0 then 6 else 0)+((if ρ 5≠5 ∧ ρ 5≠6 ∧ 0<0 then 6 else 0)+((if ρ 6≠5 ∧ ρ 6≠6 ∧ 0<0 then 6 else 0)))))))=_
  simp; omega

private theorem capCheck9 : ∀ z0 z1 z2 z3 : Fin 3,
    4+(min 18 ((if z0=0 then 8 else 0) + (if z1=0 then 10 else 0) + (if z2=0 then 8 else 0) + (if z3=0 then 10 else 0))+
        min 8 ((if z0=1 then 8 else 0) + (if z1=1 then 10 else 0) + (if z2=1 then 8 else 0) + (if z3=1 then 10 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0) + (if z2=2 then 6 else 0) + (if z3=2 then 6 else 0)))<40 := by decide +kernel

theorem profile9_0615 : unsplit (wordVector0615 [2,2,2,2,0,0,1]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,2,2,0,0,1]) ρ := by
  refine ⟨unsplit9,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v9 ρ 5 6 6 (by decide) capOther9 hρ
  rw [needSum9,lowSum9,mass9 ρ 5,mass9 ρ 6,outside9] at hh
  change 40≤4+(min 18 ((if ρ 0=5 then 8 else 0) + (if ρ 1=5 then 10 else 0) + (if ρ 2=5 then 8 else 0) + (if ρ 3=5 then 10 else 0))+
    min 8 ((if ρ 0=6 then 8 else 0) + (if ρ 1=6 then 10 else 0) + (if ρ 2=6 then 8 else 0) + (if ρ 3=6 then 10 else 0))+
    ((if ρ 0≠5 ∧ ρ 0≠6 then 6 else 0) + (if ρ 1≠5 ∧ ρ 1≠6 then 6 else 0) + (if ρ 2≠5 ∧ ρ 2≠6 then 6 else 0) + (if ρ 3≠5 ∧ ρ 3≠6 then 6 else 0))) at hh
  have hbad := capCheck9 (routeCode0615 5 6 (ρ 0)) (routeCode0615 5 6 (ρ 1)) (routeCode0615 5 6 (ρ 2)) (routeCode0615 5 6 (ρ 3))
  have hpq : (5:Fin 7)≠6 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile9_0615

private def v10 : Fin 7→ℕ := wordVector0615 [2,2,2,2,1,0,0]

private theorem unsplit10 : unsplit v10 := by decide +kernel
private theorem capOther10 : ∀ g : Fin 7,g≠6→g≠0→need (owner v10) g≤6 := by decide +kernel
private theorem needSum10 : (∑ g,need (owner v10) g)=40 := by decide +kernel
private theorem lowSum10 : lowTotal (owner v10) v10=4 := by decide +kernel

private theorem mass10 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v10) v10 ρ g = (if ρ 0=g then 8 else 0) + (if ρ 1=g then 10 else 0) + (if ρ 2=g then 8 else 0) + (if ρ 3=g then 10 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤2 ∧ ρ 0=g then 8 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤2 ∧ ρ 2=g then 8 else 0)+((if 2≤2 ∧ ρ 3=g then 10 else 0)+((if 2≤1 ∧ ρ 4=g then 4 else 0)+((if 2≤0 ∧ ρ 5=g then 0 else 0)+((if 2≤0 ∧ ρ 6=g then 0 else 0)))))))=_
  simp; omega

private theorem outside10 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠6 ∧ ρ i≠0 ∧ 0<(if 2≤v10 i then v10 i*owner v10 i else 0) then 6 else 0) =
      (if ρ 0≠6 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠0 then 6 else 0) + (if ρ 2≠6 ∧ ρ 2≠0 then 6 else 0) + (if ρ 3≠6 ∧ ρ 3≠0 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠6 ∧ ρ 0≠0 ∧ 0<8 then 6 else 0)+((if ρ 1≠6 ∧ ρ 1≠0 ∧ 0<10 then 6 else 0)+((if ρ 2≠6 ∧ ρ 2≠0 ∧ 0<8 then 6 else 0)+((if ρ 3≠6 ∧ ρ 3≠0 ∧ 0<10 then 6 else 0)+((if ρ 4≠6 ∧ ρ 4≠0 ∧ 0<0 then 6 else 0)+((if ρ 5≠6 ∧ ρ 5≠0 ∧ 0<0 then 6 else 0)+((if ρ 6≠6 ∧ ρ 6≠0 ∧ 0<0 then 6 else 0)))))))=_
  simp; omega

private theorem capCheck10 : ∀ z0 z1 z2 z3 : Fin 3,
    4+(min 18 ((if z0=0 then 8 else 0) + (if z1=0 then 10 else 0) + (if z2=0 then 8 else 0) + (if z3=0 then 10 else 0))+
        min 8 ((if z0=1 then 8 else 0) + (if z1=1 then 10 else 0) + (if z2=1 then 8 else 0) + (if z3=1 then 10 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0) + (if z2=2 then 6 else 0) + (if z3=2 then 6 else 0)))<40 := by decide +kernel

theorem profile10_0615 : unsplit (wordVector0615 [2,2,2,2,1,0,0]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [2,2,2,2,1,0,0]) ρ := by
  refine ⟨unsplit10,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v10 ρ 6 0 6 (by decide) capOther10 hρ
  rw [needSum10,lowSum10,mass10 ρ 6,mass10 ρ 0,outside10] at hh
  change 40≤4+(min 18 ((if ρ 0=6 then 8 else 0) + (if ρ 1=6 then 10 else 0) + (if ρ 2=6 then 8 else 0) + (if ρ 3=6 then 10 else 0))+
    min 8 ((if ρ 0=0 then 8 else 0) + (if ρ 1=0 then 10 else 0) + (if ρ 2=0 then 8 else 0) + (if ρ 3=0 then 10 else 0))+
    ((if ρ 0≠6 ∧ ρ 0≠0 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠0 then 6 else 0) + (if ρ 2≠6 ∧ ρ 2≠0 then 6 else 0) + (if ρ 3≠6 ∧ ρ 3≠0 then 6 else 0))) at hh
  have hbad := capCheck10 (routeCode0615 6 0 (ρ 0)) (routeCode0615 6 0 (ρ 1)) (routeCode0615 6 0 (ρ 2)) (routeCode0615 6 0 (ρ 3))
  have hpq : (6:Fin 7)≠0 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile10_0615

private def v11 : Fin 7→ℕ := wordVector0615 [3,2,1,1,1,0,1]

private theorem unsplit11 : unsplit v11 := by decide +kernel
private theorem capOther11 : ∀ g : Fin 7,g≠6→g≠3→need (owner v11) g≤6 := by decide +kernel
private theorem needSum11 : (∑ g,need (owner v11) g)=40 := by decide +kernel
private theorem lowSum11 : lowTotal (owner v11) v11=15 := by decide +kernel

private theorem mass11 (ρ : Fin 7→Fin 7) (g : Fin 7) :
    highMass (owner v11) v11 ρ g = (if ρ 0=g then 15 else 0) + (if ρ 1=g then 10 else 0) := by
  unfold highMass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (if 2≤3 ∧ ρ 0=g then 15 else 0)+((if 2≤2 ∧ ρ 1=g then 10 else 0)+((if 2≤1 ∧ ρ 2=g then 4 else 0)+((if 2≤1 ∧ ρ 3=g then 4 else 0)+((if 2≤1 ∧ ρ 4=g then 4 else 0)+((if 2≤0 ∧ ρ 5=g then 0 else 0)+((if 2≤1 ∧ ρ 6=g then 3 else 0)))))))=_
  simp

private theorem outside11 (ρ : Fin 7→Fin 7) :
    (∑ i : Fin 7,if ρ i≠6 ∧ ρ i≠3 ∧ 0<(if 2≤v11 i then v11 i*owner v11 i else 0) then 6 else 0) =
      (if ρ 0≠6 ∧ ρ 0≠3 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠3 then 6 else 0) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  -- Literal scalar readback, including the positive-mass condition.
  change (if ρ 0≠6 ∧ ρ 0≠3 ∧ 0<15 then 6 else 0)+((if ρ 1≠6 ∧ ρ 1≠3 ∧ 0<10 then 6 else 0)+((if ρ 2≠6 ∧ ρ 2≠3 ∧ 0<0 then 6 else 0)+((if ρ 3≠6 ∧ ρ 3≠3 ∧ 0<0 then 6 else 0)+((if ρ 4≠6 ∧ ρ 4≠3 ∧ 0<0 then 6 else 0)+((if ρ 5≠6 ∧ ρ 5≠3 ∧ 0<0 then 6 else 0)+((if ρ 6≠6 ∧ ρ 6≠3 ∧ 0<0 then 6 else 0)))))))=_
  simp

private theorem capCheck11 : ∀ z0 z1 : Fin 3,
    15+(min 18 ((if z0=0 then 15 else 0) + (if z1=0 then 10 else 0))+
        min 6 ((if z0=1 then 15 else 0) + (if z1=1 then 10 else 0))+
        ((if z0=2 then 6 else 0) + (if z1=2 then 6 else 0)))<40 := by decide +kernel

theorem profile11_0615 : unsplit (wordVector0615 [3,2,1,1,1,0,1]) ∧
    ¬∃ρ,highFeasible (wordVector0615 [3,2,1,1,1,0,1]) ρ := by
  refine ⟨unsplit11,?_⟩
  rintro ⟨ρ,hρ⟩
  have hh := high_total_two_caps0615 v11 ρ 6 3 6 (by decide) capOther11 hρ
  rw [needSum11,lowSum11,mass11 ρ 6,mass11 ρ 3,outside11] at hh
  change 40≤15+(min 18 ((if ρ 0=6 then 15 else 0) + (if ρ 1=6 then 10 else 0))+
    min 6 ((if ρ 0=3 then 15 else 0) + (if ρ 1=3 then 10 else 0))+
    ((if ρ 0≠6 ∧ ρ 0≠3 then 6 else 0) + (if ρ 1≠6 ∧ ρ 1≠3 then 6 else 0))) at hh
  have hbad := capCheck11 (routeCode0615 6 3 (ρ 0)) (routeCode0615 6 3 (ρ 1))
  have hpq : (6:Fin 7)≠3 := by decide
  simp only [routeCode_zero0615,routeCode_one0615 _ _ _ hpq,routeCode_two0615] at hbad
  exact (Nat.not_lt_of_ge hh) hbad

#print axioms profile11_0615
end RectangularH3.Backwards107.M3Check0534

namespace RectangularH3.Backwards107.M3Check0534

theorem canon_bad0615 (l : List ℕ) (hl : l∈canon0615) :
    unsplit (wordVector0615 l) ∧ ¬∃ρ,highFeasible (wordVector0615 l) ρ := by
  simp [canon0615] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact profile0_0615
  · exact profile1_0615
  · exact profile2_0615
  · exact profile3_0615
  · exact profile4_0615
  · exact profile5_0615
  · exact profile6_0615
  · exact profile7_0615
  · exact profile8_0615
  · exact profile9_0615
  · exact profile10_0615
  · exact profile11_0615

theorem no_budget_7717_0615 {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A) : False := by
  obtain ⟨M',d',A',h',hc⟩:=budget_canonical0615 h
  let w : Fin 7→ℕ := fun i=>(d' i).val
  have he : wordVector0615 (word0615 w)=w := by
    funext i
    exact word_get0615 w i
  have hn := canon_bad0615 (word0615 w) hc
  rw [he] at hn
  obtain ⟨_,_,he',_⟩:=owner_necessary h'
  exact hn.2 (high_necessary h' he' hn.1)

#print axioms no_budget_7717_0615
end RectangularH3.Backwards107.M3Check0534

namespace RectangularH3.Backwards107

theorem no_grouped_7717_0615 : ¬activeGroupedHit0411 7 7 17 := by
  rintro ⟨M,n,d,A,h⟩
  have hr : expected 7 7 17=29 := by decide +kernel
  rw [hr] at h
  exact M3Check0534.no_budget_7717_0615 h

#print axioms no_grouped_7717_0615
end RectangularH3.Backwards107
