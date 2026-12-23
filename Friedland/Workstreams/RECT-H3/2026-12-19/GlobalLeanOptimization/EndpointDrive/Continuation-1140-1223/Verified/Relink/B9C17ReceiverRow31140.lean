import P44RankTopScope1015

namespace RectangularH3.Backwards107

theorem b9_c17_receiver_case_31_1140 (m0 m1 m2 m3 : ℕ)
    (_hm0 : m0≤9) (_hm1 : m1≤9) (_hm2 : m2≤9) (_hm3 : m3≤9)
    (_h01 : m0+m1=9+3) (_h12 : m1+m2=9+1)
    (_h23 : m2+m3=9+1) (_h30 : m3+m0=9+3)
    (hg : ∃ x y : ℕ,
      x≤m2 ∧ y≤m3 ∧
      (x=0 ∨ 1+1≤x) ∧ (y=0 ∨ 3+1≤y) ∧
      (x=0 ∨ 2*1+1≤5) ∧ (y=0 ∨ 2*3+1≤5) ∧
      (if 1=3 then (1+1)*((x+y+5-1)/5)
        else (1+1)*((x+5-1)/5)+(3+1)*((y+5-1)/5))≤9-m1 ∧
      (9-m1)*5 ≤ (22-m1-m0)+1*x+3*y)
    (hj : ∃ x y : ℕ,
      x≤m3 ∧ y≤m0 ∧
      (x=0 ∨ 3+1≤x) ∧ (y=0 ∨ 3+1≤y) ∧
      (x=0 ∨ 2*3+1≤7) ∧ (y=0 ∨ 2*3+1≤7) ∧
      (if 3=3 then (3+1)*((x+y+7-1)/7)
        else (3+1)*((x+7-1)/7)+(3+1)*((y+7-1)/7))≤9-m2 ∧
      (9-m2)*7 ≤ (22-m2-m1)+3*x+3*y) : False := by
  obtain ⟨x,y,hg⟩:=hg
  obtain ⟨X,Y,hj⟩:=hj
  norm_num at hg hj
  omega

theorem b9_c17_receiver_case_32_1140 (m0 m1 m2 m3 : ℕ)
    (_hm0 : m0≤9) (_hm1 : m1≤9) (_hm2 : m2≤9) (_hm3 : m3≤9)
    (_h01 : m0+m1=9+3) (_h12 : m1+m2=9+2)
    (_h23 : m2+m3=9+1) (_h30 : m3+m0=9+2)
    (hg : ∃ x y : ℕ,
      x≤m2 ∧ y≤m3 ∧
      (x=0 ∨ 1+1≤x) ∧ (y=0 ∨ 2+1≤y) ∧
      (x=0 ∨ 2*1+1≤5) ∧ (y=0 ∨ 2*2+1≤5) ∧
      (if 1=2 then (1+1)*((x+y+5-1)/5)
        else (1+1)*((x+5-1)/5)+(2+1)*((y+5-1)/5))≤9-m1 ∧
      (9-m1)*5 ≤ (22-m1-m0)+1*x+2*y)
    (hj : ∃ x y : ℕ,
      x≤m3 ∧ y≤m0 ∧
      (x=0 ∨ 2+1≤x) ∧ (y=0 ∨ 3+1≤y) ∧
      (x=0 ∨ 2*2+1≤6) ∧ (y=0 ∨ 2*3+1≤6) ∧
      (if 2=3 then (2+1)*((x+y+6-1)/6)
        else (2+1)*((x+6-1)/6)+(3+1)*((y+6-1)/6))≤9-m2 ∧
      (9-m2)*6 ≤ (22-m2-m1)+2*x+3*y) : False := by
  obtain ⟨x,y,hg⟩:=hg
  obtain ⟨X,Y,hj⟩:=hj
  norm_num at hg hj
  omega

theorem b9_c17_receiver_case_33_1140 (m0 m1 m2 m3 : ℕ)
    (_hm0 : m0≤9) (_hm1 : m1≤9) (_hm2 : m2≤9) (_hm3 : m3≤9)
    (_h01 : m0+m1=9+3) (_h12 : m1+m2=9+3)
    (_h23 : m2+m3=9+1) (_h30 : m3+m0=9+1)
    (hg : ∃ x y : ℕ,
      x≤m3 ∧ y≤m0 ∧
      (x=0 ∨ 1+1≤x) ∧ (y=0 ∨ 3+1≤y) ∧
      (x=0 ∨ 2*1+1≤5) ∧ (y=0 ∨ 2*3+1≤5) ∧
      (if 1=3 then (1+1)*((x+y+5-1)/5)
        else (1+1)*((x+5-1)/5)+(3+1)*((y+5-1)/5))≤9-m2 ∧
      (9-m2)*5 ≤ (22-m2-m1)+1*x+3*y)
    (hj : ∃ x y : ℕ,
      x≤m0 ∧ y≤m1 ∧
      (x=0 ∨ 3+1≤x) ∧ (y=0 ∨ 3+1≤y) ∧
      (x=0 ∨ 2*3+1≤7) ∧ (y=0 ∨ 2*3+1≤7) ∧
      (if 3=3 then (3+1)*((x+y+7-1)/7)
        else (3+1)*((x+7-1)/7)+(3+1)*((y+7-1)/7))≤9-m3 ∧
      (9-m3)*7 ≤ (22-m3-m2)+3*x+3*y) : False := by
  obtain ⟨x,y,hg⟩:=hg
  obtain ⟨X,Y,hj⟩:=hj
  norm_num at hg hj
  omega

#print axioms b9_c17_receiver_case_31_1140

#print axioms b9_c17_receiver_case_32_1140

#print axioms b9_c17_receiver_case_33_1140

end RectangularH3.Backwards107
