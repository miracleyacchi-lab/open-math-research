import X3SignedCore0113

namespace RectangularH3.V21Windows

/-- Exact V24 (87) margin: r_i is the leading deduction, r_j is the
exceptional donor's correction inside e_j. They need not be equal. -/
theorem x3_distinct_receiver_margins0113 {a K ell dj ri rj qj ej delta
    pj Bj m1 g d0 d1 k1 l1 D1 v w : ℤ}
    (hK1 : K≤k1) (hell : 0≤ell) (hEll : ell≤l1)
    (hd : d0≤dj) (hq : 0≤qj ∧ qj≤g) (he : 0≤ej ∧ ej≤1)
    (hri : ri≤d1-1) (hrj : 0≤rj)
    (hv : v≤delta) (hw : w≤delta-(a-3)*K)
    (hw1 : D1+1≤w) (hw0 : 0≤w)
    (hv1 : m1+1+(g+1)*l1≤v)
    (hv2 : d1-1+g*max 0 (k1-d0-1)+k1-1≤v)
    (hk1 : 1≤k1) (hB : 0≤Bj ∧ Bj≤g+1) (hp : pj≤m1+1)
    (hpK : pj-K≤D1+1) :
    0≤delta-ri-qj*(K-dj-1)-ej*(K-rj-1) ∧ (a-3)*K≤delta ∧
      (a-4)*K+pj≤delta ∧ pj+Bj*ell≤delta := by
  have hmax : 0≤max 0 (k1-d0-1) := le_max_left _ _
  have hmax' : K-dj-1≤max 0 (k1-d0-1) :=
    (by omega : K-dj-1≤k1-d0-1).trans (le_max_right _ _)
  have hq' : qj*(K-dj-1)≤g*max 0 (k1-d0-1) :=
    (mul_le_mul_of_nonneg_left hmax' hq.1).trans (mul_le_mul_of_nonneg_right hq.2 hmax)
  have he' : ej*(K-rj-1)≤k1-1 :=
    (mul_le_mul_of_nonneg_left (by omega : K-rj-1≤k1-1) he.1).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he.2 (by omega : 0≤k1-1))
  have hB' : Bj*ell≤(g+1)*l1 := mul_le_mul hB.2 hEll hell (by omega)
  rw [show (a-4)*K+pj=(a-3)*K+(pj-K) by ring]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms x3_distinct_receiver_margins0113

end RectangularH3.V21Windows
