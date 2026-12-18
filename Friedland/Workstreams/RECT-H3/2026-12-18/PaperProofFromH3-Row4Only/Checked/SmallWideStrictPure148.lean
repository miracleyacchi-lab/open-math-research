import NearScan134

/-! The literal pure donor span was always valid under the head
inequalities. In the strict H3 range those inequalities do not need
the central seam ceiling c+6≤2L. -/
namespace RectangularH3.SmallWide.Near134
open RectangularH3.EarlyTransport46
open scoped BigOperators Nat

theorem strict_head_bounds148 {a b c : ℕ}
    (ha : 12≤a) (hb : 65≤b)
    (hstrict : Strict a b c) (hc₁ : (a+b-2)+5≤c) :
    (∀ g, owners a b c g≤b) ∧
    (∀ g, owners a b c g+owners a b c ((finRotate a).symm g)≤c) ∧
    (∀ g, b≤owners a b c g+owners a b c ((finRotate a).symm g)) := by
  let L := a+b-2
  let D := L+c
  let R := rank a b c
  have he : a+b+c-2 = D := by dsimp [D,L]; omega
  have hD : 0<D := by dsimp [D,L]; omega
  have ha0 : 0<a := by omega
  have hdet : R = (a*b*c) ⌈/⌉ D := by
    change expected a b c = _
    rw [expected,he]
  have hUp {s : ℕ} (h : a*b*c ≤ D*s) : R≤s := by
    rw [hdet]
    exact (ceilDiv_le_iff_le_mul hD).mpr h
  have hfullRank : a*b ≤ 2*R := by
    have h := (ceilDiv_le_iff_le_mul hD).mp (le_of_eq hdet.symm)
    by_contra! hn
    have hn' := Nat.mul_lt_mul_of_pos_left hn hD
    have hDc : D≤2*c := by dsimp [D,L]; omega
    have hp := Nat.mul_le_mul_right (a*b) hDc
    nlinarith
  have hMRank : R≤a*(b-1) := by
    apply hUp
    have hbase : c ≤ L*(b-1) := by
      have hU := hstrict.upper
      unfold Upper at hU
      have hprod : (a-1)*(b-1)≤L*(b-1) :=
        Nat.mul_le_mul_right _ (by dsimp [L]; omega)
      exact (Nat.le_of_lt hU).trans hprod
    have ht : L*(b-1) + c*(b-1) ≤ D*(b-1) := by rw [← Nat.add_mul]
    have hcb : c*(b-1)+c=c*b := by rw [← Nat.mul_succ]; congr 1; omega
    have hb1 : b*c≤D*(b-1) := by nlinarith
    have hm := Nat.mul_le_mul_left a hb1
    nlinarith
  have hheadRank : 2*R<a*c := by
    let q := (a*c-1)/2
    have hDc : D≤2*c := by dsimp [D,L]; omega
    have hDb : 2*b+1≤D := by dsimp [D,L]; omega
    have hfour : 4*c≤a*c := Nat.mul_le_mul_right _ (by omega)
    have hac : 0<a*c := Nat.mul_pos ha0 (by omega)
    have hq : a*c≤2*q+2 := by dsimp [q]; omega
    have hq' : 2*q<a*c := by dsimp [q]; omega
    have ht1 := Nat.mul_le_mul_left D hq
    have ht2 := Nat.mul_le_mul_right (a*c) hDb
    have ht3 : 2*D≤a*c := by omega
    have hupper : R≤q := hUp (by nlinarith)
    omega
  have hHead (g : Fin a) :
      (2*R)/a≤owners a b c g+owners a b c ((finRotate a).symm g) ∧
      owners a b c g+owners a b c ((finRotate a).symm g)≤(2*R)/a+1 := by
    have h := balanced_owner_pair_bounds100 ha0 (R:=R) ((finRotate a).symm g)
    rw [(finRotate a).apply_symm_apply] at h
    simpa only [add_comm (owners a b c g)] using h
  refine ⟨?_,?_,?_⟩
  · intro g
    have hh := (balanced_owner_bounds100 ha0 (R:=R) g).2
    change owners a b c g≤R/a+1 at hh
    have hv := Nat.div_le_div_right (c:=a) hMRank
    rw [Nat.mul_div_cancel_left _ ha0] at hv
    omega
  · intro g
    have hq : (2*R)/a<c := (Nat.div_lt_iff_lt_mul ha0).mpr (by simpa only [mul_comm c a] using hheadRank)
    have hg := (hHead g).2
    omega
  · intro g
    have hq : b≤(2*R)/a := (Nat.le_div_iff_mul_le ha0).mpr (by simpa only [mul_comm b a] using hfullRank)
    exact hq.trans (hHead g).1

/-- The original canonical pure selector extends to the entire strict
width band. A successful check always yields the genuine GridSpan, also
above c=2L−5. Failure still says nothing about the H3 conclusion. -/
theorem grid_of_selectPure_strict148 {n b c : ℕ}
    (ha : 12≤n+1) (hb : 65≤b)
    (hs : Strict (n+1) b c) (hc : ((n+1)+b-2)+5≤c)
    {off : Fin (n+1)} (h : selectPure b c = some off) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  obtain ⟨bm,ct,full⟩ := strict_head_bounds148 ha hb hs hc
  exact grid_of_pure_gate off (selectPure_some h) bm ct full

#print axioms strict_head_bounds148
#print axioms grid_of_selectPure_strict148
end RectangularH3.SmallWide.Near134
