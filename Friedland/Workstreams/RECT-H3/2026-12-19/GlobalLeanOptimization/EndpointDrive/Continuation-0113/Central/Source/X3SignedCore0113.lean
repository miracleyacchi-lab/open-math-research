import V21CyclicAvoid2320
import Mathlib.Tactic.Ring

namespace RectangularH3.V21Windows

/-- X.3's J; the outer subtraction is over ℤ, including when the floor is <3. -/
def x3J0113 (a GN GD : ℤ) : ℤ := max 0 (a*GN-3*GD)/(a*GD)-3

theorem x3_J_sound0113 {a GN GD m d : ℤ}
    (hd : 0<a*GD) (hG : 3*GD≤a*GN)
    (h : a*GN-3*GD < (m-2*d+3)*(a*GD)) :
    x3J0113 a GN GD ≤ m-2*d := by
  unfold x3J0113
  rw [max_eq_right (by omega : 0≤a*GN-3*GD)]
  have hb := (Int.ediv_lt_iff_lt_mul hd).mpr h
  omega

theorem x3_zero_shift_budget0113 {a GN GD m d g : ℤ}
    (hd : 0<a*GD)
    (hg : (g+3)*(a*GD)+3*GD ≤ a*GN)
    (h : a*GN-3*GD < (m-2*d+3)*(a*GD)) :
    g≤m-2*d := by
  have hp : (g+3)*(a*GD)<(m-2*d+3)*(a*GD) := by omega
  have hh := Int.lt_of_mul_lt_mul_right hp (le_of_lt hd)
  omega

/-- One eventual shift may avoid the entire forbidden remainder interval
for all donors. Here w≥0 is the actual rectangular maximum w*, not a
signed remainder or an input bit. -/
theorem x3_shared_shift0113 {a D w : ℕ}
    (hbudget : a*w<D) (offset width : Fin a → ℕ) (hw : ∀ i,D≤width i) :
    ∃ z : Fin D, ∀ i, ¬ (1≤(offset i+z.val)%width i ∧
      (offset i+z.val)%width i≤w) := by
  classical
  let bad (i : Fin a) := Finset.univ.filter (fun z : Fin D =>
    1≤(offset i+z.val)%width i ∧ (offset i+z.val)%width i≤w)
  have hb (i : Fin a) : (bad i).card≤w := by
    have hh : (bad i).card≤(Finset.Icc (1:ℤ) (w:ℤ)).card := by
      apply Finset.card_le_card_of_injOn (fun z : Fin D => ((offset i+z.val)%width i : ℤ))
      · intro z hz
        have h := (Finset.mem_filter.mp hz).2
        apply Finset.mem_Icc.mpr
        change (1:ℤ)≤((offset i+z.val)%width i : ℤ) ∧ ((offset i+z.val)%width i : ℤ)≤w
        exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
      · exact (shifted_residue_injective2320 (hw i) (offset i)).injOn
    simpa [Int.card_Icc] using hh
  by_contra! hn
  have hu : (Finset.univ : Finset (Fin D)) ⊆ Finset.univ.biUnion bad := by
    intro z _
    obtain ⟨i,hi⟩ := hn z
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hcard : D≤∑ i,(bad i).card := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_le_card hu).trans Finset.card_biUnion_le
  have hsum : (∑ i,(bad i).card)≤a*w := by
    calc
      _ ≤ ∑ _i : Fin a, w := Finset.sum_le_sum (fun i _ => hb i)
      _ = a*w := by rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ,Fintype.card_fin]
  omega

/-- 8.37 gives p=M-q-e, with e=1 for nonzero remainder. Failure of
(74)'s extra row inequality lies in the integer prefix of w* tested above. -/
theorem x3_remainder_exception0113 {m M d q g LB w r : ℤ}
    (hM : m≤M) (hq : q≤g) (hLB : LB≤m-2*d)
    (hw : w=max 0 (g-LB)) (hr : 0<r)
    (hf : M-q-1 < 2*d-r) :
    1≤r ∧ r≤w := by
  rw [hw]
  have h := le_max_right 0 (g-LB)
  omega

theorem x3_small_quotient0113 {A D D0 D1 d y z : ℤ}
    (h0 : 0<D0) (hD0 : D0≤d) (hD1 : D≤D1)
    (hy : 0≤y) (hA : y≤A) (hz : 0≤z) (hzD : z<D) :
    0≤(y+z)/d ∧ (y+z)/d≤(A+D1-1)/D0 := by
  have hd : 0<d := by omega
  have hq : 0≤(y+z)/d := Int.ediv_nonneg (by omega) (by omega)
  have hh := (Int.le_ediv_iff_mul_le hd).mp (le_refl ((y+z)/d))
  have hmul := mul_le_mul_of_nonneg_left hD0 hq
  exact ⟨hq,(Int.le_ediv_iff_mul_le h0).mpr (by omega)⟩

/-- Exact signed (87) margin and both exceptions in (X1). No positive
part is replaced by saturating subtraction. -/
theorem x3_receiver_margins0113 {a K ell d r q e delta
    p B m1 g d0 d1 k1 l1 D1 v w : ℤ}
    (hK1 : K≤k1) (hell : 0≤ell) (hEll : ell≤l1)
    (hd : d0≤d) (hq : 0≤q ∧ q≤g) (he : 0≤e ∧ e≤1) (hr : 0≤r ∧ r≤d1-1)
    (hv : v≤delta) (hw : w≤delta-(a-3)*K)
    (hw1 : D1+1≤w) (hw0 : 0≤w)
    (hv1 : m1+1+(g+1)*l1≤v)
    (hv2 : d1-1+g*max 0 (k1-d0-1)+k1-1≤v)
    (hk1 : 1≤k1) (hB : 0≤B ∧ B≤g+1) (hp : p≤m1+1)
    (hpK : p-K≤D1+1) :
    0≤delta-r-q*(K-d-1)-e*(K-r-1) ∧ (a-3)*K≤delta ∧
      (a-4)*K+p≤delta ∧ p+B*ell≤delta := by
  have hmax : 0≤max 0 (k1-d0-1) := le_max_left _ _
  have hmax' : K-d-1≤max 0 (k1-d0-1) := (by omega : K-d-1≤k1-d0-1).trans (le_max_right _ _)
  have hq' : q*(K-d-1)≤g*max 0 (k1-d0-1) :=
    (mul_le_mul_of_nonneg_left hmax' hq.1).trans (mul_le_mul_of_nonneg_right hq.2 hmax)
  have he' : e*(K-r-1)≤k1-1 :=
    (mul_le_mul_of_nonneg_left (by omega : K-r-1≤k1-1) he.1).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he.2 (by omega : 0≤k1-1))
  have hB' : B*ell≤(g+1)*l1 := mul_le_mul hB.2 hEll hell (by omega)
  rw [show (a-4)*K+p=(a-3)*K+(p-K) by ring]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms x3_J_sound0113
#print axioms x3_zero_shift_budget0113
#print axioms x3_shared_shift0113
#print axioms x3_remainder_exception0113
#print axioms x3_small_quotient0113
#print axioms x3_receiver_margins0113

end RectangularH3.V21Windows
