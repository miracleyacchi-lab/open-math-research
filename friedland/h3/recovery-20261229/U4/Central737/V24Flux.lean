import Central737

open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46
namespace RectangularH3.V24Central

set_option maxHeartbeats 1800000

/-- V24 (68) and (81). The same normalized cumulative sum works around the wrap at zero. -/
theorem fluxExact {a b t c r sig A : ℕ} [NeZero a]
    (ha : 13 ≤ a) (hb : 0 < b) (hc : a+b-2+t=c) (hr : expected a b c = r)
    (hs : sig = r*(a+b-2+c)-a*b*c) (mlo : b ≤ 2*(r/a)) (mhi : r/a+1 ≤ b)
    (hA : (a-1)*(2*b+t+a-4)+4*a < a*(A+1))
    (small : b+(2*(r/a)-b)+2 ≤ c) (enough : b+(2*(r/a)-b)+2 ≤ r) :
    let M := balancedOwner100 a r
    let d := thirdDegree100 a b r
    let N := finRotate a
    ∃ base : Fin a → ℕ, (∀ i, base i ≤ A) ∧
      (∃ p : Fin a, ∀ i, (base i:ℤ) = original_C68 a b t r sig i.val - original_C68 a b t r sig p.val) ∧
      ∀ i, M i * d i + base (N.symm i) + (r - b - d (N i)) =
        (b-M (N (N i)))*(c-b-d (N i)) + base i + balancedOwner100 a sig (N (N i)) := by
  intro M d N
  have pa : 0<a := by omega
  have ce : (c:ℤ) = a+(b:ℤ)-2+t := by omega
  have se : (sig:ℤ) = (r:ℤ)*(a+(b:ℤ)-2+(a+(b:ℤ)-2+t))-a*(b:ℤ)*(a+(b:ℤ)-2+t) := by
    obtain ⟨hl,_⟩ := native_rank_slack_738 a b c (by omega) hb
    rw [hr] at hl
    rw [hs,Nat.cast_sub hl,←ce]
    push_cast [show 2≤a+b by omega]
    ring
  obtain ⟨cyc,span⟩ := actual_same_C68_is_cyclic_and_has_81 a b t r sig (by omega) se
    (by omega) (by omega) (by omega)
  let C := original_C68 a b t r sig
  let F (i : Fin a) := C i.val
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  let base (i : Fin a) := (F i-F p).toNat
  have bc (i : Fin a) : (base i : ℤ) = F i-F p := Int.toNat_of_nonneg (sub_nonneg.mpr (hp i (Finset.mem_univ _)))
  have bj (j : ℕ) : (base (Fin.ofNat a j) : ℤ) = C j-F p := by
    rw [bc]
    change C (j%a) - F p = _
    rw [native_periodic_reduce738 pa C cyc]
  refine ⟨base,?_,⟨p,bc⟩,?_⟩
  · intro i
    have v := span i.val p.val
    change (a:ℤ)*(F i-F p) ≤ _ at v
    have lt : ((a:ℤ)-1)*(2*b+t+(a:ℤ)-4)+4*a < (a:ℤ)*((A:ℤ)+1) := by
      zify [show 1 ≤ a by omega,show 4≤2*b+t+a by omega] at hA
      exact hA
    rw [←bc] at v
    have := lt_of_le_of_lt v lt
    have := lt_of_mul_lt_mul_left this (show (0:ℤ) ≤ a by omega)
    omega
  · intro i
    have mb (x : Fin a) : r/a ≤ M x ∧ M x ≤ r/a+1 := balanced_owner_bounds100 pa _
    have dc (x : Fin a) : (d x:ℤ) = (M x:ℤ)+M (N x)-b := by
      change ((M x + M (N x) - b : ℕ):ℤ) = _
      have := mb x
      have := mb (N x)
      rw [Nat.cast_sub (by omega),Nat.cast_add]
    have du : d (N i) ≤ 2*(r/a)-b+2 := by
      have := dc (N i)
      have := mb (N i)
      have := mb (N (N i))
      omega
    have mh : M (N (N i)) ≤ b := (mb _).2.trans mhi
    have er : d (N i) ≤ r-b := by omega
    have ec : d (N i) ≤ c-b := by omega
    let j := (N.symm i).val
    have je : Fin.ofNat a j = N.symm i := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (N.symm i).isLt
    have ij : Fin.ofNat a (j+1) = i := by
      rw [← original_ruler_rotate_fin738,je]
      exact N.apply_symm_apply _
    have i1 : Fin.ofNat a (j+1+1) = N i := by rw [←original_ruler_rotate_fin738,ij]
    have i2 : Fin.ofNat a (j+1+2) = N (N i) := by rw [←original_ruler_rotate_fin738 a (j+1+1),i1]
    have diff : (base i:ℤ) = base (N.symm i) + actual_k2_flux68 a b t r sig (j+1) := by
      have l := bj (j+1)
      have q := bj j
      rw [ij] at l
      rw [je] at q
      rw [l,q]
      unfold C
      rw [original_C68.eq_2]
      ring
    rw [original_signed_flux_equals_S_minus_Z738] at diff
    unfold native_S738 native_Zplus2_738 at diff
    simp only [←ruler_fin_value738,ij,i1,i2,←ce] at diff
    change (base i:ℤ) = base (N.symm i) + ((M i:ℤ)*(M i+(M (N i):ℤ)-b) -
      (((b:ℤ)-M (N (N i)))*(c-(b:ℤ)-(M (N i)+(M (N (N i)):ℤ)-b))-
      (r-(b:ℤ)-(M (N i)+(M (N (N i)):ℤ)-b)) + balancedOwner100 a sig (N (N i)))) at diff
    rw [←dc,←dc] at diff
    zify [mh,er,ec,show b≤r by omega,show b≤c by omega]
    linarith only [diff]

theorem fluxBox {a b t c r sig A : ℕ} [NeZero a]
    (ha : 13 ≤ a) (hb : 0 < b) (hc : a+b-2+t=c) (hr : expected a b c = r)
    (hs : sig = r*(a+b-2+c)-a*b*c) (mlo : b ≤ 2*(r/a)) (mhi : r/a+1 ≤ b)
    (hA : (a-1)*(2*b+t+a-4)+4*a < a*(A+1))
    (small : b+(2*(r/a)-b)+2 ≤ c) (enough : b+(2*(r/a)-b)+2 ≤ r) :
    let M := balancedOwner100 a r
    let d := thirdDegree100 a b r
    let N := finRotate a
    ∃ base : Fin a → ℕ, (∀ i, base i ≤ A) ∧
      ∀ i, M i * d i + base (N.symm i) + (r - b - d (N i)) =
        (b-M (N (N i)))*(c-b-d (N i)) + base i + balancedOwner100 a sig (N (N i)) := by
  obtain ⟨base,bd,_,fl⟩ := fluxExact ha hb hc hr hs mlo mhi hA small enough
  exact ⟨base,bd,fl⟩
end RectangularH3.V24Central
