import ShortSiteMasks131
import ShortPhysicalWitness131
import ShortOwnerParams131
import FourierMainCount131

/-! The short-width nonintegral branch's local witness, with only
dimension, slot-count, and budget inequalities as inputs. -/
namespace RectangularH3.FortyEight.FourierShort
open RectangularH3.Fourier130
open RectangularH3.FortyEight.Fourier.Main
open RectangularH3.FortyEight.Mixed
open RectangularH3.FortyEight.Mixed.Fourier129
open Matrix MvPolynomial Module
noncomputable section

variable {p q s n a r c : ℕ} {ι : Type*} [DecidableEq ι]
variable {owner : Fin r → ι} {slice : Fin c → ι} {t : ι}

set_option maxHeartbeats 400000 in
theorem short_nonintegral_batch131 [NeZero p] [NeZero q]
    (sliceOrder : Fin p ≃ Slices slice t) (hwidth : p < q) (hroom : p+n*p≤q)
    (ha : n+4≤a) (hs : s≤p)
    (hload : Fintype.card (Labels owner t) ≤ (n+1)*p+s)
    (hlo : (n+1)*p+s ≤ r) (hr : r ≤ a*q)
    (hbudget : ((n+1)*p+s)*q ≤ p*(a*q-r)) :
    ∃ h : Fin r → Fin q, ∃ z : Raw r a q c,
      Function.Injective ((literalBatchV owner slice t h).map
        (eval (supported owner slice z))).mulVec ∧
      (∀ i : Labels owner t, yAt z i.val = basisSecond (h i.val)) := by
  classical
  have hp : 0<p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  let D := addedCount q p s
  have hDmul : D*p ≤ q*(p-s) := Nat.div_mul_le_self _ _
  have hD : D≤q := by
    have he : q*(p-s) ≤ q*p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact (Nat.div_le_div_right he).trans_eq (Nat.mul_div_cancel _ hp)
  have hcor : s*q+D*p ≤ p*q := by
    have he : s*q+q*(p-s) = p*q := by
      rw [mul_comm q, ← Nat.add_mul, Nat.add_sub_cancel' hs]
    omega
  let Tail := Fin (a-(n+4)) → ℂ
  let k := 2+finrank ℂ Tail
  have hk : k = a-(n+1)-1 := by
    dsimp [k,Tail]
    rw [Module.finrank_fin_fun]
    omega
  let T : SqSpace n Tail ≃ₗ[ℂ] (Fin a → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by
      change finrank ℂ (((Fin 4 → ℂ) × (Fin n → ℂ)) × Tail) = _
      simp only [Module.finrank_prod,Module.finrank_fin_fun]
      dsimp [Tail]
      rw [Module.finrank_fin_fun]
      omega)
  let xi := FourierRoot131 p
  let zeta := FourierRoot131 q
  let u := quarter130
  let lam : Fin q → ℂ := shortLambda131 p q
  let wts : Fin p → ℂ := shortWts131 xi zeta u 2 hwidth.le
  let alpha (_ : Fin n) (i : Fin p) : ℂ := i.val
  let own := shortOwn131 (s := s) hwidth.le hroom
  let col := shortCol131 (s := s) hwidth.le hroom
  have hU (j : Fin q) : u*zeta^j.val ≠ 0 := mul_ne_zero quarter_ne_zero130
    (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hL (j : Fin q) : lam j ≠ 0 := short_lambda_ne_zero131 j
  have hG (j : Fin q) : u*zeta^j.val - lam j ≠ 0 := short_gap131 j
  have haI (h : Fin n) : Function.Injective (alpha h) := by
    intro i j he
    apply Fin.ext
    change (i.val : ℂ) = (j.val : ℂ) at he
    exact_mod_cast he
  have hxi : Function.Injective (fun i : Fin p => xi^i.val) :=
    fun i j h => Fin.ext ((root_isPrimitive131 p).pow_inj i.isLt j.isLt h)
  have hze : Function.Injective (fun i : Fin q => zeta^i.val) :=
    fun i j h => Fin.ext ((root_isPrimitive131 q).pow_inj i.isLt j.isLt h)
  have hA (j : Fin q) : ∃ loc : {o : ShortOwner p s n // col o = j} ↪ SiteOwnerIndex (own j),
    ∀ o, paddedSiteOwners (Tail := Tail) (u*zeta^j.val) (lam j) alpha (own j) (loc o) =
      shortOwnerX xi 2 alpha wts o.val :=
    attach_short_sites131 xi zeta u 2 hwidth.le hroom alpha j
  obtain ⟨pre,base,hpre,hmark,hker,hbas⟩ :=
    short_kernel_roster xi zeta u 2 lam alpha wts own col hU hL hG hA
  have hcap : Fintype.card (ShortOwner p s n) = (n+1)*p+s := by
    have hm : Fintype.card (Freq p s) = s := by
      rw [show (Fintype.card (Freq p s)) = (RectangularH3.Fourier129.marked129 p s).card
        from Fintype.card_coe _,marked_card131 hp hs]
    simp only [ShortOwner,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,hm]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have htotal : r ≤ Fintype.card (Fin q × Fin k) + Fintype.card (Freq q D) := by
    have hm : Fintype.card (Freq q D) = D := by
      rw [show (Fintype.card (Freq q D)) = (RectangularH3.Fourier129.marked129 q D).card
        from Fintype.card_coe _,marked_card131 hq hD]
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hm,hk,Nat.mul_comm q]
    exact physical_count hp hs (by omega) hr hbudget
  have huhalf : ‖u‖ ≤ (1/2 : ℝ) := by rw [quarter_norm130]; norm_num
  have hw (i : Fin p) (_ : i ∈ RectangularH3.Fourier129.marked129 p s) :
      wts i ≠ 0 ∧ wts i ≠ 1 ∧ ‖u*wts i/(wts i-1)‖ ≤ (1/2 : ℝ) :=
    short_eta_guards131 (e := p) (b := q) (Fin.castLE hwidth.le i)
  have hI := genuine_short_independent (k := k) (d := D)
    (root_isPrimitive131 p).pow_eq_one (root_isPrimitive131 q).pow_eq_one
    hxi hze hs hD hcor quarter_ne_zero130 huhalf lam 2 wts hw alpha own col base hL hG
    (main_pivot_quarter130 (root_norm131 p) (root_norm131 q)) haI
    (fun j h i hh => short_dummies131 xi 2 hwidth.le hroom j (h,i) hh)
    (fun j h i hh => (shortOwn_some (s := s) hwidth.le hroom j (h,i)).1 hh)
    (short_base_mask131 xi 2 hwidth.le hroom hxi (root_not_dummy130 (root_norm131 p)))
    (short_extra_mask131 xi zeta u 2 hwidth.le hroom (short_eta_injective131 hwidth)) hker hbas
  rw [←hcap] at hlo hload
  obtain ⟨use⟩ := Function.Embedding.nonempty_of_card_le hload
  exact short_local_witness_from_genuine sliceOrder col pre use xi zeta 2 alpha wts base
    T hpre hmark hq hlo htotal hI

#print axioms short_nonintegral_batch131
end
end RectangularH3.FortyEight.FourierShort
