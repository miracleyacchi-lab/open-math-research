import ShortPlateau

/-!
# Direct enumeration of short-axis seeds (no width sweep)

Fix the first axis, the gap u=c−b, and a base width e of the chosen
parity. If b=e+2k then the critical rank has the form τ+ak with
0≤τ≤R(e). For that same offset, the first usable k is a single
natural-number ceiling division. The geometric step remains separate.
-/

namespace RectangularH3.ShortPlateau
open scoped Nat

def firstTick (W w s : ℕ) : ℕ := (W-w*s) ⌈/⌉ (4*s)

theorem firstTick_iff {W w s k : ℕ} (hs : 0 < s) :
    firstTick W w s ≤ k ↔ W ≤ (w+4*k)*s := by
  unfold firstTick
  rw [ceilDiv_le_iff_le_mul (Nat.mul_pos (by decide) hs),Nat.add_mul]
  have he : 4*k*s = 4*s*k := by ring
  rw [he]
  omega

theorem rank_step_iter {a u e : ℕ} (hu : u+2 < a) (k : ℕ) :
    expected a (e+2*k) (e+2*k+u) ≤ expected a e (e+u)+a*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : e+2*(k+1) = e+2*k+2 := by omega
    rw [h₁]
    have h₂ := step_le a (e+2*k) u hu
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem offset_shift (a u e t k : ℕ) :
    slope a (e+2*k) u (t+a*k) = slope a e u t := by
  unfold slope
  push_cast
  ring

theorem width_tick (a u e k : ℕ) :
    width a (e+2*k) u = width a e u + 4*(k : ℤ) := by
  unfold width
  push_cast
  ring

theorem offset_rank {a u e k : ℕ} (hu : u+2 < a) (he : a ≤ e) :
    ∃ t, t ≤ expected a e (e+u) ∧
      expected a (e+2*k) (e+2*k+u)=t+a*k ∧ 0 < slope a e u t := by
  let b := e+2*k
  let r := expected a b (b+u)
  have hW := (expected_le_iff a b u r hu).1 (le_refl _)
  have hs : 0 < slope a b u r :=
    pos_of_mul_pos_right (lt_of_lt_of_le (weight_pos hu) hW) (width_pos hu).le
  have heD : D a u ≤ 2*e := by unfold D; omega
  have hprod : (a : ℤ)*(D a u : ℤ) ≤ 2*(a : ℤ)*e := by
    have hx : (D a u : ℤ) ≤ 2*(e : ℤ) := by exact_mod_cast heD
    calc
      (a : ℤ)*(D a u : ℤ) ≤ (a : ℤ)*(2*(e : ℤ)) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by ring
  have hr : a*k ≤ r := by
    have hm : 4*(r : ℤ)+(a : ℤ)*D a u-2*(a : ℤ)*e-4*((a*k : ℕ):ℤ) =
        slope a b u r := by
      unfold slope b
      push_cast
      ring
    omega
  have heq : r = (r-a*k)+a*k := by omega
  refine ⟨r-a*k,?_,heq,?_⟩
  · have := rank_step_iter (e:=e) hu k
    change r ≤ _ at this
    omega
  · rw [← offset_shift a u e (r-a*k) k,← heq]
    exact hs

theorem tick_rank_iff {a u e k t : ℕ} (hu : u+2 < a) (hs : 0 < slope a e u t) :
    expected a (e+2*k) (e+2*k+u) ≤ t+a*k ↔
      firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat ≤ k := by
  rw [firstTick_iff (by omega),expected_le_iff _ _ _ _ hu,offset_shift,width_tick]
  have hW : weight a u = ((a*D a u*J a u : ℕ):ℤ) := by
    unfold weight
    push_cast
    rfl
  have hw : width a e u = ((2*e+J a u : ℕ):ℤ) := by
    unfold width
    push_cast
    rfl
  have hcast : ((slope a e u t).toNat : ℤ) = slope a e u t := Int.toNat_of_nonneg hs.le
  rw [hW,hw,← hcast]
  exact_mod_cast Iff.rfl

/-- Each actual offset has its first critical representative at the width
computed by one ceiling division. There is no scan through larger widths. -/
theorem direct_seed {a u e k : ℕ} (hu : u+2 < a) (he : a ≤ e) :
    ∃ t ≤ expected a e (e+u), 0 < slope a e u t ∧
      let k₀ := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
      k₀ ≤ k ∧ ∀ j, k₀ ≤ j → j ≤ k →
        expected a (e+2*j) (e+2*j+u) = t+a*j := by
  obtain ⟨t,ht,htk,hs⟩ := offset_rank (e:=e) (k:=k) hu he
  let k₀ := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
  have hk₀ : k₀ ≤ k := (tick_rank_iff hu hs).1 htk.le
  refine ⟨t,ht,hs,hk₀,?_⟩
  intro j hj₀ hj
  have hj' : expected a (e+2*j) (e+2*j+u) ≤ t+a*j := (tick_rank_iff hu hs).2 hj₀
  have hjk := rank_step_iter (e:=e+2*j) hu (k-j)
  have heq : e+2*j+2*(k-j) = e+2*k := by omega
  rw [heq,htk] at hjk
  have hp : a*k = a*j+a*(k-j) := by rw [← Nat.mul_add]; congr 1; omega
  omega

/-- A symbolic width lift and only one candidate per offset suffice. The seed
proof need not cover candidates whose relative rank is not critical. -/
theorem all_widths_direct {a u b : ℕ} (hu : u+2<a) (hb : a≤b)
    (seeds : ∀ e t, (e=a ∨ e=a+1) → t≤expected a e (e+u) →
      0 < slope a e u t →
      let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
      expected a (e+2*j) (e+2*j+u)=t+a*j → SpanAt a (e+2*j) (e+2*j+u))
    (lift : ∀ w, a≤w → expected a (w+2) (w+2+u)=expected a w (w+u)+a →
      SpanAt a w (w+u) → SpanAt a (w+2) (w+2+u)) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  let e := a+(b-a)%2
  let k := (b-a)/2
  have he : a≤e := by dsimp [e]; omega
  have he' : e=a ∨ e=a+1 := by dsimp [e]; omega
  have hb' : b=e+2*k := by dsimp [e,k]; omega
  obtain ⟨t,ht,ht',hk,hR⟩ := direct_seed (e:=e) (k:=k) hu he
  let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
  change j≤k at hk
  have hseed : SpanAt a (e+2*j) (e+2*j+u) := seeds e t he' ht ht' (hR j le_rfl hk)
  have hall (m : ℕ) (hm : j+m≤k) : SpanAt a (e+2*(j+m)) (e+2*(j+m)+u) := by
    induction m with
    | zero => simpa using hseed
    | succ m ih =>
      have hj : j+m≤k := by omega
      have hw : e+2*(j+(m+1))=e+2*(j+m)+2 := by omega
      have hA := hR (j+m) (by omega) hj
      have hB := hR (j+(m+1)) (by omega) hm
      have hs : expected a (e+2*(j+m)+2) (e+2*(j+m)+2+u) =
          expected a (e+2*(j+m)) (e+2*(j+m)+u)+a := by
        rw [hw] at hB
        rw [hA,hB,show j+(m+1)=(j+m)+1 by omega,Nat.mul_add,Nat.mul_one]
        omega
      rw [hw]
      exact lift _ (by omega) hs (ih hj)
  have hw := hall (k-j) (by omega)
  rw [show j+(k-j)=k by omega,← hb'] at hw
  exact grid_of_complex hw

theorem short_strict_of_gap {a b u : ℕ} (ha : 4≤a) (hb : a≤b)
    (hu : 0<u) (hgap : u+2<a) : Strict a b (b+u) := by
  refine ⟨ha,hb,by omega,?_⟩
  have hprod : (a-1)*(b-1)=(a-2)*(b-2)+(a-2)+(b-2)+1 := by
    have ha' : a-1=(a-2)+1 := by omega
    have hb' : b-1=(b-2)+1 := by omega
    rw [ha',hb']
    ring
  have hmin : 2*2≤(a-2)*(b-2) := Nat.mul_le_mul (by omega) (by omega)
  unfold Upper
  omega

#print axioms short_strict_of_gap
#print axioms firstTick_iff
#print axioms direct_seed
#print axioms all_widths_direct

end RectangularH3.ShortPlateau
