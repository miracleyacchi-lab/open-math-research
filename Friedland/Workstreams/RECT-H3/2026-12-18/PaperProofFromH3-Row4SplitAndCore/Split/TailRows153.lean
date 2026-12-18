import SplitLocal153
import TailSecants153

/-! A literal tail evaluation in the shared split family.  The
normalized row keeps earlier-tail coordinates and the common core
combination with their correct colors.  This theorem produces row
membership in the genuine ambient limit space, not just a model row. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Filter Topology
noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

inductive TailRole (a : ℕ) where
  | skip
  | core (coefficient : ℂ → ℂ) (paint : ℂ → Coords a)
  | tail (number : ℕ) (paint : Coords a)

variable (y : ListOf r b) (z : ListOf r c)
variable (center : Fin r → ℂ) (slope : ℂ → ℂ → Fin r → ℂ) (velocity : ℂ → ℂ → ListOf r a)

def RoleFits (P q h : ℕ) (i j : Fin r) (role : TailRole a) : Prop :=
  match role with
  | .skip => j=i ∨ center j≠center i
  | .core B V =>
    center j=center i ∧
      (∀ ρ τ, slope ρ τ j = τ^(P*q)*B ρ) ∧
      (∀ ρ τ, velocity ρ τ j = τ^(q+1) • V ρ)
  | .tail n V =>
    0<n ∧ n≤q ∧ n≠h ∧ center j=center i ∧
      (∀ ρ τ, slope ρ τ j = τ^(tailExp P q n)*1) ∧
      (∀ ρ τ, velocity ρ τ j = τ^n • V)

def TailEvalFits (P q h : ℕ) (i : Fin r) (W : Coords a) : Prop :=
  (∀ ρ τ, slope ρ τ i = τ^(tailExp P q h)*1) ∧
  (∀ ρ τ, velocity ρ τ i = τ^h • W)

def roleOutput (h t : ℕ) (i j : Fin r) (W : Coords a) (role : TailRole a) : Ambient a b c :=
  match role with
  | .skip => 0
  | .core _ _ => if t=h then box W (y j) (z i) else 0
  | .tail n V => if n<h ∧ t=n then -box V (y j) (z i) else 0

theorem eventual_slope_gap (u v : ℕ) (A B : ℂ) (hd0 : slopeLead u v A B 0 ≠ 0) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), τ^v*B≠τ^u*A := by
  have hlim : Tendsto (slopeLead u v A B) (𝓝[≠] (0 : ℂ)) (𝓝 (slopeLead u v A B 0)) :=
    ((punctured_tendsto.pow _).mul tendsto_const_nhds).sub
      ((punctured_tendsto.pow _).mul tendsto_const_nhds)
  filter_upwards [punctured_ne_zero,hlim.eventually_ne hd0] with τ hτ hD
  have fact (n m : ℕ) (h : m≤n) : τ^n = τ^m*τ^(n-m) := by
    rw [← pow_add,Nat.add_sub_of_le h]
  apply sub_ne_zero.mp
  rw [fact v (min u v) (min_le_right ..),fact u (min u v) (min_le_left ..)]
  change τ^(min u v)*τ^(v-min u v)*B - τ^(min u v)*τ^(u-min u v)*A ≠ 0
  rw [mul_assoc,mul_assoc,← mul_sub]
  exact mul_ne_zero (pow_ne_zero _ hτ) hD

theorem role_local_gap {P q h : ℕ} (hP : 0<P) (hh0 : 0<h) (hh : h≤q)
    (i j : Fin r) (W : Coords a) (role : TailRole a)
    (ev : TailEvalFits slope velocity P q h i W)
    (fit : RoleFits center slope velocity P q h i j role) (ρ : ℂ) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), j=i ∨ center j≠center i ∨ slope ρ τ j≠slope ρ τ i := by
  cases role with
  | skip =>
    exact Eventually.of_forall fun _ => fit.elim Or.inl (fun hn => Or.inr (Or.inl hn))
  | core B V =>
    obtain ⟨_,hs,_⟩ := fit
    have hv : tailExp P q h<P*q := Nat.mul_lt_mul_of_pos_left (by omega) hP
    have hn : slopeLead (tailExp P q h) (P*q) 1 (B ρ) 0 ≠ 0 := by
      simp [slopeLead,min_eq_left hv.le,zero_pow (Nat.sub_ne_zero_of_lt hv)]
    exact (eventual_slope_gap _ _ _ _ hn).mono fun τ ht =>
      Or.inr (Or.inr (by rwa [hs,ev.1]))
  | tail n V =>
    obtain ⟨_,hn,hn',_,hs,_⟩ := fit
    have hd : slopeLead (tailExp P q h) (tailExp P q n) 1 1 0 ≠ 0 := by
      rcases lt_or_gt_of_ne hn' with hh' | hh'
      · have hv : tailExp P q h<tailExp P q n := Nat.mul_lt_mul_of_pos_left (by omega) hP
        simp [slopeLead,min_eq_left hv.le,zero_pow (Nat.sub_ne_zero_of_lt hv)]
      · have hv : tailExp P q n<tailExp P q h := Nat.mul_lt_mul_of_pos_left (by omega) hP
        simp [slopeLead,min_eq_right hv.le,zero_pow (Nat.sub_ne_zero_of_lt hv)]
    exact (eventual_slope_gap _ _ _ _ hd).mono fun τ ht =>
      Or.inr (Or.inr (by rwa [hs,ev.1]))

/-- All tail-case terms refer to a common slope, velocity and center
family; values with insufficient valuation must literally have
coefficient zero in the same charge, not be omitted at a receiver. -/
theorem role_limit {P q h t : ℕ} (hP : 0<P) (hh0 : 0<h) (hh : h≤q) (hth : t≤h)
    (i j : Fin r) (W : Coords a) (role : TailRole a) (w : ℂ)
    (ev : TailEvalFits slope velocity P q h i W)
    (fit : RoleFits center slope velocity P q h i j role)
    (early_zero : ∀ n V, role=.tail n V → n<t → w=0) (ρ : ℂ) :
    Tendsto (fun τ => (τ^(tailExp P q h)/τ^t) •
      w • innerDrift y z (slope ρ τ) (velocity ρ τ) center i j)
      (𝓝[≠] (0 : ℂ)) (𝓝 (w • roleOutput y z h t i j W role)) := by
  classical
  have fit_eq (e wexp : ℕ) (B : ℂ) (V : Coords a)
      (hd : center j=center i)
      (hs : ∀ τ, slope ρ τ j=τ^e*B) (hv : ∀ τ, velocity ρ τ j=τ^wexp • V)
      (τ : ℂ) :
      (τ^(tailExp P q h)/τ^t) • w • innerDrift y z (slope ρ τ) (velocity ρ τ) center i j =
        w • normalizedMonomial (tailExp P q h) t (tailExp P q h) e h wexp 1 B
          (box W (y j) (z i)) (box V (y j) (z i)) τ := by
    rw [innerDrift,if_pos hd,drift,ev.1,ev.2,hs,hv,box_sub,box_smul,box_smul]
    unfold normalizedMonomial
    rw [smul_comm (τ^(tailExp P q h)/τ^t) w]
  cases role with
  | skip =>
    rcases fit with rfl | hc
    · simp only [roleOutput,innerDrift,if_true,drift,sub_self,inv_zero,zero_smul,smul_zero]
      exact tendsto_const_nhds
    · simp only [roleOutput,innerDrift,if_neg hc,smul_zero]
      exact tendsto_const_nhds
  | core B V =>
    obtain ⟨hd,hs,hv⟩ := fit
    have hm := (tail_core_piece P q h t hP hh0 hh hth (B ρ)
      (box W (y j) (z i)) (box (V ρ) (y j) (z i))).const_smul w
    exact hm.congr' (Eventually.of_forall fun τ => (fit_eq _ _ _ _ hd (hs ρ) (hv ρ) τ).symm)
  | tail n V =>
    obtain ⟨_,hn,hn',hd,hs,hv⟩ := fit
    by_cases hnt : n<t
    · have hz := early_zero n V rfl hnt
      simp only [hz,zero_smul,smul_zero]
      exact tendsto_const_nhds
    rcases lt_or_gt_of_ne hn' with hnh | hhn
    · have hm := (tail_earlier_piece P q h n t hP hnh hh (le_of_not_gt hnt)
        (box W (y j) (z i)) (box V (y j) (z i))).const_smul w
      simp only [roleOutput,hnh,true_and]
      exact hm.congr' (Eventually.of_forall fun τ => (fit_eq _ _ _ _ hd (hs ρ) (hv ρ) τ).symm)
    · have hm := (tail_later_piece P q h n t hP hhn hn hth
        (box W (y j) (z i)) (box V (y j) (z i))).const_smul w
      simp only [roleOutput,hhn.not_gt,false_and,if_false,smul_zero] at ⊢ hm
      exact hm.congr' (Eventually.of_forall fun τ => (fit_eq _ _ _ _ hd (hs ρ) (hv ρ) τ).symm)

variable (x : ListOf r a) (f : ListOf r a)

theorem genuine_tail_row {P q h t : ℕ} (hP : 0<P) (hh0 : 0<h) (hh : h≤q) (hth : t≤h)
    (i : Fin r) (j : J → Fin r) (W : Coords a) (role : J → TailRole a)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i)
    (w : J → ℂ) (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (ev : TailEvalFits slope velocity P q h i W)
    (fit : ∀ l, RoleFits center slope velocity P q h i (j l) (role l))
    (early_zero : ∀ l n V, role l = .tail n V → n<t → w l=0) :
    (∑ l, w l • roleOutput y z h t i (j l) W (role l)) ∈
      splitActual x y z f center slope velocity := by
  apply genuine_double_local x y z f center slope velocity i j ho hf w hw
    (fun _ τ => τ^(tailExp P q h)/τ^t)
    (fun _ l => w l • roleOutput y z h t i (j l) W (role l))
  · exact Eventually.of_forall fun ρ => eventually_all.mpr fun l =>
      role_local_gap center slope velocity hP hh0 hh i (j l) W (role l) ev (fit l) ρ
  · exact Eventually.of_forall fun ρ l =>
      role_limit y z center slope velocity hP hh0 hh hth i (j l) W (role l) (w l) ev (fit l)
        (early_zero l) ρ
  · exact fun _ => tendsto_const_nhds

#print axioms genuine_tail_row
end
end RectangularH3.SmallWide.Split153
