import CoreSecants153

/-! Literal core-evaluation rows in the same two-parameter family as
the tail evaluation.  A selected genuine kernel charge is normalized
once for all receiver components; the unselected higher core and all
tail terms vanish in the stated order of limits. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Filter Topology
noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

inductive CoreRole (a : ℕ) where
  | skip
  | core (order : ℕ) (paint : Coords a)
  | tail (number : ℕ) (paint : Coords a)

variable (y : ListOf r b) (z : ListOf r c)
variable (center : Fin r → ℂ) (slope : ℂ → ℂ → Fin r → ℂ) (velocity : ℂ → ℂ → ListOf r a)

def CoreEvalFits (P q v : ℕ) (i : Fin r) (W : Coords a) : Prop :=
  (∀ ρ τ, slope ρ τ i = τ^(P*q)*slopeAt v ρ) ∧
  (∀ ρ τ, velocity ρ τ i = τ^(q+1) • (ρ^v • W))

def CoreRoleFits (P q v : ℕ) (i j : Fin r) (role : CoreRole a) : Prop :=
  match role with
  | .skip => j=i ∨ center j≠center i
  | .core n V =>
    n≠v ∧ center j=center i ∧
      (∀ ρ τ, slope ρ τ j = τ^(P*q)*slopeAt n ρ) ∧
      (∀ ρ τ, velocity ρ τ j = τ^(q+1) • (ρ^n • V))
  | .tail n V =>
    0<n ∧ n≤q ∧ center j=center i ∧
      (∀ ρ τ, slope ρ τ j = τ^(tailExp P q n)*1) ∧
      (∀ ρ τ, velocity ρ τ j = τ^n • V)

def coreIntermediate (v t : ℕ) (i j : Fin r) (W : Coords a)
    (role : CoreRole a) (w ρ : ℂ) : Ambient a b c :=
  match role with
  | .core n V => normalized v t ρ • w • divided v n (box W (y j) (z i)) (box V (y j) (z i)) ρ
  | _ => 0

theorem core_local_gap {P q v : ℕ} (hP : 0<P)
    (i j : Fin r) (W : Coords a) (role : CoreRole a)
    (ev : CoreEvalFits slope velocity P q v i W)
    (fit : CoreRoleFits center slope velocity P q v i j role) :
    ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      j=i ∨ center j≠center i ∨ slope ρ τ j≠slope ρ τ i := by
  cases role with
  | skip =>
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      fit.elim Or.inl (fun h => Or.inr (Or.inl h))
  | core n V =>
    obtain ⟨hd,_,hs,_⟩ := fit
    refine (slope_separated hd).mono fun ρ hρ => punctured_ne_zero.mono fun τ hτ => ?_
    refine Or.inr (Or.inr ?_)
    rw [hs,ev.1]
    exact fun h => hρ (mul_left_cancel₀ (pow_ne_zero _ hτ) h)
  | tail n V =>
    obtain ⟨hn0,hn,_,hs,_⟩ := fit
    exact Eventually.of_forall fun ρ =>
      (core_tail_gap P q n hP hn0 hn (slopeAt v ρ)).mono fun τ ht =>
        Or.inr (Or.inr (by rwa [hs,ev.1]))

theorem core_inner_limit {P q v t : ℕ} (hP : q<P)
    (i j : Fin r) (W : Coords a) (role : CoreRole a) (w : ℂ)
    (ev : CoreEvalFits slope velocity P q v i W)
    (fit : CoreRoleFits center slope velocity P q v i j role) (ρ : ℂ) :
    Tendsto (fun τ => (normalized v t ρ * (τ^(P*q)/τ^(q+1))) •
      w • innerDrift y z (slope ρ τ) (velocity ρ τ) center i j)
      (𝓝[≠] (0 : ℂ)) (𝓝 (coreIntermediate y z v t i j W role w ρ)) := by
  classical
  cases role with
  | skip =>
    rcases fit with rfl | hd
    · simp only [coreIntermediate,innerDrift,if_true,drift,sub_self,inv_zero,zero_smul,smul_zero]
      exact tendsto_const_nhds
    · simp only [coreIntermediate,innerDrift,if_neg hd,smul_zero]
      exact tendsto_const_nhds
  | core n V =>
    obtain ⟨_,hd,hs,hv⟩ := fit
    have hm := ((inner_core_to_core (P*q) (q+1) v n
      (box W (y j) (z i)) (box V (y j) (z i)) ρ).const_smul w).const_smul (normalized v t ρ)
    refine hm.congr' (Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [mul_smul,smul_comm (τ^(P*q)/τ^(q+1)) w,innerDrift,if_pos hd,
      drift,ev.1,ev.2,hs,hv,box_sub,box_smul,box_smul,box_smul,box_smul]
    rfl
  | tail n V =>
    obtain ⟨hn0,hn,hd,hs,hv⟩ := fit
    have hm := ((inner_core_to_tail P q n hP hn0 hn (slopeAt v ρ)
      (ρ^v • box W (y j) (z i)) (box V (y j) (z i))).const_smul w).const_smul (normalized v t ρ)
    simp only [smul_zero] at hm
    refine hm.congr' (Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [mul_smul,smul_comm (τ^(P*q)/τ^(q+1)) w,innerDrift,if_pos hd,
      drift,ev.1,ev.2,hs,hv,box_sub,box_smul,box_smul,box_smul]
    rfl

variable (x : ListOf r a) (f : ListOf r a)

/-- Isolate the chosen core coordinate after the τ limit.  At the outer
limit every non-target nonzero core entry must be strictly later;
this is precisely the hypothesis furnished by coordinate pivots. -/
theorem genuine_core_row {P q v t : ℕ} (hP : q<P)
    (i : Fin r) (j : J → Fin r) (W V : Coords a) (role : J → CoreRole a)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i)
    (w : J → ℂ) (hw : (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z)
    (ev : CoreEvalFits slope velocity P q v i W)
    (fit : ∀ l, CoreRoleFits center slope velocity P q v i (j l) (role l))
    (sel : J) (chosen : role sel = .core t V) (unit : w sel=1)
    (earlier_zero : ∀ l n T, role l=.core n T → n≤t → l≠sel → w l=0) :
    box (if v<t then W else V) (y (j sel)) (z i) ∈
      splitActual x y z f center slope velocity := by
  classical
  let expected (l : J) := if l=sel then box (if v<t then W else V) (y (j sel)) (z i) else 0
  have hsum : (∑ l, expected l) = box (if v<t then W else V) (y (j sel)) (z i) := by
    simp [expected]
  rw [← hsum]
  apply genuine_double_local x y z f center slope velocity i j ho hf w hw
    (fun ρ τ => normalized v t ρ * (τ^(P*q)/τ^(q+1)))
    (fun ρ l => coreIntermediate y z v t i (j l) W (role l) (w l) ρ) expected
  · have hv (l : J) := core_local_gap center slope velocity (lt_of_le_of_lt (Nat.zero_le q) hP)
      i (j l) W (role l) ev (fit l)
    refine (eventually_all.mpr hv).mono fun ρ hρ =>
      eventually_all.mpr fun l => hρ l
  · exact Eventually.of_forall fun ρ l =>
      core_inner_limit y z center slope velocity hP i (j l) W (role l) (w l) ev (fit l) ρ
  · intro l
    by_cases he : l=sel
    · subst l
      have hne : t≠v := by
        have h := fit sel
        rw [chosen] at h
        exact h.1
      simp only [expected,if_true,chosen,coreIntermediate,unit,one_smul]
      rw [apply_ite (fun Q => box Q (y (j sel)) (z i))]
      exact norm_limit hne.symm _ _
    rw [show expected l=0 from if_neg he]
    cases hrole : role l with
    | skip =>
      simp only [coreIntermediate]
      exact tendsto_const_nhds
    | tail =>
      simp only [coreIntermediate]
      exact tendsto_const_nhds
    | core n T =>
      have hne : n≠v := by
        have h := fit l
        rw [hrole] at h
        exact h.1
      by_cases hn : n≤t
      · have hz := earlier_zero l n T hrole hn he
        simp only [coreIntermediate,hz,zero_smul,smul_zero]
        exact tendsto_const_nhds
      simp only [coreIntermediate]
      have h := (later_zero (lt_of_not_ge hn) hne.symm
        (box W (y (j l)) (z i)) (box T (y (j l)) (z i))).const_smul (w l)
      simp only [smul_zero] at h
      exact h.congr' (Eventually.of_forall fun ρ => smul_comm (w l) (normalized v t ρ) _)

#print axioms genuine_core_row
end
end RectangularH3.SmallWide.Split153
