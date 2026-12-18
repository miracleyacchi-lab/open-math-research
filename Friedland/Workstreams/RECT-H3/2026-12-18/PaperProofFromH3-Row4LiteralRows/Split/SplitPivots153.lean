import SplitAddress153
import TailLift153
import EarlyPacketLadder97

/-! Certified literal donor kernel weights for the split chart.
No kernel relation is assumed: complementary maximal information
produces the charge in the actual ambient tangent construction. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Matrix
noncomputable section

variable {a b c r m s d : ℕ}
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)

theorem donor_charge_of_coordinates (i : Fin r) (j : Fin m → Fin r) (u : Fin s → Fin r)
    (hu : ∀ l, x (u l)=f i) (F : Matrix (Fin b) (Fin (b-s)) ℂ)
    (quot : QuotientSplit (labels y u) F) (spark : Spark (labels y j*F)) (dim : b-s+d=m)
    (pick : Fin d ↪ Fin m) (want : Fin d → ℂ) :
    ∃ w : Fin m → ℂ, (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z ∧
      ∀ p, w (pick p)=want p := by
  obtain ⟨e,he⟩ := packet_pivot_equiv97 dim pick
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := kernel_assignment _ spark e want
  refine ⟨w,from_kernel x y z f i j u hu F quot w hw,fun p => ?_⟩
  rw [← he p]
  exact congrFun hw' p

/-- Core earliest-choice data suffice for an actual pure derivative.
The only incidence check is that all earlier relevant coordinates
are in the fixed full-spark selected set. -/
theorem chart_actual_core_of_pivots (D : SplitAddress a r)
    (i : Fin r) (j : Fin m → Fin r) (u : Fin s → Fin r)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i) (hu : ∀ l, x (u l)=f i)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (quot : QuotientSplit (labels y u) F)
    (spark : Spark (labels y j*F)) (dim : b-s+d=m) (hi : D.tail i=none)
    (pick : Fin d ↪ Fin m) (p : Fin d) (t : ℕ) (V : Coords a)
    (chosen : D.atCore i (j (pick p))=.core t V)
    (cover : ∀ l n T, D.atCore i (j l)=.core n T → n≤t → ∃ q, pick q=l) :
    box (if D.order i<t then D.ink i else V) (y (j (pick p))) (z i) ∈
      splitActual x y z f D.center D.slope D.velocity := by
  obtain ⟨w,hw,hv⟩ := donor_charge_of_coordinates x y z f i j u hu F quot spark dim pick
    (fun q => if q=p then 1 else 0)
  apply genuine_core_row y z D.center D.slope D.velocity x f (D.power_gt (D.packet i))
    i j (D.ink i) V (fun l => D.atCore i (j l)) ho hf w hw (D.core_eval i hi)
    (fun l => D.core_fit i (j l)) (pick p) chosen
  · rw [hv,if_pos rfl]
  · intro l n T hlos hn hne
    obtain ⟨q,rfl⟩ := cover l n T hlos hn
    rw [hv,if_neg (fun he => hne (congrArg pick he))]

/-- A single earlier tail from the same literal chart, without an
assumed isolated kernel row. -/
theorem chart_actual_tail_of_pivots (D : SplitAddress a r)
    (i : Fin r) (j : Fin m → Fin r) (u : Fin s → Fin r)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i) (hu : ∀ l, x (u l)=f i)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (quot : QuotientSplit (labels y u) F)
    (spark : Spark (labels y j*F)) (dim : b-s+d=m) (h : ℕ) (hi : D.tail i=some h)
    (pick : Fin d ↪ Fin m) (p : Fin d) (t : ℕ) (U : Coords a) (hth : t<h)
    (chosen : D.atTail i (j (pick p))=.tail t U)
    (cover : ∀ l n T, D.atTail i (j l)=.tail n T → n≤t → ∃ q, pick q=l) :
    box U (y (j (pick p))) (z i) ∈ splitActual x y z f D.center D.slope D.velocity := by
  obtain ⟨w,hw,hv⟩ := donor_charge_of_coordinates x y z f i j u hu F quot spark dim pick
    (fun q => if q=p then 1 else 0)
  obtain ⟨hh0,hh⟩ := D.tail_bounds i h hi
  have hP : 0<D.power (D.packet i) := lt_of_le_of_lt (Nat.zero_le _) (D.power_gt _)
  apply genuine_earlier_tail x y z f D.center D.slope D.velocity hP hh0 hh hth
    i j (D.ink i) U (fun l => D.atTail i (j l)) ho hf w hw (D.tail_eval i h hi)
    (fun l => D.tail_fit i (j l) h hi) (pick p) chosen
  · rw [hv,if_pos rfl]
  · intro l n T hlos hn hne
    obtain ⟨q,rfl⟩ := cover l n T hlos hn
    rw [hv,if_neg (fun he => hne (congrArg pick he))]

/-- Prescribed core-combination coordinates from an actual donor
kernel. Earlier tails are set to zero on the full selected coordinate
set; the same chosen vector gives the projected combination. -/
theorem chart_projected_combination_of_pivots {k : ℕ} (D : SplitAddress a r)
    (i : Fin r) (j : Fin m → Fin r) (u : Fin s → Fin r) (g : Fin a)
    (ho : ∀ l, x (j l)=x i) (hf : ∀ l, f (j l)=f i) (hu : ∀ l, x (u l)=f i)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (quot : QuotientSplit (labels y u) F)
    (spark : Spark (labels y j*F)) (dim : b-s+d=m) (h : ℕ) (hi : D.tail i=some h)
    (paint : D.ink i=axis g) (pick : Fin d ↪ Fin m) (want : Fin d → ℂ)
    (cover : ∀ l n T, D.atTail i (j l)=.tail n T → n<h → ∃ q, pick q=l ∧ want q=0)
    (G : Matrix (Fin b) (Fin k) ℂ) :
    ∃ w : Fin m → ℂ, (∀ p, w (pick p)=want p) ∧
      ∃ Y : Coords b, box (axis g) Y (z i) ∈ splitActual x y z f D.center D.slope D.velocity ∧
        vecMul Y G = ∑ l, coreWeight (D.atTail i (j l)) (w l) • vecMul (y (j l)) G := by
  obtain ⟨w,hw,hv⟩ := donor_charge_of_coordinates x y z f i j u hu F quot spark dim pick want
  obtain ⟨hh0,hh⟩ := D.tail_bounds i h hi
  have hP : 0<D.power (D.packet i) := lt_of_le_of_lt (Nat.zero_le _) (D.power_gt _)
  have he := D.tail_eval i h hi
  rw [paint] at he
  refine ⟨w,hv,genuine_projected_core x y z f D.center D.slope D.velocity hP hh0 hh
    i j g (fun l => D.atTail i (j l)) ho hf w hw he (fun l => D.tail_fit i (j l) h hi) ?_ G⟩
  intro l n T hlos hn
  obtain ⟨q,rfl,hq⟩ := cover l n T hlos hn
  rw [hv,hq]

#print axioms chart_actual_core_of_pivots
#print axioms chart_actual_tail_of_pivots
#print axioms chart_projected_combination_of_pivots
end
end RectangularH3.SmallWide.Split153
