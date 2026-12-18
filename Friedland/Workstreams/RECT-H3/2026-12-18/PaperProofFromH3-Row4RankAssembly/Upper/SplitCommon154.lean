import SplitAssemble154
import SixOneCommonSurj140

/-! Same-raw-point assembly for paired receivers certified by
polynomialized minors. Per-receiver successful specializations
need not agree; the fixed polynomial formulas, and not the marks
from a local witness, are used on the common point. -/
namespace RectangularH3.SmallWide.Split154
open RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split153 RectangularH3.EarlyTransport46
open Matrix Centered.AmbientCharge MvPolynomial
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}

/-- All of this data is evaluated at the supplied raw middle and
third marks. Only a polynomial-validity argument may change those marks. -/
structure ReceiverReady (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (D : SplitAddress a r)
    (y : ListOf r b) (z : ListOf r c) (g : Fin a) where
  F : Matrix (Fin b) (Fin (b-M g)) ℂ
  G : Matrix (Fin c) (Fin (c-(M g+M (next.symm g)))) ℂ
  middle : QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) F
  third : QuotientSplit (labelRows z (cyclicThirdLabel97 roster next g)) G
  incoming : Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
    vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F))
  T : Type
  Y : T → Coords b
  Z : T → Coords c
  origins : ∀ j, box (axis g) (Y j) (Z j) ∈
    splitActual (cyclicPivotFirst97 roster) y z (cyclicPivotFull97 roster next)
      D.center D.slope D.velocity
  projected : Submodule.span ℂ
    (Set.range (fun j => pair (vecMul (Y j) F) (vecMul (Z j) G)))=⊤

theorem grid_of_ready_receivers (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (D : SplitAddress a r)
    (y : ListOf r b) (z : ListOf r c)
    (h : ∀ g, Nonempty (ReceiverReady roster next D y z g)) :
    GridSpan a b c r := by
  let A (g : Fin a) := Classical.choice (h g)
  exact grid_of_split_cyclic_projection roster next D y z
    (fun g => (A g).F) (fun g => (A g).G) (fun g => (A g).middle) (fun g => (A g).third)
    (fun g => (A g).incoming) (fun g => (A g).T) (fun g => (A g).Y) (fun g => (A g).Z)
    (fun g => (A g).origins) (fun g => (A g).projected)

/-- Combining local specializations is sound when their rank checks
are expressed in fixed polynomial data and their interpretation is
valid off one nonzero chart-denominator polynomial.  It is NOT sound
to replace the latter premise by local choices of kernel bases or
local slot coordinates, which need not simultaneously be feasible. -/
theorem grid_of_polynomial_receiver_certificates {V : Type*}
    {Rows Cols : Fin a → Type*} [∀ g,Fintype (Rows g)] [∀ g,Fintype (Cols g)]
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r)
    (y : (V → ℂ) → ListOf r b) (z : (V → ℂ) → ListOf r c)
    (W : ∀ g, Matrix (Rows g) (Cols g) (MvPolynomial V ℂ))
    (den : MvPolynomial V ℂ) (hden : den≠0)
    (local_rank : ∀ g, ∃ p : V → ℂ, Function.Surjective ((W g).map (eval p)).mulVec)
    (read : ∀ p : V → ℂ, eval p den≠0 → ∀ g,
      Function.Surjective ((W g).map (eval p)).mulVec →
        Nonempty (ReceiverReady roster next D (y p) (z p) g)) :
    GridSpan a b c r := by
  obtain ⟨p,hp,hg⟩ := RectangularH3.FirstAxes.SixOne.normalized_common_receiver_open W local_rank hden
  exact grid_of_ready_receivers roster next D (y p) (z p) fun g => read p hp g (hg g)

#print axioms grid_of_ready_receivers
#print axioms grid_of_polynomial_receiver_certificates
end
end RectangularH3.SmallWide.Split154
