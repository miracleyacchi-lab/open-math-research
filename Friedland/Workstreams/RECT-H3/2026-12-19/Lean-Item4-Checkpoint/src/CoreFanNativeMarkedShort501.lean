import CoreFanNativeShortPrefixGeneric500
import CoreFanCriticalContactBudget489
import CoreFanMarkedPrefix488

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
open scoped BigOperators Nat
noncomputable section
variable {a b c k : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "rr" => expected a b c
local notation "A" => Arm293 a b c rr


local notation "n₀" => (deficit a b c ⌈/⌉ (b-1))

theorem fan_native_prefix_cap_of_margin501 {E k b : ℕ} (hb : 2≤b) (hk : 0<k)
    (hE : E<(k-1)*(b-k)) :
    E ⌈/⌉ (b-1) ≤ k-1 := by
  apply (ceilDiv_le_iff_le_mul (show 0<b-1 by omega)).mpr
  rw [Nat.mul_comm (b-1)]
  exact hE.le.trans (Nat.mul_le_mul_left (k-1) (show b-k≤b-1 by omega))

theorem fan_native_marked_short501 (s : Strict a b c) (hc : L a b<c)
    (hE : L a b≤deficit a b c) (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=rr) e≠0)
    (hRank : ∀ u : A → ℂ, ((literalJacPoly294 a b c rr).map (eval u)).rank ≤ Fintype.card I)
    (hk : n₀≤k+1) (hk0 : 0<k) (hkb : k≤b)
    (good : (A ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hwidth : ∀ u, good u → ∀ i,
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let C := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      L a b - finrank ℂ (range ((C.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) ≤ b-k) :
    Generic (fun z : A ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=rr) e
      let R := rawRadialSpan313 (z ∘ Sum.inl)
      let S := extendedContact308 Sum.inl f z
      let m := literalMarkOf294 (z ∘ Sum.inl)
      let T := slices293 (fun p => eval z (f p))
      let B := actualContactPlane449 m T S R
      ∀ t : ℕ, (∀ j, t≤finrank ℂ (B j)) →
      ∀ i<n₀, actualCoefficient460 Sum.inl f z (originalMarkedPrefix488 rr i) ≠ ⊥ →
        i*t ≤ finrank ℂ ↥(⨆ j : originalMarkedPrefix488 rr i, B j.val)) := by
  have hn := (critical_contact_budget489 s hc).2
  have hab : 4≤b := s.first.trans s.ordered₁
  have hAB : 4*a≤a*b := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left a hab
  have hR := (critical_contact_budget489 s hc).1
  change a*b-rr<rr at hR
  have hA : 2*a≤rr := by omega
  have hN : n₀≤a :=
    (actual_terminal_budget_ceil476 (a:=a) (b:=b) (r:=rr) (by omega) (by omega)).1
  let P (i : Fin n₀) := originalMarkedPrefix488 rr i.val
  have hcard (i : Fin n₀) : (P i).card=i.val :=
    original_marked_prefix_card488 (i.isLt.trans hn).le
  apply (fan_native_short_prefix_generic500 s hE e hD hRank P
    (fun i => by rw [hcard]; omega) (fun i => by rw [hcard]; omega)
    (fun i => by rw [hcard]; omega) hk0 hkb good hg hwidth).mono
  intro z hz
  dsimp only
  intro t ht i hi hPos
  have hh := hz ⟨i,hi⟩ t hPos (fun j => ht j.val)
  rw [hcard] at hh
  exact hh

#print axioms fan_native_prefix_cap_of_margin501
#print axioms fan_native_marked_short501
end
end RectangularH3.FortyEight.SmallWide
