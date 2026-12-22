import X2PairBanksReadback0134
import Mathlib.Tactic.Ring

namespace RectangularH3.X2
open LinearMap
open scoped BigOperators
variable {k A B C : Type*} [Field k] [Fintype B] [DecidableEq A] [DecidableEq C]

/-- Paired basic differences together with singleton tails sharing an
existing negative-side anchor. No new physical basic label is inserted. -/
noncomputable def anchorFrame1858 (q : A ⊕ C) (d : PairLabels0134 A B C → k) :
    ((A → k) × (B → k)) →ₗ[k] (PairLabels0134 A B C → k) where
  toFun x
    | .inl (.inl a) => d (.inl (.inl a)) * x.1 a
    | .inl (.inr a) => d (.inl (.inr a)) * (-x.1 a - if q = .inl a then ∑ b, x.2 b else 0)
    | .inr (.inl b) => d (.inr (.inl b)) * x.2 b
    | .inr (.inr c) => d (.inr (.inr c)) * (-(if q = .inr c then ∑ b, x.2 b else 0))
  map_add' x y := by
    funext l
    rcases l with (l|l) <;> rcases l with (l|l)
    all_goals simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
    all_goals (try split_ifs) <;> ring
  map_smul' r x := by
    funext l
    rcases l with (l|l) <;> rcases l with (l|l)
    all_goals simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    all_goals (try split_ifs) <;> (try rw [← Finset.mul_sum]) <;> ring

noncomputable def anchorStar1858 (q : A ⊕ C) (ds : PairLabels0134 A B C → k) :
    (A → k) →ₗ[k] (PairLabels0134 A B C → k) :=
  anchorFrame1858 q ds ∘ₗ (LinearMap.id : (A→k) →ₗ[k] (A→k)).prod (0 : (A→k) →ₗ[k] (B→k))

theorem anchorFrame_disjoint1858 (q : A ⊕ C) (d ds : PairLabels0134 A B C → k)
    (hd : ∀ l, d l ≠ 0)
    (hminor : ∀ a, d (.inl (.inl a))*ds (.inl (.inr a)) ≠
      d (.inl (.inr a))*ds (.inl (.inl a))) :
    Disjoint (LinearMap.range (anchorFrame1858 q d))
      (LinearMap.range (anchorStar1858 q ds)) := by
  refine Submodule.disjoint_def.mpr ?_
  rintro z ⟨v,hv⟩ ⟨w,hw⟩
  have hE := hv.trans hw.symm
  have hy : v.2 = 0 := by
    funext b
    let j : PairLabels0134 A B C := .inr (.inl b)
    have he := congrFun hE j
    change d j * v.2 b = ds j * 0 at he
    rw [mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (hd j)
  have hx (a : A) : w a = 0 := by
    let l : PairLabels0134 A B C := .inl (.inl a)
    let r : PairLabels0134 A B C := .inl (.inr a)
    have hL := congrFun hE l
    change d l * v.1 a = ds l * w a at hL
    have hR := congrFun hE r
    change d r * (-v.1 a - if q = .inl a then ∑ b, v.2 b else 0) =
      ds r * (-w a - if q = .inl a then ∑ _b : B, (0 : k) else 0) at hR
    have hR' : d r * v.1 a = ds r * w a := by
      simpa [hy, mul_neg] using hR
    have hdet : (d l * ds r - d r * ds l) * w a = 0 := by
      calc
        _ = d l * (ds r * w a) - d r * (ds l * w a) := by ring
        _ = 0 := by rw [← hR', ← hL]; ring
    exact (mul_eq_zero.mp hdet).resolve_left (sub_ne_zero.mpr (hminor a))
  rw [← hw, show w = 0 from funext hx,map_zero]

#print axioms anchorFrame_disjoint1858
end RectangularH3.X2
