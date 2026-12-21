import FifthResidueBox2342
import V21CyclicAvoid2320
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RectangularH3.V21Windows
open scoped BigOperators

/-- Sum the width-four remainder loss before cancelling the positive axis
size. The specified mean is for the actual residue orbit. -/
theorem doubled_spread_bound2342 {a : ℕ} (ha : 0<a) (C W : Fin a → ℤ)
    (p : Fin a) (Q : ℤ)
    (hspread : ∀ i, (a:ℤ)*C i ≤ W p-W i+4*(a:ℤ))
    (hmean : 2*(∑ i, W i) = (a:ℤ)*Q) :
    2*(∑ i, C i) ≤ 2*W p-Q+8*(a:ℤ) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin a))) => hspread i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have h' : (a:ℤ)*(2*(∑ i, C i)) ≤ (a:ℤ)*(2*W p-Q+8*(a:ℤ)) := by
    calc
      _ = 2*((a:ℤ)*(∑ i, C i)) := by ring
      _ ≤ 2*((a:ℤ)*W p-(∑ i, W i)+4*((a:ℤ)*(a:ℤ))) :=
        mul_le_mul_of_nonneg_left h (by decide)
      _ = (a:ℤ)*(2*W p)-2*(∑ i, W i)+(a:ℤ)*(8*(a:ℤ)) := by ring
      _ = _ := by rw [hmean]; ring
  by_contra! hn
  exact (not_lt_of_ge h') (mul_lt_mul_of_pos_left hn (by exact_mod_cast ha))

/-- The box inequality is consumed by the actual finite modular candidate
selector. The mean and spread still have to be supplied by formula (81);
this statement is not a physical rank certificate. -/
theorem fifth_box_selects_shift2342 {a h A Q Z D D₀ : ℕ}
    (hDpos : 0<D) (hD₀ : a≤D₀) (hD : D₀≤D)
    (C : Fin a → ℤ) (raw : Fin a → ℕ) (p : Fin a)
    (hq : ∀ i, raw i<a) (hc : ∀ i, 0≤C i)
    (K : Fin a → ℤ) (f g : Equiv.Perm (Fin a))
    (hd : ∀ i, -1≤K (f i)-K (g i))
    (offset width : Fin a → ℕ) (hw : ∀ i, D≤width i)
    (coeff lo hi : Fin 3 → ℤ)
    (hA : coeff 0=A) (hQ : coeff 1=Q) (hZ : coeff 2=Z)
    (hl : ∀ i, lo i≤coeff i) (hh : ∀ i, coeff i≤hi i)
    (hg : ∀ j : Fin 3,
      residueScoreUpper a h (wrapPred a (j.val*h)) lo hi+8*(a:ℤ) <
        2*(D₀:ℤ)*((D₀:ℤ)-a))
    (hspread : ∀ i, (a:ℤ)*C i ≤
      (tripleWeight a h A Q Z (raw p):ℤ)-tripleWeight a h A Q Z (raw i)+4*(a:ℤ))
    (hmean : 2*(∑ i : Fin a, (tripleWeight a h A Q Z (raw i):ℤ)) =
      (a:ℤ)*(((A:ℤ)+Q+Z)*(a-(Nat.gcd a h:ℤ)))) :
    ∃ l : Fin D, ∀ i, ¬
      (1≤((offset i+l.val)%width i : ℤ) ∧
       ((offset i+l.val)%width i : ℤ)≤(C i+D-1)/D+K (f i)-K (g i)) := by
  let S : ℤ :=
    2*(tripleWeight a h A Q Z (raw p):ℤ)-((A:ℤ)+Q+Z)*(a-(Nat.gcd a h:ℤ))+8*(a:ℤ)
  have hs : 2*(∑ i, C i)≤S :=
    doubled_spread_bound2342 (Nat.zero_lt_of_lt (hq p)) C
      (fun i => (tripleWeight a h A Q Z (raw i):ℤ)) p _ hspread hmean
  have hbox := fifth_fixed_remainder_box2342 (hq p) hD₀ hD coeff lo hi hA hQ hZ hl hh hg
  have hS : S = residueScore a h (raw p) coeff+8*(a:ℤ) := by
    unfold S residueScore tripleWeight
    rw [hA,hQ,hZ]
    push_cast
    ring
  have hguard : S < 2*(D:ℤ)*((D:ℤ)-a) := by rw [hS]; exact hbox
  exact avoid_from_residue_envelope2320 hDpos C K f g offset width hw hc hd S hs hguard

#print axioms doubled_spread_bound2342
#print axioms fifth_box_selects_shift2342

end RectangularH3.V21Windows
