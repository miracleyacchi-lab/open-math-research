import CentralDeficitReadback2320
import Mathlib.Tactic.Ring

namespace RectangularH3.V21Windows

open scoped Nat

def centralNumer (a b t : ℕ) := a*b*(sideL a b+t)
def centralDenom (a b t : ℕ) := 2*sideL a b+t
def centralRank (a b t : ℕ) := centralNumer a b t ⌈/⌉ centralDenom a b t

theorem centralRank_eq_expected0005 (a b t : ℕ) (ha : 4≤a) :
    centralRank a b t = RectangularH3.expected a b (sideL a b+t) := by
  have hD : a+b+(sideL a b+t)-2 = centralDenom a b t := by
    unfold centralDenom sideL
    omega
  unfold centralRank centralNumer RectangularH3.expected
  rw [hD]

private theorem ceil_cross0005 {p q d e : ℕ} (hd : 0<d) (he : 0<e)
    (hs : p*e≤q*d) : p ⌈/⌉ d ≤ q ⌈/⌉ e := by
  let R := q ⌈/⌉ e
  have hR : q ≤ e*R := (ceilDiv_le_iff_le_mul he).mp (le_rfl : R≤R)
  apply (ceilDiv_le_iff_le_mul hd).mpr
  apply Nat.le_of_mul_le_mul_left _ he
  calc
    e*p = p*e := by ring
    _ ≤ q*d := hs
    _ ≤ (e*R)*d := Nat.mul_le_mul_right d hR
    _ = e*(d*R) := by ring

theorem centralRank_mono_b0005 {a B b t : ℕ} (ha : 4≤a) (hb : B≤b) :
    centralRank a B t ≤ centralRank a b t := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  let ℓ := sideL a B
  let D := centralDenom a B t
  have hD : 2*B≤D := by dsimp [D,centralDenom,sideL]; omega
  have hB : 0<D := by dsimp [D,centralDenom,sideL]; omega
  have hbD : centralDenom a (B+x) t = D+2*x := by
    dsimp [D,centralDenom,sideL]
    omega
  have hℓ : sideL a (B+x)=ℓ+x := by dsimp [ℓ,sideL]; omega
  have hlD : 0<centralDenom a (B+x) t := by omega
  have ht : D=2*B+(D-2*B) := by omega
  unfold centralRank
  apply ceil_cross0005 hB hlD
  rw [hbD]
  unfold centralNumer
  rw [hℓ]
  change a*B*(ℓ+t)*(D+2*x) ≤ a*(B+x)*(ℓ+x+t)*D
  have hstep (v : ℕ) (hv : D=2*B+v) :
      a*B*(ℓ+t)*(D+2*x)+a*x*((ℓ+t)*v+(B+x)*D) =
        a*(B+x)*(ℓ+x+t)*D := by rw [hv]; ring
  rw [← hstep _ ht]
  exact Nat.le_add_right _ _

theorem centralRank_mono_t0005 {a b T t : ℕ} (ha : 4≤a) (ht : T≤t) :
    centralRank a b T ≤ centralRank a b t := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ht
  have hT : 0<centralDenom a b T := by unfold centralDenom sideL; omega
  have htD : 0<centralDenom a b (T+x) := by unfold centralDenom sideL; omega
  unfold centralRank
  apply ceil_cross0005 hT htD
  unfold centralNumer centralDenom
  have hh :
      a*b*(sideL a b+T)*(2*sideL a b+(T+x))+a*b*sideL a b*x =
        a*b*(sideL a b+(T+x))*(2*sideL a b+T) := by ring
  rw [← hh]
  exact Nat.le_add_right _ _

theorem central_rank_box0005 {a b t : ℕ} {R : Rect} (ha : 4≤a) (h : OnRect a R b t) :
    centralRank a R.b₀ R.t₀ ≤ centralRank a b t ∧
      centralRank a b t ≤ centralRank a R.b₁ R.t₁ :=
  ⟨(centralRank_mono_b0005 ha h.1).trans (centralRank_mono_t0005 ha h.2.2.1),
    (centralRank_mono_b0005 ha h.2.1).trans (centralRank_mono_t0005 ha h.2.2.2.1)⟩

#print axioms centralRank_eq_expected0005
#print axioms central_rank_box0005

end RectangularH3.V21Windows
