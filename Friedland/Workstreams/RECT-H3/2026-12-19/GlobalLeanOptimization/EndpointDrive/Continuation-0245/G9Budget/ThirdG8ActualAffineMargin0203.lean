import ThirdG8RankRoute0005
import ThirdG8RankDP0027

namespace RectangularH3.ThirdG9

def g8OneWayStarMass0203 : List Bool → ℕ
  | [] => 0
  | b::xs => g8OneWayStarMass0203 xs + if b then xs.length else 0

/-- Cast the exact chronological original-selection DP path into the
signed route. This preserves its original list length, cost and star
mass exactly and does not assume numerical optimum attainment in
physical coordinates. -/
theorem g8_actual_signed_route0203 {s : List Bool} {r c : ℕ}
    (h : G8LabelRankRoute0027 s r c) :
    G8RankRoute0005 s.length r c (g8OneWayStarMass0203 s) := by
  induction h with
  | nil k => exact .nil k
  | @skip xs k c h ih =>
    have hh := G8RankRoute0005.skip ih
    by_cases hk : k=0
    · subst k
      simpa [g8OneWayStarMass0203] using hh
    · have hkp : (0:ℤ)<k := by omega
      simpa [g8OneWayStarMass0203,hk,hkp] using hh
  | @take0 xs k c h ih =>
    have hh := G8RankRoute0005.take (k:=k) 0 ⟨by omega,by omega,by omega⟩
      (by simpa using ih)
    simpa [g8OneWayStarMass0203,g8FirstFee0005] using hh
  | @take1 xs k c h ih =>
    have hsub : (k:ℤ)+1-1=k := by omega
    have hh := G8RankRoute0005.take (k:=(k:ℤ)+1) 1 ⟨by omega,by omega,by omega⟩
      (hsub.symm ▸ ih)
    simpa [g8OneWayStarMass0203,g8FirstFee0005] using hh
  | @take2 xs k c h ih =>
    have hsub : (k:ℤ)+2-2=k := by omega
    have hh := G8RankRoute0005.take (k:=(k:ℤ)+2) 2 ⟨by omega,by omega,by omega⟩
      (hsub.symm ▸ ih)
    simpa [g8OneWayStarMass0203,g8FirstFee0005] using hh

theorem g8_actual_affine_dp0203 (s : List Bool) (r : ℕ) (θ : ℚ) (hθ : 0≤θ) :
    g8MinCost2342 ((s.length:ℕ):ℤ) r θ ≤
      (g8RankDP0027 s r:ℚ)-θ*g8OneWayStarMass0203 s := by
  simpa only [Int.cast_natCast] using g8_route_affine_bound0005
    (g8_actual_signed_route0203 (g8_dp_attains_label_path0027 s r)) θ hθ

#print axioms g8_actual_signed_route0203
#print axioms g8_actual_affine_dp0203
end RectangularH3.ThirdG9
