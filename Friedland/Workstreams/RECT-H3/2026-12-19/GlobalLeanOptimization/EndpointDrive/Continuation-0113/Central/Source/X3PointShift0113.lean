import X3ExactBox0113

namespace RectangularH3.V21Windows

def x3ActualChoices0113 (a : ℕ) (S : X3Stats0113) (D : ℕ)
    (M : Fin a → ℤ) (C width : Fin a → ℕ) : Prop :=
  ∃ z : Fin D, ∀ i,
    let q : ℤ := (((C i+z.val)/width i : ℕ):ℤ)
    let rr : ℤ := (((C i+z.val)%width i : ℕ):ℤ)
    q≤x3Gstar0113 a S ∧ (0<rr → 2*(width i : ℤ)-rr≤M i-q-1)

/-- The paper's one common shift; pointwise rectangle readbacks are
explicit. This theorem does not infer those point readbacks from A/G labels,
or assert the full tangent geometry. -/
theorem x3_actual_choices0113 {a D : ℕ} (S : X3Stats0113)
    (m : ℤ) (M : Fin a → ℤ) (C width : Fin a → ℕ)
    (hgate : x3Tests0113 a S) (hapos : 0<a)
    (hm : S.m0≤m) (hD0 : S.D0≤(D:ℤ)) (hD1 : (D:ℤ)≤S.D1)
    (hM : ∀ i,m≤M i) (hC : ∀ i,(C i:ℤ)≤S.A)
    (hw₀ : ∀ i,D≤width i) (hw₁ : ∀ i,(width i:ℤ)≤S.d1)
    (hG : ∀ i,(a:ℤ)*S.GN-3*S.GD < (m-2*(width i:ℤ)+3)*((a:ℤ)*S.GD)) :
    x3ActualChoices0113 a S D M C width := by
  unfold x3Tests0113 at hgate
  dsimp only at hgate
  rcases hgate with ⟨hD,_h2,hGD,hG0,_hdks,hcase,_⟩
  have hD' : 0<D := by omega
  have ha : 0<(a:ℤ)*S.GD := by
    have hzero : 0<(a:ℤ) := by exact_mod_cast hapos
    exact mul_pos hzero hGD
  have hwidth (i : Fin a) : S.D0≤(width i:ℤ) := by have hw:=hw₀ i; omega
  by_cases hz : x3ZeroRoute0113 a S
  · refine ⟨⟨0,hD'⟩,?_⟩
    intro i
    simp only [Nat.add_zero]
    let q : ℤ := (((C i)/width i : ℕ):ℤ)
    let rr : ℤ := (((C i)%width i : ℕ):ℤ)
    change q≤x3Gstar0113 a S ∧ (0<rr → 2*(width i:ℤ)-rr≤M i-q-1)
    have hq : q≤x3ZeroG0113 S := by
      have hp := (x3_small_quotient0113 (A:=S.A) (D:=1) (D0:=S.D0) (D1:=1)
        (d:=(width i:ℤ)) (y:=(C i:ℤ)) (z:=0) (by omega) (hwidth i)
        (by decide) (by omega) (hC i) (by decide) (by decide)).2
      simpa only [q,Int.natCast_ediv,add_zero,Int.add_sub_cancel,x3ZeroG0113] using hp
    have h2d : x3ZeroG0113 S≤m-2*(width i:ℤ) := by
      rcases hz with hi|hi
      · have hw:=hw₁ i
        omega
      · apply x3_zero_shift_budget0113 ha _ (hG i)
        calc
          (x3ZeroG0113 S+3)*((a:ℤ)*S.GD)+3*S.GD =
            ((x3ZeroG0113 S+3)*(a:ℤ)+3)*S.GD := by ring
          _ ≤ (a:ℤ)*S.GN := hi
    refine ⟨by simpa only [x3Gstar0113,if_pos hz] using hq,?_⟩
    intro hr
    have hmi:=hM i
    omega
  · have hwpos : 0≤x3Forbidden0113 a S := by
      unfold x3Forbidden0113
      exact le_max_left _ _
    have hbud : (a:ℤ)*x3Forbidden0113 a S<(D:ℤ) := (hcase.resolve_left hz).trans_le hD0
    have hbudN : a*(x3Forbidden0113 a S).toNat<D := by
      exact_mod_cast (show (a:ℤ)*((x3Forbidden0113 a S).toNat:ℤ)<(D:ℤ) by
        rw [Int.toNat_of_nonneg hwpos]
        exact hbud)
    obtain ⟨z,hzavoid⟩ := x3_shared_shift0113 hbudN C width hw₀
    refine ⟨z,?_⟩
    intro i
    let q : ℤ := (((C i+z.val)/width i : ℕ):ℤ)
    let rr : ℤ := (((C i+z.val)%width i : ℕ):ℤ)
    change q≤x3Gstar0113 a S ∧ (0<rr → 2*(width i:ℤ)-rr≤M i-q-1)
    have hq : q≤x3WideG0113 S := by
      have hp := (x3_small_quotient0113 (A:=S.A) (D:=(D:ℤ)) (D0:=S.D0) (D1:=S.D1)
        (d:=(width i:ℤ)) (y:=(C i:ℤ)) (z:=(z.val:ℤ)) (by omega) (hwidth i)
        hD1 (by omega) (hC i) (by omega) (by exact_mod_cast z.isLt)).2
      simpa only [q,Int.natCast_ediv,Int.natCast_add,x3WideG0113] using hp
    refine ⟨by simpa only [x3Gstar0113,if_neg hz] using hq,?_⟩
    intro hr
    by_contra! hf
    have hL : max (S.m0-2*S.d1) (x3J0113 a S.GN S.GD)≤m-2*(width i:ℤ) := by
      apply max_le
      · have hw:=hw₁ i
        omega
      · exact x3_J_sound0113 ha hG0 (hG i)
    have hbad := x3_remainder_exception0113 (hM i) hq hL rfl hr hf
    apply hzavoid i
    constructor
    · have hbad1 := hbad.1
      change (1:ℤ)≤(((C i+z.val)%width i : ℕ):ℤ) at hbad1
      exact_mod_cast hbad1
    · exact_mod_cast (show (((C i+z.val)%width i : ℕ):ℤ)≤((x3Forbidden0113 a S).toNat:ℤ) by
        rw [Int.toNat_of_nonneg hwpos]
        exact hbad.2)

#print axioms x3_actual_choices0113

end RectangularH3.V21Windows
