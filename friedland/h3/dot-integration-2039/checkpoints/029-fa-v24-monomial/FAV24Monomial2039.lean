import PacketLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Topology
namespace RectangularH3.FA2039S
noncomputable section

/-- Extract the exact common monomial from a two-term difference. -/
def normDiff (u v : ℕ) (x y : ℂ) (t : ℂ) : ℂ :=
  t^(u-min u v)*x-t^(v-min u v)*y

lemma normDiff_factor (G u v : ℕ) (x y t : ℂ) :
    t^(G+min u v)*normDiff u v x y t = t^(G+u)*x-t^(G+v)*y := by
  unfold normDiff
  have eu : (G+min u v)+(u-min u v)=G+u := by omega
  have ev : (G+min u v)+(v-min u v)=G+v := by omega
  rw [mul_sub,←mul_assoc,←mul_assoc,←pow_add,←pow_add,eu,ev]

lemma normDiff_cont (u v : ℕ) (x y : ℂ) : Continuous (normDiff u v x y) := by
  unfold normDiff
  exact ((continuous_id.pow _).mul continuous_const).sub ((continuous_id.pow _).mul continuous_const)

lemma normDiff_zero_lt {u v : ℕ} (h : u<v) (x y : ℂ) : normDiff u v x y 0=x := by
  simp [normDiff,min_eq_left h.le,Nat.sub_ne_zero_of_lt h]

lemma normDiff_zero_gt {u v : ℕ} (h : v<u) (x y : ℂ) : normDiff u v x y 0= -y := by
  simp [normDiff,min_eq_right h.le,Nat.sub_ne_zero_of_lt h]

lemma normDiff_den_nz {u v : ℕ} (h : u≠v) : normDiff u v 1 1 0≠0 := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [normDiff_zero_lt h]
  · simp [normDiff_zero_gt h]

/-- Exact equality at every nonzero parameter where the normalized
monomial denominator is nonzero. -/
lemma same_group_ratio_eq (G α₁ α₂ β₁ β₂ A B : ℕ) (x y t : ℂ)
    (order : A+min β₁ β₂≤B+min α₁ α₂) (ht : t≠0)
    (hden : normDiff β₁ β₂ 1 1 t≠0) :
    (t^B/t^A)*((t^(G+α₁)*x-t^(G+α₂)*y)/(t^(G+β₁)-t^(G+β₂))) =
      t^(B+min α₁ α₂-(A+min β₁ β₂))*(normDiff α₁ α₂ x y t/normDiff β₁ β₂ 1 1 t) := by
  have d : t^(G+β₁)-t^(G+β₂)=t^(G+min β₁ β₂)*normDiff β₁ β₂ 1 1 t := by
    simpa using (normDiff_factor G β₁ β₂ 1 1 t).symm
  rw [←normDiff_factor G α₁ α₂ x y t,d]
  have ef : B+(G+min α₁ α₂)=(A+(G+min β₁ β₂))+(B+min α₁ α₂-(A+min β₁ β₂)) := by omega
  calc
    _ = (t^(B+(G+min α₁ α₂))/t^(A+(G+min β₁ β₂)))*
        (normDiff α₁ α₂ x y t/normDiff β₁ β₂ 1 1 t) := by
      rw [pow_add,pow_add]
      field_simp [ht,hden]
      simp only [pow_add]
      ring
    _ = _ := by
      rw [ef,pow_add]
      field_simp [ht,hden]

/-- Same-group secants after the *one entire column* normalization.
At equality the leading coefficient is the earlier signed direction;
strict exponent slack gives zero by the ordinary zero power law. -/
theorem same_group_ratio_limit2039 (G α₁ α₂ β₁ β₂ A B : ℕ) (x y : ℂ)
    (hβ : β₁≠β₂) (order : A+min β₁ β₂≤B+min α₁ α₂) :
    Tendsto (fun t:ℂ => (t^B/t^A)*((t^(G+α₁)*x-t^(G+α₂)*y)/(t^(G+β₁)-t^(G+β₂))))
      (𝓝[≠] (0:ℂ))
      (𝓝 ((0:ℂ)^(B+min α₁ α₂-(A+min β₁ β₂))*(normDiff α₁ α₂ x y 0/normDiff β₁ β₂ 1 1 0))) := by
  have hden := normDiff_den_nz hβ
  have cont : ContinuousAt (fun t : ℂ => t^(B+min α₁ α₂-(A+min β₁ β₂))*
        (normDiff α₁ α₂ x y t/normDiff β₁ β₂ 1 1 t)) 0 :=
    (continuous_id.pow _).continuousAt.mul ((normDiff_cont _ _ _ _).continuousAt.div
      (normDiff_cont _ _ _ _).continuousAt hden)
  have denEv : ∀ᶠ t in 𝓝[≠] (0:ℂ), normDiff β₁ β₂ 1 1 t≠0 :=
    ((normDiff_cont β₁ β₂ 1 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hden
  apply (cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,denEv] with t ht hd
  exact (same_group_ratio_eq G α₁ α₂ β₁ β₂ A B x y t order ht hd).symm

/-- Cross-group slopes have a distinct nonzero center difference. -/
def crossDen (G β₁ β₂ : ℕ) (c₁ c₂ t : ℂ) : ℂ := c₁-c₂+t^(G+β₁)-t^(G+β₂)

lemma crossDen_cont (G β₁ β₂ : ℕ) (c₁ c₂ : ℂ) : Continuous (crossDen G β₁ β₂ c₁ c₂) := by
  unfold crossDen
  exact (continuous_const.add (continuous_id.pow _)).sub (continuous_id.pow _)

lemma crossDen_zero {G : ℕ} (hG : 0<G) (β₁ β₂ : ℕ) (c₁ c₂ : ℂ) :
    crossDen G β₁ β₂ c₁ c₂ 0=c₁-c₂ := by
  have h₁ : G+β₁≠0 := by omega
  have h₂ : G+β₂≠0 := by omega
  unfold crossDen
  rw [zero_pow h₁,zero_pow h₂,add_zero,sub_zero]

lemma cross_group_ratio_eq (G α₁ α₂ β₁ β₂ A B : ℕ) (x y c₁ c₂ t : ℂ)
    (order : A≤B+G+min α₁ α₂) (ht : t≠0)
    (hden : crossDen G β₁ β₂ c₁ c₂ t≠0) :
    (t^B/t^A)*((t^(G+α₁)*x-t^(G+α₂)*y)/crossDen G β₁ β₂ c₁ c₂ t) =
      t^(B+G+min α₁ α₂-A)*(normDiff α₁ α₂ x y t/crossDen G β₁ β₂ c₁ c₂ t) := by
  rw [←normDiff_factor G α₁ α₂ x y t]
  have ef : B+(G+min α₁ α₂)=A+(B+G+min α₁ α₂-A) := by omega
  calc
    _ = (t^(B+(G+min α₁ α₂))/t^A)*
        (normDiff α₁ α₂ x y t/crossDen G β₁ β₂ c₁ c₂ t) := by
      rw [pow_add]
      field_simp [ht,hden]
      simp only [pow_add]
      ring
    _ = _ := by
      rw [ef,pow_add]
      field_simp [ht,hden]

/-- Actual cross-group terms vanish after the chosen common scaling,
if the guard G gives strict exponent slack. -/
theorem cross_group_ratio_limit2039 {G : ℕ} (hG : 0<G)
    (α₁ α₂ β₁ β₂ A B : ℕ) (x y c₁ c₂ : ℂ) (hc : c₁≠c₂)
    (order : A<B+G+min α₁ α₂) :
    Tendsto (fun t:ℂ => (t^B/t^A)*((t^(G+α₁)*x-t^(G+α₂)*y)/crossDen G β₁ β₂ c₁ c₂ t))
      (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  have hden : crossDen G β₁ β₂ c₁ c₂ 0≠0 := by
    rw [crossDen_zero hG]
    exact sub_ne_zero.mpr hc
  have cont : ContinuousAt (fun t : ℂ => t^(B+G+min α₁ α₂-A)*
        (normDiff α₁ α₂ x y t/crossDen G β₁ β₂ c₁ c₂ t)) 0 :=
    (continuous_id.pow _).continuousAt.mul ((normDiff_cont _ _ _ _).continuousAt.div
      (crossDen_cont _ _ _ _ _).continuousAt hden)
  have evDen : ∀ᶠ t in 𝓝[≠] (0:ℂ), crossDen G β₁ β₂ c₁ c₂ t≠0 :=
    ((crossDen_cont G β₁ β₂ c₁ c₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hden
  have lim := cont.tendsto.mono_left (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have nz : B+G+min α₁ α₂-A≠0 := by omega
  simp only [zero_pow nz,zero_mul] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,evDen] with t ht hd
  exact (cross_group_ratio_eq G α₁ α₂ β₁ β₂ A B x y c₁ c₂ t order.le ht hd).symm

/-- The actual marked slope pairs stay distinct for nonzero small t,
not merely after a free normalization. -/
theorem same_group_slopes_separate2039 (G β₁ β₂ : ℕ) (hβ : β₁≠β₂) :
    ∀ᶠ t:ℂ in 𝓝[≠] (0:ℂ), t^(G+β₁)≠t^(G+β₂) := by
  have denEv : ∀ᶠ t in 𝓝[≠] (0:ℂ), normDiff β₁ β₂ 1 1 t≠0 :=
    ((normDiff_cont β₁ β₂ 1 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
      (normDiff_den_nz hβ)
  filter_upwards [self_mem_nhdsWithin,denEv] with t ht hd
  apply sub_ne_zero.mp
  have eq : t^(G+β₁)-t^(G+β₂)=t^(G+min β₁ β₂)*normDiff β₁ β₂ 1 1 t := by
    simpa using (normDiff_factor G β₁ β₂ 1 1 t).symm
  rw [eq]
  exact mul_ne_zero (pow_ne_zero _ ht) hd

#print axioms same_group_ratio_limit2039
#print axioms cross_group_ratio_limit2039
#print axioms same_group_slopes_separate2039
end
end RectangularH3.FA2039S
