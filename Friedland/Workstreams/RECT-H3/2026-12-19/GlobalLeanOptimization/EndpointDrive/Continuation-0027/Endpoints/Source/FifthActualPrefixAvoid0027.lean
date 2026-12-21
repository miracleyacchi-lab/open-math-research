import CyclicGcdOrbit0027
import CentralPrefixSpread0027
import CentralProofPilot0005

namespace RectangularH3.V21Windows
open scoped BigOperators

def fifthRawOrbit0027 (a b t : ℕ) (i : Fin a) : Fin a :=
  ⟨((i.val+1)*actualH0005 a b t)%a,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem central_actual_orbit_mean_0027 {a b t : ℕ} (ha : 0<a) :
    2*(∑ i : Fin a, centralWeight0005 a b t (fifthRawOrbit0027 a b t i).val) =
      (a:ℤ)*centralWeightMean0005 a b t := by
  have h := actual_weighted_orbit_mean_0027 a (actualH0005 a b t) ha
    ((centralM0005 a b t:ℤ)+centralD0005 a b t) ((b-1:ℕ):ℤ) (centralZ0005 a b t)
  simpa only [centralWeight0005,tripleWeight,centralWeightMean0005,fifthRawOrbit0027,
    Nat.cast_add,Nat.cast_mul,mul_assoc] using h

private theorem prefix_scaled_dvd_0027 (a b t m h : ℤ) (n : ℕ) :
    a ∣ prefixScaled0027 a b t m h n := by
  induction n with
  | zero => simp [prefixScaled0027]
  | succ n ih =>
    rw [prefixScaled0027]
    exact dvd_add ih (dvd_mul_right _ _)

def fifthActualPrefix0027 (a b t : ℕ) (i : Fin a) : ℤ :=
  prefixScaled0027 a b t (centralM0005 a b t) (actualH0005 a b t) (i.val+1)

def fifthActualHeight0027 (a b t : ℕ) (i p : Fin a) : ℤ :=
  (fifthActualPrefix0027 a b t i - fifthActualPrefix0027 a b t p)/(a:ℤ)

theorem fifth_actual_height_scale_0027 {a b t : ℕ} (i p : Fin a) :
    (a:ℤ)*fifthActualHeight0027 a b t i p =
      fifthActualPrefix0027 a b t i-fifthActualPrefix0027 a b t p := by
  apply Int.mul_ediv_cancel'
  exact dvd_sub (prefix_scaled_dvd_0027 _ _ _ _ _ _) (prefix_scaled_dvd_0027 _ _ _ _ _ _)

theorem fifth_actual_weight_0027 {a b t : ℕ} (hb : 1≤b)
    (hd : b≤2*centralM0005 a b t) (hF : FifthResidueArithmetic0005 a b t)
    (i : Fin a) :
    prefixWeight0027 a b t (centralM0005 a b t) (actualH0005 a b t) i.val =
      centralWeight0005 a b t (fifthRawOrbit0027 a b t i).val := by
  have hD : (centralD0005 a b t:ℤ)=2*(centralM0005 a b t:ℤ)-b := by
    unfold centralD0005
    rw [Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat]
  have hB : ((b-1:ℕ):ℤ)=(b:ℤ)-1 := by rw [Nat.cast_sub hb,Nat.cast_one]
  simp only [prefixWeight0027,centralWeight0005,fifthRawOrbit0027,tripleWeight]
  push_cast
  try rw [hB]
  rw [hF.2.1,hD]

/-- The actual minimum prefix and actual gcd-orbit now supply both
arithmetic assumptions of the reflected fifth avoidance theorem.
This does not construct the full delivery budget or physical rank. -/
theorem reflected_fifth_avoids_actual_prefix_0027 {a b t : ℕ}
    (ha : 0<a) (hb : 1≤b) (hF : FifthResidueArithmetic0005 a b t)
    (K : Fin a → ℤ) (f g : Equiv.Perm (Fin a))
    (hd : ∀ i, -1≤K (f i)-K (g i)) (offset width : Fin a → ℕ)
    (hw : ∀ i, centralD0005 a b t≤width i) :
    ∃ p : Fin a, ∃ l : Fin (centralD0005 a b t), ∀ i, ¬
      (1≤((offset i+l.val)%width i : ℤ) ∧
       ((offset i+l.val)%width i : ℤ)≤
        (fifthActualHeight0027 a b t i p+(centralD0005 a b t:ℤ)-1)/(centralD0005 a b t:ℤ)+
          K (f i)-K (g i)) := by
  classical
  have hn : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0,ha⟩,Finset.mem_univ _⟩
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ (fifthActualPrefix0027 a b t) hn
  have hnD : 0<centralD0005 a b t := ha.trans_le hF.1
  have hm : b≤2*centralM0005 a b t := by
    unfold centralD0005 at hnD
    omega
  refine ⟨p,reflected_fifth_avoids0005 hF (fun i => fifthActualHeight0027 a b t i p)
    (fifthRawOrbit0027 a b t) p ?_ K f g hd offset width hw ?_
    (central_actual_orbit_mean_0027 ha)⟩
  · intro i
    have hh := hp i (Finset.mem_univ _)
    exact Int.ediv_nonneg (sub_nonneg.mpr hh) (by positivity)
  · intro i
    rw [fifth_actual_height_scale_0027,
      ← fifth_actual_weight_0027 hb hm hF,← fifth_actual_weight_0027 hb hm hF]
    exact prefix_scaled_spread0027 i.val p.val (by exact_mod_cast ha) (by positivity)
      (by exact_mod_cast (Nat.mod_lt (centralRank a b t) ha))

#print axioms central_actual_orbit_mean_0027
#print axioms reflected_fifth_avoids_actual_prefix_0027
end RectangularH3.V21Windows
