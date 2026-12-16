import PacketSeparate

/-! Opposite normalizations of the same common separating parameter:
charged filled rows survive at coefficient zero; plain kernel rows are
rescaled after their filled component vanishes identically. -/
namespace RectangularH3.Packet
open Filter Topology
noncomputable section
variable {a b c r : ℕ} {J : Type*} [Fintype J]

theorem inner_motion_add (y : ListOf r b) (z : ListOf r c)
    (s d : Fin r → ℂ) (V W : ListOf r a) (t : ℂ) (i j : Fin r) :
    innerDrift y z s (V+t • W) d i j =
      innerDrift y z s V d i j + t • innerDrift y z s W d i j := by
  classical
  by_cases he : d j=d i
  · simp only [innerDrift,if_pos he,drift,Pi.add_apply,Pi.smul_apply]
    rw [show V j + t • W j - (V i + t • W i) =
      (V j - V i) + t • (W j - W i) by rw [smul_sub]; abel]
    rw [box_add,box_smul,smul_add,smul_comm _ t]
  · simp [innerDrift,he]

variable (x f V W : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s d : Fin r → ℂ) (p : Plan J x f s)

def mixedStage : Submodule ℂ (Ambient a b c) :=
  limitRows (fun t => separated x y z f s (V+t • W) d)

theorem innerMap_motion_add (t : ℂ) (u : J → ℂ) :
    innerMap x y z f s (V+t • W) d p u =
      innerMap x y z f s V d p u + t • innerMap x y z f s W d p u := by
  change (∑ q, u q • innerDrift y z s (V+t • W) d (p.eval q) (p.mid q)) = _
  simp_rw [inner_motion_add,smul_add,smul_comm (u _) t,Finset.sum_add_distrib,← Finset.smul_sum]
  rfl

theorem mixed_filled (u : J → ℂ) (hu : u ∈ charges x y z f s p) :
    innerMap x y z f s V d p u ∈ mixedStage x f V W y z s d := by
  apply leading_mem (w := innerMap x y z f s W d p u)
  intro t _
  rw [← innerMap_motion_add x f V W y z s d p t u]
  exact charge_separated x y z f s _ p d u hu

theorem mixed_plain (u : J → ℂ) (hu : u ∈ charges x y z f s p)
    (hzero : innerMap x y z f s V d p u = 0) :
    innerMap x y z f s W d p u ∈ mixedStage x f V W y z s d := by
  apply cancellation_mem (v := 0)
  · intro t _
    rw [← hzero,← innerMap_motion_add x f V W y z s d p t u]
    exact charge_separated x y z f s _ p d u hu
  · intro _ _
    exact Submodule.zero_mem _

theorem mixed_front : front x y z f s p ≤ mixedStage x f V W y z s d := by
  intro u hu
  exact constant_mem fun t _ => front_separated x y z f s (V+t • W) p d hu

theorem grid_of_mixed (ht : mixedStage x f V W y z s d = ⊤) : GridSpan a b c r := by
  obtain ⟨t,_,ht⟩ := exists_top ht
  obtain ⟨η,_,hη⟩ := exists_top ht
  obtain ⟨θ,_,hθ⟩ := exists_top hη
  obtain ⟨δ,_,hδ⟩ := exists_top hθ
  exact grid_of_complex (complex_of_top _ y z hδ)

/-- A charged row isolates one physical crossed product when all other
surviving coefficients have been zeroed. Diagonal and dead/same-color
positions need no demand because their inner drift is already zero. -/
theorem mixed_isolate (u : J → ℂ) (hu : u ∈ charges x y z f s p)
    (j : J) (hj : u j ≠ 0) (L : Ambient a b c) (α : ℂ) (hα : α ≠ 0)
    (hL : innerDrift y z s V d (p.eval j) (p.mid j) = α • L)
    (h0 : ∀ i, i ≠ j → u i = 0 ∨ innerDrift y z s V d (p.eval i) (p.mid i) = 0) :
    L ∈ mixedStage x f V W y z s d := by
  classical
  have he := mixed_filled x f V W y z s d p u hu
  change (∑ i, u i • innerDrift y z s V d (p.eval i) (p.mid i)) ∈ _ at he
  rw [Finset.sum_eq_single j] at he
  · rw [hL,smul_smul] at he
    have hz := (mixedStage x f V W y z s d).smul_mem (u j*α)⁻¹ he
    rwa [inv_smul_smul₀ (mul_ne_zero hj hα)] at hz
  · intro i _ hi
    rcases h0 i hi with h | h <;> simp [h]
  · simp

#print axioms mixed_filled
#print axioms mixed_isolate
#print axioms mixed_plain
#print axioms grid_of_mixed
end
end RectangularH3.Packet
