import CenteredPhysical118

/-! Unfold the kernel image as a local submodule. The generators below
are literal rows and charge combinations with actual successor compensation. -/
namespace RectangularH3.Centered.Receiver
open Packet Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ} {L : Motion a r} {g : Fin a}
variable (R : Receiver L b c g) (y : ListOf r b) (z : ListOf r c)

def middle (h : Fin R.p) (u : (R.packet h).Index → ℂ) : Coords b :=
  ∑ l, u l • (R.packet h).factor l • y ((R.packet h).row l)

def emit : (R.Src → ℂ) →ₗ[ℂ] Ambient a b c :=
  rowMap (fun l => R.factor l • box (axis g) (valAt y (R.key l).1) (valAt z (R.key l).2))

def image : Submodule ℂ (Ambient a b c) :=
  (LinearMap.ker (R.D.map (eval (pack y z))).toLin').map (R.emit y z)

def ready : Prop :=
  ∀ h, ∀ v : Coords b, ∃ u : (R.packet h).Index → ℂ, ∑ l, u l • y ((R.packet h).row l) = v

theorem onto (hh : R.ready y) :
    Function.Surjective (R.D.map (eval (pack y z))).mulVec := by
  intro v
  choose u hu using fun h => hh h (fun i => v (h,i))
  let w : R.Src → ℂ := Sum.elim 0 (fun j => u j.1 j.2)
  refine ⟨w,?_⟩
  funext q
  rcases q with ⟨k,i⟩
  exact (R.equation (pack y z) w k i).trans (congrFun (hu k) i)

theorem solve (v : Fin R.n → ℂ) (u : ∀ h, (R.packet h).Index → ℂ)
    (hu : ∀ h, ∑ l, u h l • y ((R.packet h).row l) = 0) :
    (∑ i, v i • box (axis g) (valAt y (R.basic i).1) (valAt z (R.basic i).2)) +
    (∑ h, box (axis g) (R.middle y h (u h)) (z (R.packet h).i)) ∈ R.image y z := by
  let w : R.Src → ℂ := Sum.elim v (fun j => u j.1 j.2)
  refine Submodule.mem_map.mpr ⟨w,?_,?_⟩
  · apply LinearMap.mem_ker.mpr
    funext q
    rcases q with ⟨k,i⟩
    exact (R.equation (pack y z) w k i).trans (congrFun (hu k) i)
  change (∑ l, w l • R.factor l • box (axis g) (valAt y (R.key l).1) (valAt z (R.key l).2)) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    change v l • (1 : ℂ) • _ = _
    rw [one_smul]
    rfl
  refine Finset.sum_congr rfl fun h _ => ?_
  change _ = middleBox (axis g) (z (R.packet h).i) (∑ l, u h l •
    (R.packet h).factor l • y ((R.packet h).row l))
  rw [map_sum]
  simp_rw [map_smul]
  rfl

def hasKey (k : RowKey r b c) : Prop := ∃ l, R.basic l = k

theorem key_mem (key : RowKey r b c) (h : R.hasKey key) :
    box (axis g) (valAt y key.1) (valAt z key.2) ∈ R.image y z := by
  obtain ⟨l,rfl⟩ := h
  have he (h : Fin R.p) : box (axis g) (R.middle y h 0) (z (R.packet h).i) = 0 := by
    change middleBox (axis g) _ _ = _
    simp [middle]
  have hm := R.solve y z (fun i => if i = l then 1 else 0) (fun _ => 0) (by simp)
  simpa only [he,Finset.sum_const_zero,add_zero,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using hm

theorem charge_mem (h : Fin R.p) (u : (R.packet h).Index → ℂ)
    (hu : ∑ l, u l • y ((R.packet h).row l) = 0) :
    box (axis g) (R.middle y h u) (z (R.packet h).i) ∈ R.image y z := by
  let v : ∀ k, (R.packet k).Index → ℂ := Pi.single h u
  have hv (k : Fin R.p) : ∑ l, v k l • y ((R.packet k).row l) = 0 := by
    by_cases hk : k = h
    · subst k
      simpa [v] using hu
    simp [v,Pi.single_eq_of_ne hk]
  have eq : (∑ k, box (axis g) (R.middle y k (v k)) (z (R.packet k).i)) =
      box (axis g) (R.middle y h u) (z (R.packet h).i) := by
    rw [Finset.sum_eq_single h]
    · simp [v]
    · intro k _ hk
      change middleBox (axis g) _ _ = _
      simp [middle,v,Pi.single_eq_of_ne hk]
    · simp
  have hm := R.solve y z 0 v hv
  rwa [eq,show (∑ i, (0 : Fin R.n → ℂ) i • box (axis g)
    (valAt y (R.basic i).1) (valAt z (R.basic i).2)) = 0 by simp, zero_add] at hm

/-- Unprojected slot products only. The pure (ordinary) and tied
derivative cases share the same middle/third raw labels. -/
inductive Origin : Coords b → Fin r → Prop where
  | ordinary (j : Fin r) (h : R.hasKey (.inl j,.inl j)) : Origin (y j) j
  | charged (h : Fin R.p) (u : (R.packet h).Index → ℂ)
      (hu : ∑ l, u l • y ((R.packet h).row l) = 0) :
      Origin (R.middle y h u) (R.packet h).i

theorem of_origin {v : Coords b} {i : Fin r} (h : R.Origin y v i) :
    box (axis g) v (z i) ∈ R.image y z := by
  cases h with
  | ordinary j h => exact R.key_mem y z _ h
  | charged h u hu => exact R.charge_mem y z h u hu

theorem covers_of_boxes
    (h : ∀ v w, box (axis g) v w ∈ R.image y z) :
    covers (R.B.map (eval (pack y z))) (R.D.map (eval (pack y z))) := by
  intro t
  have ht := (R.image y z).sum_mem (t := Finset.univ)
    (fun j _ => h (axis j) (fun k => t (j,k)))
  obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp ht
  refine ⟨u,LinearMap.mem_ker.mp hu,?_⟩
  funext q
  have hh := congrFun he (g,q)
  change (∑ l, u l • R.factor l • box (axis g)
      (valAt y (R.key l).1) (valAt z (R.key l).2)) (g,q) = _ at hh
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,box,axis,if_true,
    one_mul,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ] at hh
  rw [mulVec_apply_eq_sum,← hh]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [R.output]
  change R.factor l * (valAt y (R.key l).1 q.1 * valAt z (R.key l).2 q.2) * u l = _
  ring

#print axioms charge_mem
#print axioms covers_of_boxes
end
end RectangularH3.Centered.Receiver
