import CenteredWeight115

namespace RectangularH3.Centered
open Packet Filter Topology Matrix
noncomputable section
variable {a b c r : ℕ} {J : Type*} [Fintype J]

/-- One deformation, shared by all receivers and all assigned packets. -/
structure Motion (a r : ℕ) where
  x : ListOf r a
  f : ListOf r a
  E : ListOf r a
  P : Fin r → ℕ
  W : Fin r → ℕ
  hp : Function.Injective P
  hw : Function.Injective W

namespace Motion
variable (L : Motion a r) (y : ListOf r b) (z : ListOf r c)

def space : Submodule ℂ (Ambient a b c) :=
  limitRows fun ρ => transfer L.x y z L.f (coreSlope L.P ρ) (coreVel L.W L.E ρ)

def cost (i j : Fin r) := price (L.P i) (L.P j) (L.W i) (L.W j)

def lead (i j : Fin r) : Coords a := signedLead (L.P i) (L.P j) (L.W i) (L.W j) (L.E i) (L.E j)

def active (i j : Fin r) (t : ℕ) : Coords a :=
  if j ≠ i ∧ L.cost i j = t then L.lead i j else 0

theorem base : tangentRows L.x y z ≤ L.space y z := by
  intro v hv
  exact constant_mem fun _ _ => constant_mem fun _ _ => base_le_radial _ _ _ _ hv

theorem front_all (s : Fin r → ℂ) (p : Plan J L.x L.f s) :
    front L.x y z L.f s p ≤ L.space y z := by
  intro v hv
  refine ⟨fun _ => v,tendsto_const_nhds,?_⟩
  refine (usable_slopes L.P L.hp p.eval p.mid).mono fun ρ hs => ?_
  let p' : Plan J L.x L.f (coreSlope L.P ρ) := ⟨p.eval,p.mid,p.owner,p.dest,hs⟩
  exact front_le L.x y z L.f _ (coreVel L.W L.E ρ) p' hv

theorem full (i j : Fin r) (ho : L.x j = L.x i) (hf : L.f j = L.f i) :
    box (L.f i) (y j) (z i) ∈ L.space y z := by
  let s : Fin r → ℂ := fun l => if l = i then 0 else 1
  have hs : j = i ∨ s j ≠ s i := by
    by_cases h : j = i
    · exact .inl h
    exact .inr (by simp [s,h])
  let p : Plan Unit L.x L.f s := ⟨fun _ => i,fun _ => j,fun _ => ho,fun _ => hf,fun _ => hs⟩
  apply L.front_all y z s p
  apply (le_sup_right : LinearMap.range (pivotMap _ y z _ s p) ≤ front _ y z _ s p)
  refine ⟨fun _ => 1,?_⟩
  change (∑ _ : Unit, (1 : ℂ) • box (L.f i) (y j) (z i)) = _
  simp

theorem drift_paid (i j : Fin r) (ρ : ℂ) :
    drift y z (coreSlope L.P ρ) (coreVel L.W L.E ρ) i j =
      paid (L.P i) (L.P j) (L.W i) (L.W j)
        (box (L.E i) (y j) (z i)) (box (L.E j) (y j) (z i)) ρ := by
  rw [drift,box_sub,coreVel,coreVel,box_smul,box_smul]
  rfl

theorem lead_box (i j : Fin r) :
    box (L.lead i j) (y j) (z i) =
      signedLead (L.P i) (L.P j) (L.W i) (L.W j)
        (box (L.E i) (y j) (z i)) (box (L.E j) (y j) (z i)) := by
  rw [lead,signedLead,signedLead,box_smul]
  by_cases h : L.W j < L.W i
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h]
  funext p
  simp [box]

theorem term (i j : Fin r) (t : ℕ) (w : ℂ)
    (hc : j ≠ i → w ≠ 0 → t ≤ L.cost i j) :
    Tendsto (fun ρ => (ρ^t)⁻¹ • w •
      drift y z (coreSlope L.P ρ) (coreVel L.W L.E ρ) i j)
      (𝓝[≠] (0 : ℂ)) (𝓝 (w • box (L.active i j t) (y j) (z i))) := by
  by_cases hw : w = 0
  · simp only [hw,zero_smul,smul_zero]
    exact tendsto_const_nhds
  by_cases hj : j = i
  · subst j
    have hz : box (0 : Coords a) (y i) (z i) = 0 := by funext u; simp [box]
    simp [active,drift,hz]
  simp_rw [L.drift_paid y z i j,smul_comm _ w]
  have hp := L.hp.ne (Ne.symm hj)
  have hu := L.hw.ne (Ne.symm hj)
  rcases (hc hj hw).eq_or_lt with he | hl
  · rw [active,if_pos ⟨hj,he.symm⟩,L.lead_box y z,he]
    exact (paid_limit hp hu _ _).const_smul w
  rw [active,if_neg (fun h => hl.ne h.2.symm)]
  have hz : box (0 : Coords a) (y j) (z i) = 0 := by funext u; simp [box]
  rw [hz]
  exact (paid_after hp hu hl _ _).const_smul w

/-- A whole tied leading list is obtained in one common ambient space.
A coefficient solving an honest owner-pivot relation is sufficient. -/
theorem charged (i : Fin r) (j : J → Fin r) (t : ℕ)
    (ho : ∀ l, L.x (j l) = L.x i) (hf : ∀ l, L.f (j l) = L.f i)
    (w : J → ℂ)
    (hw : (∑ l, w l • pivot y z L.f i (j l)) ∈ tangentRows L.x y z)
    (hc : ∀ l, j l ≠ i → w l ≠ 0 → t ≤ L.cost i (j l)) :
    (∑ l, w l • box (L.active i (j l) t) (y (j l)) (z i)) ∈ L.space y z := by
  refine ⟨_,tendsto_finsetSum _ (fun l _ => L.term y z i (j l) t (w l) (hc l)),?_⟩
  refine (usable_slopes L.P L.hp (fun _ => i) j).mono fun ρ hu => ?_
  let p : Plan J L.x L.f (coreSlope L.P ρ) := ⟨fun _ => i,j,ho,hf,hu⟩
  rw [← Finset.smul_sum]
  exact (transfer L.x y z L.f (coreSlope L.P ρ) (coreVel L.W L.E ρ)).smul_mem _
    (overflow L.x y z L.f _ (coreVel L.W L.E ρ) p w hw)

theorem grid (h : L.space y z = ⊤) : GridSpan a b c r := by
  obtain ⟨ρ,_,hρ⟩ := exists_top h
  obtain ⟨θ,_,hθ⟩ := exists_top hρ
  obtain ⟨δ,_,hδ⟩ := exists_top hθ
  exact grid_of_complex (complex_of_top _ y z hδ)

#print axioms charged
#print axioms grid
end Motion
end
end RectangularH3.Centered
