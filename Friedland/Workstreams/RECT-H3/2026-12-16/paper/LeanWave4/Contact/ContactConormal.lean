import ContactPrivate

namespace RectangularH3.Contact

variable {K A B T C : Type*} [Field K] [DecidableEq A] [DecidableEq B]
  [Fintype A] [Fintype B]

def fullLiftLinear (d : T ↪ A) (e : T ↪ B) (i : T) :
    ((A → K) × (B → K)) →ₗ[K] (A × B → K) where
  toFun p := fullLift d e i p.1 p.2
  map_add' p q := by
    funext ⟨a,b⟩
    by_cases ha : a = d i <;> by_cases hb : b = e i <;>
      simp [fullLift,ha,hb,add_assoc,add_left_comm]
  map_smul' c p := by
    funext ⟨a,b⟩
    by_cases ha : a = d i <;> by_cases hb : b = e i <;>
      simp [fullLift,ha,hb,mul_add]

/-- A literal contraction with a family of bilinear forms. The
family may consist of genuine third-axis contractions of a tensor. -/
def conormalTest (F : C → A × B → K) : (A × B → K) →ₗ[K] (C → K) where
  toFun w c := ∑ p, F c p * w p
  map_add' u v := by
    funext c
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' a u := by
    funext c
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ac_rfl

theorem conormal_fullLift (F : C → A × B → K) (d : T ↪ A) (e : T ↪ B)
    (i : T) (u : A → K) (v : B → K) (c : C) :
    ((conormalTest F).comp (fullLiftLinear d e i)) (u,v) c =
      (∑ a, F c (a,e i) * u a) + (∑ b, F c (d i,b) * v b) := by
  classical
  change (∑ p, F c p * fullLift d e i u v p) = _
  simp only [fullLift,mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp [mul_ite]
  · rw [Fintype.sum_prod_type_right]
    simp [mul_ite]

#print axioms conormal_fullLift

/-- A concrete sufficient branch: some marked tangent annihilators
separate the first arms while killing the second arm. -/
theorem conormal_direct_first [Fintype T] (d : T ↪ A) (e : T ↪ B)
    (F : T → C → A × B → K) (u : T → A → K) (v : T → B → K)
    (hk : ∀ i c, (conormalTest (F i)) (fullLift d e i (u i) (v i)) c = 0)
    (hdiag : ∀ i, u i (d i) = 0 ∧ v i (e i) = 0)
    (h : ∀ a b, (∀ i, a ≠ d i ∨ b ≠ e i) →
      (∑ k, fullLift d e k (u k) (v k)) (a,b) = 0)
    (sep : ∀ i (w : A → K), (∀ a, a ∉ Set.range d → w a = 0) →
      w (d i) = 0 → w ≠ 0 →
      ∃ c, (∀ b, F i c (d i,b) = 0) ∧ (∑ a, F i c (a,e i) * w a) ≠ 0) :
    u = 0 ∧ v = 0 := by
  let Q := fun i => (conormalTest (F i)).comp (fullLiftLinear d e i)
  apply fullLift_direct d e u v Q (fun i => funext (hk i)) hdiag h
  left
  intro i hu hQ
  by_contra hne
  obtain ⟨c,hc,hn⟩ := sep i (u i) hu (hdiag i).1 hne
  have hz := congrFun hQ c
  change ((conormalTest (F i)).comp (fullLiftLinear d e i)) (u i,v i) c = 0 at hz
  rw [conormal_fullLift] at hz
  simp [hc] at hz
  exact hn hz

#print axioms conormal_direct_first

def crossCoordConormal (d : T ↪ A) (e : T ↪ B)
    (i j : T) (p : A × B) : K :=
  if p.1 = d j ∧ p.2 = e i ∧ d j ≠ d i then 1 else 0

omit [Fintype B] in
theorem crossCoord_separates (d : T ↪ A) (e : T ↪ B) (i : T) (w : A → K)
    (hs : ∀ a, a ∉ Set.range d → w a = 0) (hz : w (d i) = 0) (hn : w ≠ 0) :
    ∃ j : T, (∀ b, crossCoordConormal (K := K) d e i j (d i,b) = 0) ∧
      (∑ a, crossCoordConormal d e i j (a,e i) * w a) ≠ 0 := by
  classical
  have h : ∃ a, w a ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  obtain ⟨a,ha⟩ := h
  have hm : a ∈ Set.range d := by
    by_contra hnot
    exact ha (hs a hnot)
  obtain ⟨j,rfl⟩ := hm
  have hd : d j ≠ d i := fun h => ha (h.symm ▸ hz)
  refine ⟨j,?_,?_⟩
  · intro b
    simp [crossCoordConormal,Ne.symm hd]
  · simpa [crossCoordConormal,hd,ite_mul] using ha

#print axioms crossCoord_separates
end RectangularH3.Contact
