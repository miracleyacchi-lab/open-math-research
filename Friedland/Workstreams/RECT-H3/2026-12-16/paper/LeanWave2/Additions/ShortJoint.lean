import Target

/-! A simultaneous specialization principle for finitely many polynomial
rank tests, and its application to two-row slots of the diagonal format.
It is essential that the entries of all slot matrices depend on the same
variables and that the actual velocities assigned to distinct slots are
disjoint. Neither a dimension count nor separate generic choices alone
suffice. -/
namespace RectangularH3.ShortJoint
noncomputable section

open MvPolynomial
open scoped BigOperators

/-- Intersect a finite family of nonempty surjectivity loci. Use fixed
right inverses to build polynomial determinants; their product is nonzero. -/
theorem simultaneous {S I J V : Type*} [Fintype S] [Fintype I] [Fintype J]
    (M : S → Matrix I J (MvPolynomial V ℂ))
    (h : ∀ s : S, ∃ p : V → ℂ, Function.Surjective ((M s).map (eval p)).mulVec) :
    ∃ p : V → ℂ, ∀ s : S, Function.Surjective ((M s).map (eval p)).mulVec := by
  classical
  choose x hx using h
  have hb (s : S) := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (hx s)
  choose B hB using hb
  let det (s : S) := (M s * (B s).map (C : ℂ →+* MvPolynomial V ℂ)).det
  have he (s : S) (p : V → ℂ) :
      eval p (det s) = ((M s).map (eval p) * B s).det := by
    have hc : ((B s).map (C : ℂ →+* MvPolynomial V ℂ)).map (eval p) = B s := by
      ext i j; simp [Matrix.map_apply]
    unfold det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hc]
  have hn (s : S) : det s ≠ 0 := by
    have h1 : eval (x s) (det s) = 1 := by rw [he,hB,Matrix.det_one]
    intro hz
    rw [hz,map_zero] at h1
    exact zero_ne_one h1
  have hp : (∏ s : S, det s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun s _ => hn s)
  obtain ⟨p,hp'⟩ : ∃ p : V → ℂ, eval p (∏ s : S, det s) ≠ 0 := by
    by_contra! hall
    apply hp
    exact MvPolynomial.funext (fun p => by rw [hall p,map_zero])
  rw [map_prod] at hp'
  refine ⟨p,fun s => ?_⟩
  have hdet := Finset.prod_ne_zero_iff.mp hp' s (Finset.mem_univ s)
  rw [he] at hdet
  have hsur : Function.Surjective ((M s).map (eval p) * B s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨(B s).mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩

abbrev Slot (k : ℕ) := Option (Fin k)
abbrev Last (b k : ℕ) := Fin b ⊕ (Fin k × Bool)
abbrev Row (b k : ℕ) := Bool × Fin b × Last b k
abbrev Col (b k : ℕ) :=
  (Slot k × Fin b × Bool) ⊕ ((Fin b × Fin b) ⊕ (Fin b × Last b k))
abbrev Param (b k : ℕ) := Slot k × Fin b × (Fin b ⊕ Last b k)
abbrev Y (b k : ℕ) := Slot k → Fin b → Fin b → ℂ
abbrev Z (b k : ℕ) := Slot k → Fin b → Last b k → ℂ
abbrev U (b k : ℕ) := Slot k → Fin b → Bool → ℂ
abbrev Velo (b : ℕ) := Fin b → Fin b → ℂ
abbrev W (b k : ℕ) := Fin b → Last b k → ℂ
abbrev Goal (b k : ℕ) := Bool → Fin b → Last b k → ℂ

variable {b k : ℕ}

def slope (h : Fin b) : ℂ := h.val
def graph (e : Bool) (h : Fin b) : ℂ := if e then slope h else 1

/-- Only first-axis velocities into the elected slot and second/third-axis
velocities of its own labels are used. -/
def Good (s : Slot k) (y : Y b k) (z : Z b k) : Prop :=
  ∀ T : Goal b k, ∃ u : U b k, ∃ v : Velo b, ∃ w : W b k,
    ∀ e j l, T e j l =
      (∑ t : Slot k, ∑ h : Fin b, u t h e * (y t h j * z t h l)) +
      (∑ h : Fin b, graph e h * (v h j * z s h l)) +
      (∑ h : Fin b, graph e h * (y s h j * w h l))

def pY (p : Param b k → ℂ) : Y b k := fun t h j => p (t,h,.inl j)
def pZ (p : Param b k → ℂ) : Z b k := fun t h l => p (t,h,.inr l)
def point (y : Y b k) (z : Z b k) : Param b k → ℂ :=
  fun (t,h,v) => v.elim (y t h) (z t h)

def slotMatrix (s : Slot k) : Matrix (Row b k) (Col b k) (MvPolynomial (Param b k) ℂ) :=
  fun (e,j,l) q => match q with
  | .inl (t,h,e') => if e' = e then X (t,h,.inl j) * X (t,h,.inr l) else 0
  | .inr (.inl (h,j')) => if j' = j then C (graph e h) * X (s,h,.inr l) else 0
  | .inr (.inr (h,l')) => if l' = l then C (graph e h) * X (s,h,.inl j) else 0

theorem slot_action (s : Slot k) (p : Param b k → ℂ) (q : Col b k → ℂ)
    (e : Bool) (j : Fin b) (l : Last b k) :
    ((slotMatrix s).map (eval p)).mulVec q (e,j,l) =
      (∑ t : Slot k, ∑ h : Fin b,
        q (.inl (t,h,e)) * (pY p t h j * pZ p t h l)) +
      (∑ h : Fin b, graph e h * (q (.inr (.inl (h,j))) * pZ p s h l)) +
      (∑ h : Fin b, graph e h * (pY p s h j * q (.inr (.inr (h,l))))) := by
  change (∑ u : Col b k, eval p (slotMatrix s (e,j,l) u) * q u) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,slotMatrix,apply_ite, map_mul, eval_X, eval_C,
    map_zero, ite_mul, zero_mul, Fintype.sum_ite_eq', pY,pZ]
  simp only [mul_assoc, mul_comm, mul_left_comm, add_assoc]

theorem slot_iff (s : Slot k) (p : Param b k → ℂ) :
    Good s (pY p) (pZ p) ↔ Function.Surjective ((slotMatrix s).map (eval p)).mulVec := by
  constructor
  · intro hg T
    obtain ⟨u,v,w,h⟩ := hg (fun e j l => T (e,j,l))
    let q : Col b k → ℂ := fun q => match q with
      | .inl (t,h,e) => u t h e
      | .inr (.inl (h,j)) => v h j
      | .inr (.inr (h,l)) => w h l
    refine ⟨q,?_⟩
    funext ⟨e,j,l⟩
    rw [slot_action]
    exact (h e j l).symm
  · intro hs T
    obtain ⟨q,hq⟩ := hs (fun (e,j,l) => T e j l)
    refine ⟨fun t h e => q (.inl (t,h,e)), fun h j => q (.inr (.inl (h,j))),
      fun h l => q (.inr (.inr (h,l))), ?_⟩
    intro e j l
    exact (congrFun hq (e,j,l)).symm.trans (slot_action s p q e j l)

theorem joint (h : ∀ s : Slot k, ∃ y : Y b k, ∃ z : Z b k, Good s y z) :
    ∃ y : Y b k, ∃ z : Z b k, ∀ s : Slot k, Good s y z := by
  obtain ⟨p,hp⟩ := simultaneous (slotMatrix (b := b) (k := k)) (fun s => by
    obtain ⟨y,z,hg⟩ := h s
    exact ⟨point y z, (slot_iff s (point y z)).1 hg⟩)
  exact ⟨pY p,pZ p,fun s => (slot_iff s p).2 (hp s)⟩

#print axioms simultaneous
#print axioms joint

end
end RectangularH3.ShortJoint
