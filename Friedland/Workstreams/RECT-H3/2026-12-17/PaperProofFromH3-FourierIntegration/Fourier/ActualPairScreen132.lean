import MixedContactStationary
import ContactColumns
import Mathlib.LinearAlgebra.StdBasis

/-! Actual double projection at a marked pair. The nonowner radial
columns test completely free marked coordinates, with a literal
coordinate placement proving their independence on one nonempty open. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Submodule Module
open scoped BigOperators
noncomputable section
variable {r a b c : ℕ}

abbrev Away132 {n : ℕ} (i : Fin n) := {l : Fin n // l ≠ i}

theorem card_away132 {n : ℕ} (i : Fin n) : Fintype.card (Away132 i) = n-1 := by
  simpa only [Fintype.card_fin,Fintype.card_subtype_eq] using
    (Fintype.card_subtype_compl (fun l => l = i))

def ownerScreen132 (z : Marks r a b c → ℂ) (t : Fin r) (i : Fin a) (j : Fin b) :
    PairSpace a b →ₗ[ℂ] ((Away132 j × Away132 i) → ℂ) where
  toFun v p :=
    yAt z t j * xAt z t i * v p.1.val p.2.val -
    yAt z t p.1.val * xAt z t i * v j p.2.val -
    yAt z t j * xAt z t p.2.val * v p.1.val i +
    yAt z t p.1.val * xAt z t p.2.val * v j i
  map_add' v w := by funext p; simp only [Pi.add_apply]; ring
  map_smul' q v := by funext p; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem ownerScreen_kills_pair132 (z : Marks r a b c → ℂ) (t : Fin r)
    (i : Fin a) (j : Fin b) (v : PairSpace a b)
    (hv : v ∈ LinearMap.range (pairLift (xAt z t) (yAt z t))) :
    ownerScreen132 z t i j v = 0 := by
  obtain ⟨u,rfl⟩ := hv
  funext p
  simp [ownerScreen132,pairLift,lift]
  ring

def cx132 (t : Fin r) (i : Fin a) : MvPolynomial (Marks r a b c) ℂ := X (.inl (t,.inl i))
def cy132 (t : Fin r) (j : Fin b) : MvPolynomial (Marks r a b c) ℂ := X (.inl (t,.inr j))

def screenMatrix132 (t : Fin r) (i : Fin a) (j : Fin b) :
    Matrix (Away132 j × Away132 i) (Away132 t) (MvPolynomial (Marks r a b c) ℂ) :=
  fun p l =>
    cy132 t j * cx132 t i * (cy132 l.val p.1.val * cx132 l.val p.2.val) -
    cy132 t p.1.val * cx132 t i * (cy132 l.val j * cx132 l.val p.2.val) -
    cy132 t j * cx132 t p.2.val * (cy132 l.val p.1.val * cx132 l.val i) +
    cy132 t p.1.val * cx132 t p.2.val * (cy132 l.val j * cx132 l.val i)

theorem screenMatrix_eval132 (z : Marks r a b c → ℂ) (t : Fin r) (i : Fin a)
    (j : Fin b) (l : Away132 t) :
    ((screenMatrix132 t i j).map (eval z)).col l =
      ownerScreen132 z t i j (radial (xAt z l.val) (yAt z l.val)) := by
  funext p
  simp only [Matrix.col,Matrix.transpose_apply,Matrix.map_apply,screenMatrix132,cx132,cy132,
    map_add,map_sub,map_mul,eval_X]
  rfl

def witnessScreen132 (t : Fin r) (i : Fin a) (j : Fin b)
    (g : Away132 t ↪ (Away132 j × Away132 i)) : Marks r a b c → ℂ
  | .inl (l,.inl w) =>
    if h : l=t then if w=i then 1 else 0 else if w=(g ⟨l,h⟩).2.val then 1 else 0
  | .inl (l,.inr w) =>
    if h : l=t then if w=j then 1 else 0 else if w=(g ⟨l,h⟩).1.val then 1 else 0
  | .inr _ => 0

set_option maxHeartbeats 180000 in
theorem screenMatrix_witness132 (t : Fin r) (i : Fin a) (j : Fin b)
    (g : Away132 t ↪ (Away132 j × Away132 i)) :
    Function.Injective ((screenMatrix132 (c := c) t i j).map
      (eval (witnessScreen132 t i j g))).mulVec := by
  classical
  let z : Marks r a b c → ℂ := witnessScreen132 t i j g
  apply Matrix.mulVec_injective_iff.mpr
  have he (l : Away132 t) : ((screenMatrix132 t i j).map (eval z)).col l =
      (Pi.single (g l) (1:ℂ) : (Away132 j × Away132 i) → ℂ) := by
    rw [screenMatrix_eval132]
    funext p
    have x0 : xAt z t i = 1 := by simp [z,witnessScreen132]
    have y0 : yAt z t j = 1 := by simp [z,witnessScreen132]
    have xP : xAt z t p.2.val = 0 := by simp [z,witnessScreen132,p.2.property]
    have yP : yAt z t p.1.val = 0 := by simp [z,witnessScreen132,p.1.property]
    have xL : xAt z l.val p.2.val = if p.2.val = (g l).2.val then 1 else 0 := by
      simp [z,witnessScreen132,l.property]
    have yL : yAt z l.val p.1.val = if p.1.val = (g l).1.val then 1 else 0 := by
      simp [z,witnessScreen132,l.property]
    change (yAt z t j * xAt z t i * (yAt z l.val p.1.val * xAt z l.val p.2.val) -
      yAt z t p.1.val * xAt z t i * (yAt z l.val j * xAt z l.val p.2.val) -
      yAt z t j * xAt z t p.2.val * (yAt z l.val p.1.val * xAt z l.val i) +
      yAt z t p.1.val * xAt z t p.2.val * (yAt z l.val j * xAt z l.val i)) = _
    rw [x0,y0,xP,yP,xL,yL]
    simp only [one_mul,zero_mul,mul_zero,sub_zero,add_zero]
    by_cases h : p = g l
    · subst p; simp
    · have hne : ¬(p.1.val = (g l).1.val ∧ p.2.val = (g l).2.val) := by
        intro hh
        exact h (Prod.ext (Subtype.ext hh.1) (Subtype.ext hh.2))
      rcases not_and_or.mp hne with hj|hi
      · simp [hj,Pi.single_eq_of_ne h]
      · simp [hi,Pi.single_eq_of_ne h]
  rw [funext he]
  exact (Pi.linearIndependent_single_one (Away132 j × Away132 i) ℂ).comp g g.injective

theorem screen_independent_open132 (t : Fin r) (i : Fin a) (j : Fin b)
    (hroom : r-1 ≤ (a-1)*(b-1)) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun l : Away132 t =>
        ownerScreen132 z t i j (radial (xAt z l.val) (yAt z l.val)))) := by
  have hcard : Fintype.card (Away132 t) ≤ Fintype.card (Away132 j × Away132 i) := by
    rw [Fintype.card_prod,card_away132,card_away132,card_away132,Nat.mul_comm]
    exact hroom
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  apply (Contact.generic_injective (screenMatrix132 (c := c) t i j)
    ⟨witnessScreen132 t i j g, screenMatrix_witness132 t i j g⟩).mono
  intro z hz
  have h := Matrix.mulVec_injective_iff.mp hz
  have he : ((screenMatrix132 t i j).map (eval z)).col =
      (fun l : Away132 t => ownerScreen132 z t i j (radial (xAt z l.val) (yAt z l.val))) :=
    funext (screenMatrix_eval132 z t i j)
  rwa [he] at h

theorem transverse_at_of_screen132 (z : Marks r a b c → ℂ) (t : Fin r) (i : Fin a) (j : Fin b)
    (h : LinearIndependent ℂ (fun l : Away132 t =>
      ownerScreen132 z t i j (radial (xAt z l.val) (yAt z l.val)))) :
    LinearMap.range (pairLift (xAt z t) (yAt z t)) ⊓ allRadials z =
      span ℂ {radial (xAt z t) (yAt z t)} := by
  classical
  let R (i : Fin r) := radial (xAt z i) (yAt z i)
  let U := span ℂ {R t}
  let V := span ℂ (Set.range (fun l : Away132 t => R l.val))
  let T := LinearMap.range (pairLift (xAt z t) (yAt z t))
  have ht : U ≤ T := by
    apply (span_singleton_le_iff_mem _ _).mpr
    refine ⟨(xAt z t,0),?_⟩
    funext v w
    simp [pairLift,lift,R,radial]
  have hd : allRadials z ≤ U ⊔ V := by
    apply span_le.mpr
    rintro _ ⟨l,rfl⟩
    by_cases hl : l=t
    · subst l
      exact mem_sup_left (subset_span (Set.mem_singleton _))
    · exact mem_sup_right (subset_span ⟨⟨l,hl⟩,rfl⟩)
  apply le_antisymm _ (le_inf ht ((span_singleton_le_iff_mem _ _).mpr
    (subset_span (Set.mem_range_self t))))
  intro v hv
  obtain ⟨u,hu,w,hw,he⟩ := mem_sup.mp (hd hv.2)
  have hwT : w ∈ T := by
    have hp : u + w ∈ T := he.symm ▸ hv.1
    exact (T.add_mem_iff_right (ht hu)).mp hp
  obtain ⟨d,hd'⟩ := (mem_span_range_iff_exists_fun ℂ).mp hw
  have eq := ownerScreen_kills_pair132 z t i j w hwT
  rw [←hd',map_sum] at eq
  simp only [map_smul] at eq
  have hz' := Fintype.linearIndependent_iff.mp h d eq
  rw [←he,←hd']
  simpa only [hz',zero_smul,Finset.sum_const_zero,add_zero] using hu

theorem transverse_open132 (i : Fin a) (j : Fin b)
    (hroom : r-1 ≤ (a-1)*(b-1)) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∀ t, LinearMap.range (pairLift (xAt z t) (yAt z t)) ⊓ allRadials z =
        span ℂ {radial (xAt z t) (yAt z t)}) := by
  apply Contact.generic_forall
  intro t
  exact (screen_independent_open132 t i j hroom).mono
    (fun z hz => transverse_at_of_screen132 z t i j hz)

#print axioms screenMatrix_witness132
#print axioms transverse_open132
end
end RectangularH3.FortyEight.Mixed
