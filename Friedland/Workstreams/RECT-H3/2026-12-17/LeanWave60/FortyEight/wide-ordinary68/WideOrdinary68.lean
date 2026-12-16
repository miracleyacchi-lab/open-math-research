import WideOwners67
import ChainSlots58
import FoldRestriction52
import Mathlib.LinearAlgebra.BilinearMap

/-!
FORTYEIGHT §1.3: lift the simultaneous exceptional-arm prescription
through all active ordinary cells, without assuming those tests already
have full rank. Only the projected axis vectors are required independent.
The two owners need not use a common basis for their ordinary tests.
-/
namespace RectangularH3.FortyEight.Wide67
open Classical
noncomputable section
variable {a b : ℕ} {J : Type}

abbrev Mat (a b : ℕ) := Fin a → Fin b → ℂ
abbrev Vec (a : ℕ) := Fin a → ℂ

/-- Coordinate projection deleting the marked and exceptional directions. -/
def cut (U : Fin a → Prop) : Vec a →ₗ[ℂ] Vec a :=
  array58 (fun i => if U i then 0 else atom52 i)

theorem cut_vanish (U : Fin a → Prop) (i : Fin a) (hi : U i) :
    cut U (atom52 i) = 0 := by
  rw [cut,array_atom58,if_pos hi]

/-- One independent list of second marks; only within each individual
column is independence of the first marks required. -/
structure Tests (a b : ℕ) (U : Fin a → Prop) (V : Fin b → Prop) where
  I : Type
  R : I → Type
  x : ∀ i, R i → Vec a
  y : I → Vec b
  left : ∀ i, LinearIndependent ℂ (cut U ∘ x i)
  right : LinearIndependent ℂ (cut V ∘ y)

namespace Tests
variable {U : Fin a → Prop} {V : Fin b → Prop} (W : Tests a b U V)

def hits (F : Mat a b) (p : ∀ t, W.R t → ℂ) : Prop :=
  ∀ t j, table58 F (outer52 (W.x t j) (W.y t)) = p t j

theorem paint (p : ∀ t, W.R t → ℂ) :
    ∃ Z : Mat a b, (∀ i k, (U i ∨ V k) → Z i k = 0) ∧ W.hits Z p := by
  choose H hH using fun t => Layout52.independent_extension52 (cut U ∘ W.x t) (W.left t) (p t)
  obtain ⟨M,hM⟩ := Layout52.independent_extension52 (cut V ∘ W.y) W.right H
  let Z : Mat a b := fun i k => M (cut V (atom52 k)) (cut U (atom52 i))
  have hmap (x : Vec a) (y : Vec b) :
      table58 Z (outer52 x y) = M (cut V y) (cut U x) := by
    have h : (table58 Z).comp (column58 y) = (M (cut V y)).comp (cut U) := by
      apply atom_ext58
      intro i
      have h' : (table58 Z).comp (outer52 (atom52 i)) =
          (M.comp (cut V)).flip (cut U (atom52 i)) := by
        apply atom_ext58
        intro k
        exact table_dot58 Z i k
      exact LinearMap.congr_fun h' y
    exact LinearMap.congr_fun h x
  refine ⟨Z,?_,?_⟩
  · intro i k h
    unfold Z
    rcases h with h|h
    · rw [cut_vanish U i h,map_zero]
    · rw [cut_vanish V k h]
      exact LinearMap.congr_fun (map_zero M) _
  · intro t j
    have h : M (cut V (W.y t)) = H t := hM t
    rw [hmap,h]
    exact hH t j

theorem adjust (F : Mat a b) (p : ∀ t, W.R t → ℂ) :
    ∃ G : Mat a b, (∀ i k, (U i ∨ V k) → G i k = F i k) ∧ W.hits G p := by
  obtain ⟨Z,hZ,hp⟩ := W.paint (fun t j => p t j - table58 F (outer52 (W.x t j) (W.y t)))
  have hsum : table58 (F+Z) = table58 F + table58 Z := by
    apply dots_ext58
    intro i k
    exact (table_dot58 (F+Z) i k).trans
      ((congrArg₂ (· + ·) (table_dot58 F i k) (table_dot58 Z i k)).symm)
  refine ⟨F+Z,?_,?_⟩
  · intro i k h
    change F i k + Z i k = _
    rw [hZ i k h,add_zero]
  · intro t j
    rw [hsum,LinearMap.add_apply,hp t j,add_comm,sub_add_cancel]

#print axioms paint
#print axioms adjust
end Tests

namespace Frame
variable (D : Frame ℂ (Fin a) (Fin b) J)

def rows (U : Fin a → Prop) (i : Fin a) := U i ∨ ∃ j, D.X j = i
def cols (V : Fin b → Prop) (k : Fin b) := V k ∨ ∃ j, D.Y j = k

theorem keep_arms {U : Fin a → Prop} {V : Fin b → Prop}
    (W : Tests a b (D.rows U) (D.cols V)) (p : ∀ t, W.R t → ℂ)
    (F : Mat a b) (hF : D.admissible U V F) :
    ∃ G : Mat a b, D.admissible U V G ∧ W.hits G p ∧
      (∀ j i, G i (D.Y j) = F i (D.Y j)) ∧ (∀ j k, G (D.X j) k = F (D.X j) k) := by
  obtain ⟨G,hG,hit⟩ := W.adjust F p
  have hy (j i) : G i (D.Y j) = F i (D.Y j) := hG _ _ (.inr (.inr ⟨j,rfl⟩))
  have hx (j k) : G (D.X j) k = F (D.X j) k := hG _ _ (.inl (.inr ⟨j,rfl⟩))
  refine ⟨G,⟨?_,fun j => (hx j _).trans (hF.2 j)⟩,hit,hy,hx⟩
  intro i k h
  refine Eq.trans ?_ (hF.1 i k h)
  rcases h with h|h
  · exact hG i k (.inl (.inl h))
  · exact hG i k (.inr (.inl h))

/-- For each of two supporting owners prescribe its own ordinary cells
independently, while jointly prescribing every exceptional arm. -/
theorem onto_fixed
    (W : Tests a b (D.rows D.U) (D.cols D.V))
    (Z : Tests a b (D.rows D.S) (D.cols D.T))
    (p : ∀ t, W.R t → ℂ) (q : ∀ t, Z.R t → ℂ)
    (P : J → Vec a) (Q : J → Vec b)
    (hp : ∀ j, P j (D.X j) = 0) (hq : ∀ j, Q j (D.Y j) = 0) :
    ∃ F G : Mat a b, D.admissible D.U D.V F ∧ D.admissible D.S D.T G ∧
      W.hits F p ∧ Z.hits G q ∧
      (∀ j i, D.l j * F i (D.Y j) + D.r j * G i (D.Y j) = P j i) ∧
      (∀ j k, D.l j * F (D.X j) k + D.r j * G (D.X j) k = Q j k) := by
  obtain ⟨F,G,hF,hG,hP,hQ⟩ := D.onto P Q hp hq
  obtain ⟨F',hf,hw,hy,hx⟩ := D.keep_arms W p F hF
  obtain ⟨G',hg,hz,hy',hx'⟩ := D.keep_arms Z q G hG
  refine ⟨F',G',hf,hg,hw,hz,?_,?_⟩
  · intro j i
    rw [hy,hy',hP]
  · intro j k
    rw [hx,hx',hQ]

#print axioms keep_arms
#print axioms onto_fixed
end Frame
end
end RectangularH3.FortyEight.Wide67
