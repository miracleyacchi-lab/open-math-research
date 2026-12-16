import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
FORTYEIGHT §1.3, projected two-owner test. In coordinates adapted to the
exceptional vectors and the two independent owner spans, construct the
two dual matrices simultaneously, entry by entry, for *all* exceptions.
The contraction at the end includes arbitrary third-axis derivatives.
No hypothesis of independence or surjectivity of the desired outputs.
-/

namespace RectangularH3.FortyEight.Wide67
variable {K A B J : Type} [Field K]

/-- Coordinate masks for the two owners, and the two supporting
coordinates of each exceptional third vector. -/
structure Frame (K A B J : Type) [Field K] where
  X : J → A
  Y : J → B
  xin : Function.Injective X
  yin : Function.Injective Y
  U : A → Prop
  V : B → Prop
  S : A → Prop
  T : B → Prop
  apartA : ∀ i, U i → S i → False
  apartB : ∀ k, V k → T k → False
  cleanA : ∀ j, ¬ U (X j) ∧ ¬ S (X j)
  cleanB : ∀ j, ¬ V (Y j) ∧ ¬ T (Y j)
  l : J → K
  r : J → K
  left_ne : ∀ j, l j ≠ 0
  right_ne : ∀ j, r j ≠ 0
  minor : ∀ i j, i ≠ j → l i * r j - r i * l j ≠ 0

private theorem single (a b p : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (L R : Prop) (h : L → R → False) :
    ∃ u v : K, (L → u = 0) ∧ (R → v = 0) ∧ a*u + b*v = p := by
  by_cases hl : L
  · refine ⟨0,p/b,fun _ => rfl,fun hr => False.elim (h hl hr),?_⟩
    rw [mul_zero,zero_add,mul_div_cancel₀ _ hb]
  · refine ⟨p/a,0,fun he => False.elim (hl he),fun _ => rfl,?_⟩
    rw [mul_zero,add_zero,mul_div_cancel₀ _ ha]

private theorem double (a b c d p q : K) (h : a*d-b*c ≠ 0) :
    ∃ u v : K, a*u+b*v=p ∧ c*u+d*v=q := by
  refine ⟨(p*d-b*q)/(a*d-b*c),(a*q-p*c)/(a*d-b*c),?_,?_⟩
  · rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff h]
    ring
  · rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff h]
    ring

namespace Frame
variable (D : Frame K A B J)

/-- Both owner masks, separate radial equations, then the actual
exceptional first- and second-arm contractions at a single cell. -/
def cell (P : J → A → K) (Q : J → B → K) (i : A) (k : B) (z : K × K) : Prop :=
  ((D.U i ∨ D.V k) → z.1 = 0) ∧
  ((D.S i ∨ D.T k) → z.2 = 0) ∧
  (∀ j, D.X j = i → D.Y j = k → z.1 = 0 ∧ z.2 = 0) ∧
  (∀ j, D.Y j = k → D.l j*z.1 + D.r j*z.2 = P j i) ∧
  (∀ j, D.X j = i → D.l j*z.1 + D.r j*z.2 = Q j k)

private theorem solve (P : J → A → K) (Q : J → B → K)
    (hp : ∀ j, P j (D.X j) = 0) (hq : ∀ j, Q j (D.Y j) = 0)
    (i : A) (k : B) : ∃ z, D.cell P Q i k z := by
  by_cases hu : ∃ j, D.X j = i
  · obtain ⟨u,rfl⟩ := hu
    by_cases hv : ∃ j, D.Y j = k
    · obtain ⟨v,rfl⟩ := hv
      by_cases he : v = u
      · subst v
        refine ⟨(0,0),fun _ => rfl,fun _ => rfl,fun _ _ _ => ⟨rfl,rfl⟩,?_,?_⟩
        · intro j hj
          obtain rfl := D.yin hj
          simp [hp]
        · intro j hj
          obtain rfl := D.xin hj
          simp [hq]
      · obtain ⟨f,g,hl,hr⟩ := double (D.l v) (D.r v) (D.l u) (D.r u)
          (P v (D.X u)) (Q u (D.Y v)) (D.minor v u he)
        refine ⟨(f,g),?_,?_,?_,?_,?_⟩
        · intro h
          exact False.elim (h.elim (D.cleanA u).1 (D.cleanB v).1)
        · intro h
          exact False.elim (h.elim (D.cleanA u).2 (D.cleanB v).2)
        · intro j hj hk
          exact False.elim (he ((D.yin hk).symm.trans (D.xin hj)))
        · intro j hj
          obtain rfl := D.yin hj
          exact hl
        · intro j hj
          obtain rfl := D.xin hj
          exact hr
    · obtain ⟨f,g,hf,hg,hval⟩ := single (D.l u) (D.r u) (Q u k)
        (D.left_ne u) (D.right_ne u) (D.V k) (D.T k) (D.apartB k)
      refine ⟨(f,g),?_,?_,fun j _ h => False.elim (hv ⟨j,h⟩),
        fun j h => False.elim (hv ⟨j,h⟩),?_⟩
      · exact fun h => hf (h.resolve_left (D.cleanA u).1)
      · exact fun h => hg (h.resolve_left (D.cleanA u).2)
      · intro j hj
        obtain rfl := D.xin hj
        exact hval
  · by_cases hv : ∃ j, D.Y j = k
    · obtain ⟨v,rfl⟩ := hv
      obtain ⟨f,g,hf,hg,hval⟩ := single (D.l v) (D.r v) (P v i)
        (D.left_ne v) (D.right_ne v) (D.U i) (D.S i) (D.apartA i)
      refine ⟨(f,g),?_,?_,fun j h _ => False.elim (hu ⟨j,h⟩),
        ?_,fun j h => False.elim (hu ⟨j,h⟩)⟩
      · exact fun h => hf (h.resolve_right (D.cleanB v).1)
      · exact fun h => hg (h.resolve_right (D.cleanB v).2)
      · intro j hj
        obtain rfl := D.yin hj
        exact hval
    · exact ⟨(0,0),fun _ => rfl,fun _ => rfl,fun _ _ _ => ⟨rfl,rfl⟩,
        fun j h => False.elim (hv ⟨j,h⟩),fun j h => False.elim (hu ⟨j,h⟩)⟩

/-- The owner matrix kills both marked spans and every exceptional radial. -/
def admissible (I : A → Prop) (H : B → Prop) (F : A → B → K) : Prop :=
  (∀ i k, (I i ∨ H k) → F i k = 0) ∧ (∀ j, F (D.X j) (D.Y j) = 0)

/-- Joint exceptional restrictions are onto the full product of the
two radial-free arm spaces. The same two matrices realize every label. -/
theorem onto (P : J → A → K) (Q : J → B → K)
    (hp : ∀ j, P j (D.X j) = 0) (hq : ∀ j, Q j (D.Y j) = 0) :
    ∃ F G : A → B → K, D.admissible D.U D.V F ∧ D.admissible D.S D.T G ∧
      (∀ j i, D.l j * F i (D.Y j) + D.r j * G i (D.Y j) = P j i) ∧
      (∀ j k, D.l j * F (D.X j) k + D.r j * G (D.X j) k = Q j k) := by
  let Z := fun i k => Classical.choose (D.solve P Q hp hq i k)
  have hZ (i k) : D.cell P Q i k (Z i k) := Classical.choose_spec (D.solve P Q hp hq i k)
  exact ⟨fun i k => (Z i k).1,fun i k => (Z i k).2,
    ⟨fun i k => (hZ i k).1,fun j => ((hZ _ _).2.2.1 j rfl rfl).1⟩,
    ⟨fun i k => (hZ i k).2.1,fun j => ((hZ _ _).2.2.1 j rfl rfl).2⟩,
    fun j i => (hZ i _).2.2.2.1 j rfl,fun j k => (hZ _ k).2.2.2.2 j rfl⟩

variable [Fintype A] [Fintype B] [Fintype J]

/-- Contract one slice against the differential at coordinate points
(e_Xj,e_Yj,z_j); w j and d j are this slice of z_j and its velocity. -/
def contract (w : J → K) (F : A → B → K)
    (u : J → A → K) (v : J → B → K) (d : J → K) : K :=
  ∑ j, ((∑ i, u j i * (w j * F i (D.Y j))) +
        (∑ k, v j k * (w j * F (D.X j) k)) + d j * F (D.X j) (D.Y j))

theorem tangent (P : J → A → K) (Q : J → B → K)
    (hp : ∀ j, P j (D.X j) = 0) (hq : ∀ j, Q j (D.Y j) = 0) :
    ∃ F G : A → B → K, D.admissible D.U D.V F ∧ D.admissible D.S D.T G ∧
      ∀ (u : J → A → K) (v : J → B → K) (d e : J → K),
        D.contract D.l F u v d + D.contract D.r G u v e =
        ∑ j, ((∑ i, u j i * P j i) + (∑ k, v j k * Q j k)) := by
  obtain ⟨F,G,hF,hG,hP,hQ⟩ := D.onto P Q hp hq
  refine ⟨F,G,hF,hG,?_⟩
  intro u v d e
  unfold contract
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hF.2 j,hG.2 j,mul_zero,mul_zero,add_zero,add_zero,add_add_add_comm]
  apply congrArg₂ (· + ·)
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add,hP]
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_add,hQ]

#print axioms onto
#print axioms tangent
end Frame
end RectangularH3.FortyEight.Wide67
