import ControlMatrix57
import OwnerBill57
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! The polynomial control open for the pair-tangent wires. -/
namespace RectangularH3.FortyEight.Test57
open Module MvPolynomial
noncomputable section
open scoped Classical
variable {a b r k n : ℕ} (D : Test57 a b r k n)

abbrev Velocity (a b : ℕ) := (Fin a → ℂ) × (Fin b → ℂ)
def axis : Fin a ⊕ Fin b → Velocity a b :=
  Sum.elim (fun i => (Pi.single i 1,0)) (fun j => (0,Pi.single j 1))

theorem velocity_sum (x : Velocity a b) :
    (∑ i, x.1 i • axis (b:=b) (Sum.inl i)) +
      (∑ j, x.2 j • axis (a:=a) (Sum.inr j)) = x := by
  ext i <;> simp [axis,Prod.fst_sum,Prod.snd_sum,Pi.single_apply,mul_ite,Finset.sum_apply]

def ink (z : Marks25 r a b → ℂ) (i : Wire (r:=r) (k:=k) (n:=n)) (j : Fin a ⊕ Fin b) :=
  (D.openArm i).elim (0 : Pair31 a b) (fun l => pairMap28 z l (axis j))

theorem ink_span (z : Marks25 r a b → ℂ) (i : Wire (r:=r) (k:=k) (n:=n)) :
    Submodule.span ℂ (Set.range (D.ink z i)) = (D.openArm i).elim ⊥ (tang z) := by
  cases h : D.openArm i with
  | none =>
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    simp [ink,h]
  | some l =>
    have hk : D.ink z i = (fun j => pairMap28 z l (axis j)) := by
      funext j
      simp only [ink,h,Option.elim_some]
    rw [hk,Option.elim_some]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨axis j,rfl⟩
    · rintro _ ⟨x,rfl⟩
      rw [← velocity_sum x,map_add,map_sum,map_sum]
      apply Submodule.add_mem <;> apply Submodule.sum_mem <;> intro j _ <;>
        rw [map_smul] <;> apply Submodule.smul_mem
      · exact Submodule.subset_span ⟨.inl j,rfl⟩
      · exact Submodule.subset_span ⟨.inr j,rfl⟩

def symRad (l : Fin r) (j : Fin b) (p : Fin a) : MvPolynomial (Marks25 r a b) ℂ :=
  X (l,.inr j)*X (l,.inl p)
def symArm (l : Fin r) (v : Velocity a b) (j : Fin b) (p : Fin a) :
    MvPolynomial (Marks25 r a b) ℂ :=
  X (l,.inr j)*C (v.1 p) + C (v.2 j)*X (l,.inl p)

def panel : Panel57 (Wire (r:=r) (k:=k) (n:=n)) (Fin r ⊕ (Fin a ⊕ Fin b))
    (Marks25 r a b) a b where
  signal := Sum.elim symRad (fun p => symArm (D.owner p.1) (D.direction p.1 p.2))
  correction i := Sum.elim symRad (fun j =>
    (D.openArm i).elim 0 (fun l => symArm l (axis j)))

theorem signal_value (z : Marks25 r a b → ℂ) :
    D.panel.samples z = D.input z := by
  funext i j p
  rcases i with i|i <;>
    simp only [panel,Panel57.samples,input,sample,Sum.elim_inl,Sum.elim_inr,
      sectionValue28,symRad,symArm,map_mul,map_add,eval_X,eval_C]
  rfl

theorem cost_value (z : Marks25 r a b → ℂ) (i : Wire (r:=r) (k:=k) (n:=n)) :
    D.panel.cost z i = D.cost z i := by
  have h₁ (l : Fin r) : D.panel.adjust z i (.inl l) = Radial25 z l := by
    funext j p
    simp only [Panel57.adjust,panel,Sum.elim_inl,sectionValue28,symRad,map_mul,eval_X]
  have h₂ (l : Fin a ⊕ Fin b) : D.panel.adjust z i (.inr l) = D.ink z i l := by
    funext j p
    cases h : D.openArm i
    · simp [Panel57.adjust,panel,sectionValue28,ink,h]
    · simp only [Panel57.adjust,panel,Sum.elim_inr,sectionValue28,symArm,
        ink,h,Option.elim_some,map_add,map_mul,eval_X,eval_C]
      rfl
  unfold Panel57.cost cost
  rw [← D.ink_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l|l,rfl⟩
    · rw [h₁]
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self l))
    · rw [h₂]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self l))
  · apply sup_le <;> apply Submodule.span_le.mpr <;> rintro _ ⟨l,rfl⟩
    · exact Submodule.subset_span ⟨_,h₁ l⟩
    · exact Submodule.subset_span ⟨_,h₂ l⟩

theorem panel_iff (z : Marks25 r a b → ℂ) : D.panel.Controls z ↔ D.Control z := by
  unfold Panel57.Controls Control
  simp only [D.signal_value,D.cost_value]

theorem control_open (z : Marks25 r a b → ℂ) (h : D.Control z) :
    Contact.Generic D.Control := by
  exact (D.panel.generic_controls z ((D.panel_iff z).mpr h)).mono
    (fun x hx => (D.panel_iff x).mp hx)

#print axioms velocity_sum
#print axioms cost_value
#print axioms control_open
end
end RectangularH3.FortyEight.Test57

/-! The quotient witness may use coordinates adapted to the chains.
It is enough to verify its kernel is covered by the radial products;
independence is then a conclusion, not a hypothesis. -/
namespace RectangularH3.FortyEight.Test57
open Module
noncomputable section
open scoped Classical
variable {a b r k n : ℕ} {Q : Type} [AddCommGroup Q] [Module ℂ Q]
  [FiniteDimensional ℂ Q] (D : Test57 a b r k n) (z : Marks25 r a b → ℂ)
  (F : Pair31 a b →ₗ[ℂ] Q)

def Reduced58 : Prop :=
  ∀ W : Fin k → Fin n → Q, ∃ B : Pair31 a b →ₗ[ℂ] Q,
    (∀ i, B (Radial25 z (D.owner i))=0) ∧
    (∀ l, B (Radial25 z l) ∈ (tang z l).map F) ∧
    ∀ i j, B (D.sample z i j)-W i j ∈ (tang z (D.owner i)).map F

theorem complete_kernel58 (hc : r+finrank ℂ Q=a*b) (hk : LinearMap.ker F≤radial z) :
    LinearIndependent ℂ (Radial25 z) ∧ LinearMap.range F=⊤ := by
  have h₀ : finrank ℂ (Pair31 a b)=a*b := by
    rw [finrank_pi_fintype]
    simp [Nat.mul_comm b a]
  have h₁ : finrank ℂ (LinearMap.range F)+finrank ℂ (LinearMap.ker F)=finrank ℂ (Pair31 a b) :=
    F.finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range F).finrank_le
  have h₃ : finrank ℂ (LinearMap.ker F) ≤ finrank ℂ (radial z) := Submodule.finrank_mono hk
  have h₄ : finrank ℂ (radial z)≤r :=
    le_trans (finrank_range_le_card (R:=ℂ) _) (Fintype.card_fin _).le
  constructor
  · apply linearIndependent_iff_card_le_finrank_span.mpr
    rw [Fintype.card_fin]
    change r≤finrank ℂ (radial z)
    omega
  · apply Submodule.eq_top_of_finrank_eq
    omega

omit [FiniteDimensional ℂ Q] in
theorem pullback58 (hk : LinearMap.ker F≤radial z)
    {x : Pair31 a b} {l : Fin r} (h : F x∈(tang z l).map F) :
    x ∈ radial z ⊔ tang z l := by
  obtain ⟨u,hu,he⟩ := h
  refine Submodule.mem_sup.mpr ⟨x-u,hk ?_,u,hu,sub_add_cancel _ _⟩
  rw [LinearMap.mem_ker,map_sub,he,sub_self]

theorem lift58 (hc : r+finrank ℂ Q=a*b) (hk : LinearMap.ker F≤radial z)
    (h : D.Reduced58 z F) : D.Control z := by
  obtain ⟨hi,ho⟩ := complete_kernel58 z F hc hk
  obtain ⟨G,hG⟩ := F.exists_rightInverse_of_surjective ho
  have hg (x : Q) : F (G x)=x := LinearMap.congr_fun hG x
  intro X
  obtain ⟨A,hA⟩ := Layout52.independent_extension52 (Radial25 z) hi (X ∘ Sum.inl)
  let U (i : Fin k) (j : Fin n) := X (.inr (i,j))-A (D.sample z i j)
  obtain ⟨B,hb,hb',hw⟩ := h (fun i j => F (U i j))
  refine ⟨A+G.comp B,?_⟩
  rintro (l|⟨i,j⟩)
  · change (A+G.comp B) (Radial25 z l)-X (.inl l) ∈ _
    rw [LinearMap.add_apply,LinearMap.comp_apply,hA,Function.comp_apply,add_sub_cancel_left]
    by_cases hl : l ∈ Set.range D.owner
    · obtain ⟨i,rfl⟩ := hl
      rw [hb,map_zero]
      exact Submodule.zero_mem _
    · simp only [cost,openArm,Sum.elim_inl,if_neg hl,Option.elim_some]
      apply pullback58 z F hk
      rw [hg]
      exact hb' _
  · change (A+G.comp B) (D.sample z i j)-X (.inr (i,j)) ∈
      radial z ⊔ tang z (D.owner i)
    apply pullback58 z F hk
    rw [map_sub,LinearMap.add_apply,map_add,LinearMap.comp_apply,hg]
    have hv := hw i j
    unfold U at hv
    rw [map_sub] at hv
    have he : F (A (D.sample z i j)) + B (D.sample z i j) - F (X (.inr (i,j))) =
        B (D.sample z i j) - (F (X (.inr (i,j))) - F (A (D.sample z i j))) := by abel
    rw [he]
    exact hv

theorem open58 (hc : r+finrank ℂ Q=a*b) (hk : LinearMap.ker F≤radial z)
    (h : D.Reduced58 z F) : Contact.Generic D.Control :=
  D.control_open z (D.lift58 z F hc hk h)

#print axioms complete_kernel58
#print axioms lift58
#print axioms open58
end
end RectangularH3.FortyEight.Test57
