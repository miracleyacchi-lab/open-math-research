import PacketOverflowExterior

/-! Different tests can have different pivot/exterior partitions, each
included in the same original list of raw label coordinates. Their
hypotheses are imposed on one common assignment, not on each own witness. -/
namespace RectangularH3.Packet.Overflow
open MvPolynomial

theorem chart_include {V W : Type*} (e : V ↪ W) {A : (V → ℂ) → Prop}
    (h : Chart A) : Chart (fun p => A (p ∘ e)) := by
  classical
  have hs : Function.Surjective (fun p : W → ℂ => fun i => eval p (X (e i) : MvPolynomial W ℂ)) := by
    intro v
    refine ⟨Function.extend e v (fun _ => 0), ?_⟩
    funext i
    simpa only [eval_X] using e.injective.extend_apply v (fun _ => 0) i
  simpa only [eval_X,Function.comp_def] using chart_pullback _ hs h

theorem chart_intersection {G W : Type*} [Fintype G] {V : G → Type*}
    (e : ∀ i, V i ↪ W) (A : ∀ i, (V i → ℂ) → Prop)
    (h : ∀ i, Chart (A i)) :
    Chart (fun p : W → ℂ => ∀ i, A i (p ∘ e i)) :=
  Chart.all fun i => chart_include (e i) (h i)

theorem common_original {G W : Type*} [Fintype G] {V : G → Type*}
    (e : ∀ i, V i ↪ W) (A : ∀ i, (V i → ℂ) → Prop)
    (h : ∀ i, Chart (A i)) :
    ∃ p : W → ℂ, ∀ i, A i (p ∘ e i) :=
  (chart_intersection e A h).ex

/-- For one test, label lists may use any disjoint pivot/exterior
subsets. Other tests may reuse these same raw factors without restriction. -/
def label_include {n p r b c : ℕ} (owner : Fin p → Fin r) (outside : Fin n → Fin r)
    (h : Function.Injective (Sum.elim owner outside)) :
    (Exterior p b c ⊕ Exterior n b c) ↪ Exterior r b c where
  toFun := Sum.elim (fun (t,i) => (owner t,i)) (fun (t,i) => (outside t,i))
  inj' := by
    intro s t he
    rcases s with ⟨s,i⟩|⟨s,i⟩ <;> rcases t with ⟨t,j⟩|⟨t,j⟩
    · have hi : (Sum.inl s : Fin p ⊕ Fin n) = .inl t := h (congrArg Prod.fst he)
      simp only [Sum.inl.injEq] at hi
      have hj : i=j := congrArg Prod.snd he
      simp [hi,hj]
    · have hi : (Sum.inl s : Fin p ⊕ Fin n) = .inr t := h (congrArg Prod.fst he)
      cases hi
    · have hi : (Sum.inr s : Fin p ⊕ Fin n) = .inl t := h (congrArg Prod.fst he)
      cases hi
    · have hi : (Sum.inr s : Fin p ⊕ Fin n) = .inr t := h (congrArg Prod.fst he)
      simp only [Sum.inr.injEq] at hi
      have hj : i=j := congrArg Prod.snd he
      simp [hi,hj]

#print axioms common_original
end RectangularH3.Packet.Overflow
