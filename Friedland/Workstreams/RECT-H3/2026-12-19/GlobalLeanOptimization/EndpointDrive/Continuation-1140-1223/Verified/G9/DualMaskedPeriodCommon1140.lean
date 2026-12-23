import DualMaskedPeriodLift1140

namespace RectangularH3.MaskedPeriod1140
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

def dualLabels {T : Type*} [DecidableEq T] {r : Nat} (lab : Fin r → T) (t : T) : Finset (Fin r) :=
  Finset.univ.filter (fun p=>lab p=t)

def dualEmbed {T : Type*} {c : Nat} {d : T→Nat} (e : (Σ t,Fin (d t)) ≃ Fin c) (t : T) :
    Fin (d t) ↪ Fin c :=
  ⟨fun k=>e ⟨t,k⟩,fun i j h=>by cases e.injective h; rfl⟩



/-- Two independently partitioned factor axes. All local tests use the
same original mark list and polynomial parameter space. The first arm
uses the unique block containing the mark; the second and third arms
use the other mark axis and the target coordinate axis. -/
theorem grid_of_dual_masked_period1140 {a b c r : Nat} {B C : Type*}
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (w : B→Nat) (d : C→Nat) (eb : (Σ s,Fin (w s)) ≃ Fin b) (ec : (Σ t,Fin (d t)) ≃ Fin c)
    (lb : Fin r→B) (lc : Fin r→C)
    (hw : ∀ (s : B) (t : C), ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin (w s)→ℂ,
      ∃ z : Fin r→Fin (d t)→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (dualLabels lb s) y) (liftMask (dualLabels lc t) z)).mulVec) :
    GridSpan a b c r := by
  classical
  obtain ⟨u,hu⟩ := (Contact.generic_forall (fun s=>Contact.generic_forall (fun t=>
    generic_dual_masked1140 (dualLabels lc t) (dualLabels lb s) (dualEmbed ec t) (dualEmbed eb s) (hw s t)))).nonempty
  let x := rawX u
  let y : Fin r→Fin b→ℂ := fun p j=>if lb p=(eb.symm j).1 then rawY u p j else 0
  let z : Fin r→Fin c→ℂ := fun p k=>if lc p=(ec.symm k).1 then rawZ u p k else 0
  apply grid_of_complex
  refine ⟨x,y,z,?_⟩
  intro M
  have hq (s : B) (t : C) : ∃ q : ArmIndex a (w s) (d t) r→ℂ,
    (tangentMatrix x (liftMask (dualLabels lb s) (fun p j=>rawY u p (dualEmbed eb s j)))
      (liftMask (dualLabels lc t) (fun p k=>rawZ u p (dualEmbed ec t k)))).mulVec q =
        fun (i,j,k)=>M i (eb ⟨s,j⟩) (ec ⟨t,k⟩) := hu s t _
  choose q hq using hq
  refine ⟨fun p i=>q (lb p) (lc p) (p,.inl i),
    fun p j=>q (eb.symm j).1 (lc p) (p,.inr (.inl (eb.symm j).2)),
    fun p k=>q (lb p) (ec.symm k).1 (p,.inr (.inr (ec.symm k).2)),?_⟩
  intro i j k
  obtain ⟨⟨s,j₀⟩,rfl⟩ := eb.surjective j
  obtain ⟨⟨t,k₀⟩,rfl⟩ := ec.surjective k
  have hk:=congrFun (hq s t) (i,j₀,k₀)
  rw [tangentMatrix_action] at hk
  change _ = M i (eb ⟨s,j₀⟩) (ec ⟨t,k₀⟩) at hk
  rw [←hk]
  apply Finset.sum_congr rfl
  intro p _
  have hV := congrArg (fun v : Σ s,Fin (w s) => q v.1 (lc p) (p,.inr (.inl v.2)))
    (eb.symm_apply_apply ⟨s,j₀⟩)
  have hW := congrArg (fun v : Σ t,Fin (d t) => q (lb p) v.1 (p,.inr (.inr v.2)))
    (ec.symm_apply_apply ⟨t,k₀⟩)
  dsimp only
  rw [hV,hW]
  by_cases hb : lb p=s
  · by_cases hc : lc p=t
    · have hA := congrArg (fun v=>q v (lc p) (p,.inl i)) hb
      have hA' := congrArg (fun v=>q s v (p,.inl i)) hc
      have hB := congrArg (fun v=>q s v (p,.inr (.inl j₀))) hc
      have hC := congrArg (fun v=>q v t (p,.inr (.inr k₀))) hb
      rw [hA,hA',hB,hC]
      simp [liftMask,dualLabels,y,z,hb,hc,dualEmbed] <;> first | rfl | exact Or.inl (Or.inl rfl)
    · have hC := congrArg (fun v=>q v t (p,.inr (.inr k₀))) hb
      rw [hC]
      simp [liftMask,dualLabels,y,z,hb,hc,dualEmbed] <;> first | rfl | exact Or.inl (Or.inl rfl)
  · by_cases hc : lc p=t
    · have hB := congrArg (fun v=>q s v (p,.inr (.inl j₀))) hc
      rw [hB]
      simp [liftMask,dualLabels,y,z,hb,hc,dualEmbed] <;> first | rfl | exact Or.inl (Or.inl rfl)
    · simp [liftMask,dualLabels,y,z,hb,hc]

#print axioms grid_of_dual_masked_period1140
end RectangularH3.MaskedPeriod1140
