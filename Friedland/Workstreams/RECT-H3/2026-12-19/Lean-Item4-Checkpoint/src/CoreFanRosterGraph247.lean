import CoreFanRosterOrdered246
import CoreFanLocalGeometry245

/-! Use the same simultaneous mark witness for the local validity,
global exact quotient, ordered rank, and graph-differential conclusions. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
variable {A C : ℕ} {r : Fin 6} {e : FanVertex230 × FanVertex230}

theorem fan_roster_graph247
    (he : e ∈ fanEdges230 (fanVertices230 r))
    (cert : ∀ i : Fin fanReceiptKeys232.length,
      fanRankGate234 (fanReceiptKeys232.get i))
    (valid : ∀ u ∈ fanVertices230 r, ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h)) :
    Contact.Generic (fun w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ =>
      let D := fanRosterGeometry234 he w
      LinearIndependent ℂ (literalRadial149 D) ∧
      LinearMap.ker (coreQuotient152 D) = Submodule.span ℂ (Set.range (literalRadial149 D)) ∧
      Function.Surjective (coreQuotient152 D) ∧
      ∀ (P : Fin (fanFirst230 r) → (Out149 (fanQuotient234 (A:=A) (C:=C) r e) → ℂ) →ₗ[ℂ]
                  (Out149 (fanQuotient234 (A:=A) (C:=C) r e) → ℂ))
        (_ : ∀ i : Fin (fanFirst230 r), fanHeight230 r+2 ≤ i.val → P i = 0)
        (_ : ∀ i : Fin (fanFirst230 r), i.val < fanHeight230 r+2 →
          ∀ j, P i (D.globalF i j) = 0),
        Function.Surjective (graphDifferential154 D P)) := by
  apply (fan_roster_ordered246 he cert valid).mono
  intro w hw
  let D := fanRosterGeometry234 he w
  have hM (g : FanGroup231 A C) :
      coreLocalMarks245 D g = coreMarkRows226.map (eval (fun i => w ⟨g,i⟩)) := by
    let z : fanRaw234 r e g → ℂ := fun i => w ⟨g,i⟩
    have hz : coreMarks226 (coreEvalX227 z) (coreEvalY227 z) = z := by
      funext i
      cases i <;> rfl
    have hz' := core_mark_rows_eval226 (coreEvalX227 z) (coreEvalY227 z)
    rw [hz] at hz'
    exact hz'.symm
  have hF (g : FanGroup231 A C) :
      orderedFrame220 D g = (coreMarkFrame226 (fanCanonicalPivot234 _ _ _
        (fan_cert_vertex_data230 _ _ (fan_group_vertex_mem234 he g)).2)).map
          (eval (fun i => w ⟨g,i⟩)) := rfl
  have hLocal (g : FanGroup231 A C) :=
    core_local_exact245 D g
      (Nat.sub_add_cancel (fan_cert_vertex_data230 _ _ (fan_group_vertex_mem234 he g)).2)
      (by rw [hM]; exact (hw.1 g).1)
      (by rw [hF]; exact (hw.1 g).2.1)
      (by rw [hF,hM]; exact (hw.1 g).2.2.1)
  obtain ⟨hI,hK,hS⟩ := core_global_exact244 D (fun g => (hLocal g).1)
    (fun g => (hLocal g).2.1) (fun g => (hLocal g).2.2)
  exact ⟨hI,hK,hS,fun P hOff hKill =>
    core_global_graph244 D (fun g => (hLocal g).1) (fun g => (hLocal g).2.1)
      (fun g => (hLocal g).2.2) hw.2 P hOff hKill⟩

#print axioms fan_roster_graph247
end RectangularH3.FortyEight.SmallWide
