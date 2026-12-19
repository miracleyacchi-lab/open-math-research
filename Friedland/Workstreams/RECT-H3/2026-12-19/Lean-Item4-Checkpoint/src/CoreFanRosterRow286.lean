import CoreFanRosterGraph247
import CoreFanRosterPrefix257
import CoreFanReceiptPilot242
import CoreFanCert02W200Join251
import CoreFanCert03W200Join251
import CoreFanCert04W200Join251
import CoreFanCert05W200Join251
import CoreFanCert06W200Join251
import CoreFanCert07W200Join251
import CoreFanCert08W200Join251
import CoreFanCert09W200Join251
import CoreFanCert01W200Vertex250
import CoreFanCert05W200Vertex250
import CoreFanCert09W200Vertex250
import CoreFanCert01W200Prefix257
import CoreFanCert05W200Prefix257
import CoreFanCert09W200Prefix257

/-! Restrict the common geometry proof to the certificates for its own
row. The first row is supplied entirely by exact, kernel-replayable leaves. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
variable {A C : ℕ} {r : Fin 6} {e : FanVertex230 × FanVertex230}

theorem fan_vertex_row_keys286 {u : FanVertex230}
    (hu : u ∈ fanVertices230 r) (self : Bool) :
    fanKey230 r u u self ∈ fanRowKeys230 r := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨u,hu,?_⟩
  cases self <;> simp

theorem fan_pair_row_key286 (he : e ∈ fanEdges230 (fanVertices230 r))
    (g h : FanGroup231 A C) :
    fanKey230 r (fanGroupVertex231 e g) (fanGroupVertex231 e h) (decide (g=h)) ∈
      fanRowKeys230 r := by
  have hv := fan_edge_vertices230 he
  cases g <;> cases h
  · exact fan_vertex_row_keys286 hv.1 _
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,by simp [fanGroupVertex231]⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,by simp [fanGroupVertex231]⟩)
  · exact fan_vertex_row_keys286 hv.2 _

theorem fan_roster_ordered_row286
    (he : e ∈ fanEdges230 (fanVertices230 r))
    (cert : ∀ k ∈ fanRowKeys230 r, fanRankGate234 k)
    (valid : ∀ u ∈ fanVertices230 r, ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h)) :
    Contact.Generic (fun w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ =>
      (∀ g : FanGroup231 A C,
        fanValid234 (fanFirst230 r) (fanHeight230 r+2) (fanWidth234 e g) (fanQuotient234 r e g)
          (fan_cert_vertex_data230 _ _ (fan_group_vertex_mem234 he g)).2 (fun i => w ⟨g,i⟩)) ∧
      ∀ g h, Function.Injective (actualCoreOrderedMatrix151 (k := fanHeight230 r+2)
        (fanRosterGeometry234 he w) g h).mulVec) := by
  unfold fanRosterGeometry234
  apply core_common_ordered243
  · intro g
    exact valid _ (fan_group_vertex_mem234 he g) _
  · intro g
    have hg := fan_group_vertex_mem234 he g
    have hr := cert _ (fan_vertex_row_keys286 hg true)
    exact (show fanDiagGate234 (fanFirst230 r) (fanHeight230 r+2) _ _ from hr) _
  · intro g h hne
    have hh := fan_pair_row_key286 he g h
    rw [decide_eq_false_iff_not.mpr hne] at hh
    have hr := cert _ hh
    exact (show fanCrossGate234 (fanFirst230 r) (fanHeight230 r+2) _ _ _ _ from hr) _

theorem fan_roster_graph_row286
    (he : e ∈ fanEdges230 (fanVertices230 r))
    (cert : ∀ k ∈ fanRowKeys230 r, fanRankGate234 k)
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
  apply (fan_roster_ordered_row286 he cert valid).mono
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

private def certifiedRowZeroKeys286 : List FanKey230 :=
  [fanReceiptKeys232.get ⟨0,by decide⟩,
   fanReceiptKeys232.get ⟨1,by decide⟩,
   fanReceiptKeys232.get ⟨2,by decide⟩,
   fanReceiptKeys232.get ⟨3,by decide⟩,
   fanReceiptKeys232.get ⟨4,by decide⟩,
   fanReceiptKeys232.get ⟨5,by decide⟩,
   fanReceiptKeys232.get ⟨6,by decide⟩,
   fanReceiptKeys232.get ⟨7,by decide⟩,
   fanReceiptKeys232.get ⟨8,by decide⟩,
   fanReceiptKeys232.get ⟨9,by decide⟩]

theorem fan_row_zero_cert286 (k : FanKey230) (h : k ∈ fanRowKeys230 0) :
    fanRankGate234 k := by
  have hv : (fanRowKeys230 0).all (fun u => decide (u ∈ certifiedRowZeroKeys286)) = true :=
    by decide +kernel
  have hk := of_decide_eq_true (List.all_eq_true.mp hv k h)
  simp only [certifiedRowZeroKeys286, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fan_first_receipts242.1
  · exact fan_first_receipts242.2
  · exact Certificate02W200.receipt251
  · exact Certificate03W200.receipt251
  · exact Certificate04W200.receipt251
  · exact Certificate05W200.receipt251
  · exact Certificate06W200.receipt251
  · exact Certificate07W200.receipt251
  · exact Certificate08W200.receipt251
  · exact Certificate09W200.receipt251

theorem fan_row_zero_valid286 :
    ∀ u ∈ fanVertices230 0, ∀ h : fanDim230 0 u ≤ fanFirst230 0*u.1,
       Contact.Generic (fanValid234 (fanFirst230 0) (fanHeight230 0+2) u.1 (fanDim230 0 u) h) := by
  intro u hu h
  simp [fanVertices230] at hu
  rcases hu with rfl|rfl|rfl
  · exact Certificate01W200.vertex250
  · exact Certificate05W200.vertex250
  · exact Certificate09W200.vertex250

end RectangularH3.FortyEight.SmallWide
