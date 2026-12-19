import CoreFanDispatch231
import CoreFanReceiptKeys232
import CoreFanCommonLiteral221
import CoreFanOrderedMarkOpen227

/-! Catalog-size dispatch into the literal simultaneous rank theorem.
The family of proof obligations is exactly the receipt-indexed rank
gates, plus the original product and selected-row validity gates. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

def fanCanonicalPivot234 (p n H : ℕ) (hH : H ≤ p*n) :
    (Fin p × Fin n) ≃ Fin (p*n-H) ⊕ Fin H :=
  (finProdFinEquiv.trans (finCongr (Nat.sub_add_cancel hH).symm)).trans finSumFinEquiv.symm

def fanDiagGate234 (p k n H : ℕ) : Prop :=
  ∀ hH : H ≤ p*n,
    Contact.Generic (fun z : CoreMarkIndex226 (p*n-H) p n → ℂ =>
      Function.Injective (coreOrderedMatrix151 (k := k)
        (coreEvalX227 z) (coreEvalY227 z) (coreMarkF227 (fanCanonicalPivot234 p n H hH) z)
        (fun l i d => ∑ j, coreEvalY227 z l j *
          coreMarkF227 (fanCanonicalPivot234 p n H hH) z i j d)).mulVec)

def fanCrossGate234 (p k n H m G : ℕ) : Prop :=
  ∀ hG : G ≤ p*m,
    Contact.Generic (fun z : CoreMarkIndex226 (p*n-H) p n ⊕
        CoreMarkIndex226 (p*m-G) p m → ℂ =>
      Function.Injective (coreOrderedMatrix151 (k := k)
        (coreEvalX227 (z ∘ Sum.inl)) (coreEvalY227 (z ∘ Sum.inl))
        (coreMarkF227 (fanCanonicalPivot234 p m G hG) (z ∘ Sum.inr)) 0).mulVec)

def fanRankGate234 (c : FanKey230) : Prop :=
  if c.self then fanDiagGate234 c.p c.k c.n c.H else
    fanCrossGate234 c.p c.k c.n c.H c.m c.G

def fanValid234 (p k n H : ℕ) (hH : H ≤ p*n)
    (z : CoreMarkIndex226 (p*n-H) p n → ℂ) : Prop :=
  let M := coreMarkRows226.map (eval z)
  let F := (coreMarkFrame226 (fanCanonicalPivot234 p n H hH)).map (eval z)
  Function.Surjective M.mulVec ∧ Function.Injective F.mulVec ∧
    F.mulVecLin.range = M.mulVecLin.ker ∧
    ∀ i : Fin p, i.val < k → Function.Injective
      (Matrix.of (fun (d : Fin H) (j : Fin n) => F (i,j) d)).mulVec

variable {A C : ℕ} {r : Fin 6} {e : FanVertex230 × FanVertex230}

abbrev fanWidth234 (e : FanVertex230 × FanVertex230) (g : FanGroup231 A C) :=
  (fanGroupVertex231 e g).1
abbrev fanQuotient234 (r : Fin 6) (e : FanVertex230 × FanVertex230) (g : FanGroup231 A C) :=
  fanDim230 r (fanGroupVertex231 e g)
abbrev fanCount234 (r : Fin 6) (e : FanVertex230 × FanVertex230) (g : FanGroup231 A C) :=
  fanFirst230 r * fanWidth234 e g - fanQuotient234 r e g
abbrev fanRaw234 (r : Fin 6) (e : FanVertex230 × FanVertex230) (g : FanGroup231 A C) :=
  CoreMarkIndex226 (fanCount234 r e g) (fanFirst230 r) (fanWidth234 e g)

theorem fan_group_vertex_mem234 (he : e ∈ fanEdges230 (fanVertices230 r)) (g : FanGroup231 A C) :
    fanGroupVertex231 e g ∈ fanVertices230 r := by
  obtain ⟨hu,hv⟩ := fan_edge_vertices230 he
  cases g
  · exact hu
  · exact hv

def fanRosterGeometry234
    (he : e ∈ fanEdges230 (fanVertices230 r))
    (w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ) :
    Blocks149 (G := FanGroup231 A C) (fanWidth234 e) (fanQuotient234 r e) (fanCount234 r e) (fanFirst230 r) :=
  coreOccurrence221 (fun _ => coreEvalX227) (fun _ => coreEvalY227)
    (fun g => coreMarkF227 (fanCanonicalPivot234 _ _ _
      (fan_cert_vertex_data230 _ _ (fan_group_vertex_mem234 he g)).2)) w

theorem fan_roster_glue234
    (he : e ∈ fanEdges230 (fanVertices230 r))
    (cert : ∀ i : Fin fanReceiptKeys232.length,
      fanRankGate234 (fanReceiptKeys232.get i))
    (valid : ∀ u ∈ fanVertices230 r, ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h)) :
    Contact.Generic (fun w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ =>
      (∀ g : FanGroup231 A C,
        fanValid234 (fanFirst230 r) (fanHeight230 r+2) (fanWidth234 e g) (fanQuotient234 r e g)
          (fan_cert_vertex_data230 _ _ (fan_group_vertex_mem234 he g)).2 (fun i => w ⟨g,i⟩)) ∧
      ∀ β, LiteralCotangent149 (fanRosterGeometry234 he w) (fanHeight230 r+2) β → β=0) := by
  unfold fanRosterGeometry234
  apply core_common_literal221
  · intro g
    exact valid _ (fan_group_vertex_mem234 he g) _
  · intro g
    have hg := fan_group_vertex_mem234 he g
    have hr := fan_receipt_gate232 fanRankGate234 cert _ (fan_vertex_keys230 hg true)
    exact (show fanDiagGate234 (fanFirst230 r) (fanHeight230 r+2) _ _ from hr) _
  · intro g h hne
    have hh := fan_pair_key231 he g h
    rw [decide_eq_false_iff_not.mpr hne] at hh
    have hr := fan_receipt_gate232 fanRankGate234 cert _ hh
    exact (show fanCrossGate234 (fanFirst230 r) (fanHeight230 r+2) _ _ _ _ from hr) _

#print axioms fan_roster_glue234
end
end RectangularH3.FortyEight.SmallWide
