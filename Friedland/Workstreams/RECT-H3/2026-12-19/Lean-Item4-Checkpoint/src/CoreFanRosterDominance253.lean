import CoreFanRosterGraph247
import CoreFanVertexReceipt249
import SmallWideCoreActualDominance156

/-! The exact assembled mark chart reaches nonlinear graph dominance,
not just formal tangent rank. This is still conditional only on the
indexed pair certificates and the vertex validity packets. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {n q R : S → ℕ} {p : ℕ}

theorem fan_global_mark_apply253 (D : Blocks149 n q R p) (i : Fin p)
    (v : Col149 n → ℂ) (g : S) (d : Fin (q g)) :
    (markedMatrix156 (flatCore156 (seedCore156 D)) i).mulVec v ⟨g,d⟩ =
      (fanSelected249 (orderedFrame220 D g) i).mulVec (fun j => v ⟨g,j⟩) d := by
  classical
  change (∑ j : Col149 n, D.globalF i j ⟨g,d⟩ * v j) = ∑ j, D.F g i j d * v ⟨g,j⟩
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    simp [Blocks149.globalF,Ne.symm hne]
  · simp

theorem fan_global_mark_inj253 (D : Blocks149 n q R p) (i : Fin p)
    (hI : ∀ g, Function.Injective (fanSelected249 (orderedFrame220 D g) i).mulVec) :
    Function.Injective (markedMatrix156 (flatCore156 (seedCore156 D)) i).mulVec := by
  intro u v he
  have eq (g : S) : (fun j : Fin (n g) => u ⟨g,j⟩) = (fun j : Fin (n g) => v ⟨g,j⟩) := by
    apply hI g
    funext d
    have h := congrFun he ⟨g,d⟩
    rwa [fan_global_mark_apply253,fan_global_mark_apply253] at h
  funext j
  obtain ⟨g,j⟩ := j
  exact congrFun (eq g) j

variable {A C : ℕ} {r : Fin 6} {e : FanVertex230 × FanVertex230}

theorem fan_roster_dominance253
    (he : e ∈ fanEdges230 (fanVertices230 r))
    (cert : ∀ i : Fin fanReceiptKeys232.length, fanRankGate234 (fanReceiptKeys232.get i))
    (valid : ∀ u ∈ fanVertices230 r, ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h)) :
    Contact.Generic (fun w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ =>
      let D := fanRosterGeometry234 he w
      let k := fanHeight230 r+2
      ∃ L : Fin (fanFirst230 r) → Matrix (Col149 (fanWidth234 (A:=A) (C:=C) e))
          (Out149 (fanQuotient234 r e)) ℂ,
        (∀ i : Fin (fanFirst230 r), i.val < k →
          L i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1) ∧
        ∀ (κ : Type) [Fintype κ]
          (E : LinearMap.range (graphProject154 (markedProject156 D L k)) ≃ₗ[ℂ] (κ → ℂ))
          (f : MvPolynomial κ ℂ), f ≠ 0 →
          ∃ z ∈ coreGraphImage156 D L k, eval (E z) f ≠ 0) := by
  apply ((fan_roster_graph247 he cert valid).and (fan_roster_ordered246 he cert valid)).mono
  intro w ⟨⟨hRad,hKer,hSurj,_⟩,hValid,hRank⟩
  let D := fanRosterGeometry234 he w
  apply core_actual_dominance156 D _ hRad hKer hSurj _
  · intro i hi
    apply fan_global_mark_inj253 D i
    intro g
    exact (hValid g).2.2.2 i hi
  · intro g h B hB
    have he := ordered_mem_raw_kernel151 D g h B hB
    have hz := hRank g h (he.trans (Matrix.mulVec_zero _).symm)
    funext l d
    exact congrFun hz (l,d)

#print axioms fan_roster_dominance253
end
end RectangularH3.FortyEight.SmallWide
