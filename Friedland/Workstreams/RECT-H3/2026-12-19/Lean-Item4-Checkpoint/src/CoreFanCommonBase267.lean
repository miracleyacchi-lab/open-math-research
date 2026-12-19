import CoreFanRosterDominance253
import CoreFanRosterPrefix257
import CoreFanRosterWitness237

/-! The seed for nonlinear base dominance is chosen simultaneously
with first-h spanning. No generic opens are intersected on different
raw mark lists. Exact index counts are preserved for the reserve lift. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section

structure FanCommonBase267 (r : Fin 6) (B E : ℕ) where
  e : FanVertex230 × FanVertex230
  he : e ∈ fanEdges230 (fanVertices230 r)
  A : ℕ
  C : ℕ
  wide : Col149 (fanWidth234 (A:=A) (C:=C) e) ≃ Fin B
  quotient : Out149 (fanQuotient234 (A:=A) (C:=C) r e) ≃ Fin E
  marks : Label149 (fanCount234 (A:=A) (C:=C) r e) ≃ Fin (fanFirst230 r*B-E)
  w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ
  headSpan : Function.Surjective
    (fanGlobalPrefix255 (fanRosterGeometry234 (A:=A) (C:=C) he w) (fanHead257 r)).mulVec
  L : Fin (fanFirst230 r) → Matrix (Col149 (fanWidth234 (A:=A) (C:=C) e))
    (Out149 (fanQuotient234 (A:=A) (C:=C) r e)) ℂ
  leftInv : ∀ i : Fin (fanFirst230 r), i.val < fanHeight230 r+2 →
    L i * markedMatrix156 (flatCore156 (seedCore156 (fanRosterGeometry234 (A:=A) (C:=C) he w))) i =
      (1 : Matrix (Col149 (fanWidth234 (A:=A) (C:=C) e)) (Col149 (fanWidth234 (A:=A) (C:=C) e)) ℂ)
  dense : ∀ (Y : Type) [Fintype Y]
    (J : LinearMap.range (graphProject154
        (markedProject156 (fanRosterGeometry234 (A:=A) (C:=C) he w) L (fanHeight230 r+2))) ≃ₗ[ℂ] (Y → ℂ))
    (P : MvPolynomial Y ℂ), P ≠ 0 →
      ∃ z ∈ coreGraphImage156 (fanRosterGeometry234 (A:=A) (C:=C) he w) L (fanHeight230 r+2), eval (J z) P ≠ 0

theorem fan_common_base267 (r : Fin 6) (B d E : ℕ)
    (heq : E=(fanHeight230 r-1)*B+d) (hi : d≤B) (lo : r.val=5 → B≤4*d)
    (cert : ∀ i : Fin fanReceiptKeys232.length, fanRankGate234 (fanReceiptKeys232.get i))
    (valid : ∀ u ∈ fanVertices230 r, ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h))
    (seed : ∀ u ∈ fanVertices230 r, ∀ hu : fanDim230 r u ≤ fanFirst230 r*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 r*u.1-fanDim230 r u)
          (fanFirst230 r) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 r)).mulVec)) :
    Nonempty (FanCommonBase267 r B E) := by
  let e := fanBracket231 r B d
  have he : e ∈ fanEdges230 (fanVertices230 r) := (fan_bracket231 r B d hi lo).1
  obtain ⟨A,C,_,_,hw,hQ,hm,_⟩ := fan_multiplicities231 r B d E heq hi lo
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨w,hSpan,L,hLeft,hDense⟩ := ((fan_roster_prefix257 (A:=A) (C:=C) he seed).and
    (fan_roster_dominance253 (A:=A) (C:=C) he cert valid)).nonempty
  refine ⟨⟨e,he,A,C,Fintype.equivFinOfCardEq ?_,Fintype.equivFinOfCardEq ?_,
    Fintype.equivFinOfCardEq ?_,w,hSpan,L,hLeft,hDense⟩⟩
  · exact (fan_size_sum237 e Prod.fst).trans hw
  · exact (fan_size_sum237 e (fanDim230 r)).trans hQ
  · exact (fan_size_sum237 e (fun u => fanFirst230 r*u.1-fanDim230 r u)).trans hm

#print axioms fan_common_base267
end
end RectangularH3.FortyEight.SmallWide
