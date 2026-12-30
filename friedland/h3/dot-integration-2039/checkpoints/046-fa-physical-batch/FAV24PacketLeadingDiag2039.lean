import FAV24ActualCofactorGrid2039

open RectangularH3 Matrix Filter Topology
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [DecidableEq H]

/-- The coincident-label D0 column is genuinely used in cancellation,
but its div1 term is definitionally zero. Therefore no irrelevant
exponent order is required for evaluation-label diagonals. -/
theorem packetLeadingDiag2039 (G : ℕ) (hG : 0<G)
    (owner : Fin r→Fin a) (next : Fin a→Fin a)
    (l u : Q→Fin r) (group : Fin r→H) (center : H→ℂ)
    (inj : Function.Injective center)
    (α β : Fin r→ℕ) (A B : P→ℕ) (v : Fin r→Fin a→ℂ)
    (y : Fin r→Fin b→ℂ) (z : Fin r→Fin c→ℂ) (W : Matrix Q P ℂ)
    (bd : ∀q,l q≠u q→group (l q)=group (u q)→β (l q)≠β (u q))
    (sameOrder : ∀q p,W q p≠0→l q≠u q→group (l q)=group (u q)→
      A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q)))
    (crossOrder : ∀q p,W q p≠0→group (l q)≠group (u q)→
      A p<B p+G+min (α (l q)) (α (u q))) :
    ∀p,Tendsto (fun t i=>(t^(B p)/t^(A p))*
      (div1 owner next l u (packetSlope2039 G group center β t)
        (packetVel2039 G α v t) y z*W) i p)
      (𝓝[≠] (0:ℂ)) (𝓝 (fun i=>packetLead2039 owner next l u group α β A B v y z W i p)) := by
  classical
  let W' : Matrix Q P ℂ := fun q p=>if l q=u q then 0 else W q p
  have ssame (q : Q) (p : P) (h : W' q p≠0) (hg : group (l q)=group (u q)) :
      A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q)) := by
    have hn : l q≠u q := fun h'=>h (by simp [W',h'])
    exact sameOrder q p (by simpa [W',hn] using h) hn hg
  have scross (q : Q) (p : P) (h : W' q p≠0) (hg : group (l q)≠group (u q)) :
      A p<B p+G+min (α (l q)) (α (u q)) := by
    have hn : l q≠u q := fun h'=>h (by simp [W',h'])
    exact crossOrder q p (by simpa [W',hn] using h) hg
  have act (t : ℂ) :
      div1 owner next l u (packetSlope2039 G group center β t)
        (packetVel2039 G α v t) y z*W' =
      div1 owner next l u (packetSlope2039 G group center β t)
        (packetVel2039 G α v t) y z*W := by
    ext i p
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l q=u q <;> simp [W',div1,h]
  have lead : packetLead2039 owner next l u group α β A B v y z W' =
      packetLead2039 owner next l u group α β A B v y z W := by
    ext i p
    unfold packetLead2039
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l q=u q <;> simp [W',packetLeadRow2039,h]
  intro p
  have h := packetLeading2039 G hG owner next l u group center inj α β A B v y z W'
    bd ssame scross p
  simpa only [act,lead] using h

#print axioms packetLeadingDiag2039
end
end RectangularH3.FA2039S
