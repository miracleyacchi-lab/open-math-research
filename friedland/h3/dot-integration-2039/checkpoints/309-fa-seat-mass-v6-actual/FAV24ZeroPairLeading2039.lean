import FAV24ActualCofactorGridDiag2039

open RectangularH3 Matrix Filter Topology
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [DecidableEq H]

/-- Same-coefficient velocity pairs may appear in the actual cancellation
matrix W. Their actual divided term is identically zero, so no spurious
leading-order inequality is required. Remove these entries ONLY for the
div1/lead limit; the full old W remains in baseline cancellation. -/
theorem packetLeadingZeroPair2039 (G : ℕ) (hG : 0<G)
    (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (group : Fin r → H) (center : H → ℂ)
    (inj : Function.Injective center)
    (α β : Fin r → ℕ) (A B : P → ℕ) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) (W : Matrix Q P ℂ)
    (bd : ∀q,l q≠u q→group (l q)=group (u q)→β (l q)≠β (u q))
    (sameOrder : ∀q p,W q p≠0→l q≠u q→group (l q)=group (u q)→
      (α (l q)=α (u q) ∧ v (l q)=v (u q)) ∨
        A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q)))
    (crossOrder : ∀q p,W q p≠0→group (l q)≠group (u q)→
      A p<B p+G+min (α (l q)) (α (u q))) :
    ∀p,Tendsto (fun t i=>(t^(B p)/t^(A p))*
      (div1 owner next l u (packetSlope2039 G group center β t)
        (packetVel2039 G α v t) y z*W) i p)
      (𝓝[≠] (0:ℂ)) (𝓝 (fun i=>packetLead2039 owner next l u group α β A B v y z W i p)) := by
  classical
  let zeroPair (q:Q) := α (l q)=α (u q) ∧ v (l q)=v (u q)
  let W' : Matrix Q P ℂ := fun q p=>if zeroPair q then 0 else W q p
  have ssame (q : Q) (p : P) (h : W' q p≠0) (hn : l q≠u q)
      (hg : group (l q)=group (u q)) :
      A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q)) := by
    have hz : ¬zeroPair q := fun h'=>h (by simp [W',h'])
    have hw : W q p≠0 := by simpa [W',hz] using h
    exact (sameOrder q p hw hn hg).resolve_left hz
  have scross (q : Q) (p : P) (h : W' q p≠0)
      (hg : group (l q)≠group (u q)) :
      A p<B p+G+min (α (l q)) (α (u q)) := by
    have hz : ¬zeroPair q := fun h'=>h (by simp [W',h'])
    exact crossOrder q p (by simpa [W',hz] using h) hg
  have act (t : ℂ) :
      div1 owner next l u (packetSlope2039 G group center β t)
        (packetVel2039 G α v t) y z*W' =
      div1 owner next l u (packetSlope2039 G group center β t)
        (packetVel2039 G α v t) y z*W := by
    ext i p
    rcases i with ⟨i,j,k⟩
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h:zeroPair q
    · have ha : α (l q)=α (u q) := h.1
      have hv : v (l q) i=v (u q) i := congrFun h.2 i
      simp [W',h,div1,packetVel2039,ha,hv]
    · simp [W',h]
  have lead : packetLead2039 owner next l u group α β A B v y z W' =
      packetLead2039 owner next l u group α β A B v y z W := by
    ext i p
    rcases i with ⟨i,j,k⟩
    unfold packetLead2039
    apply Finset.sum_congr rfl
    intro q _
    by_cases h:zeroPair q
    · have ha : α (l q)=α (u q) := h.1
      have hv : v (l q) i=v (u q) i := congrFun h.2 i
      simp [W',h,packetLeadRow2039,normDiff,ha,hv]
    · simp [W',h]
  intro p
  have h := packetLeadingDiag2039 G hG owner next l u group center inj α β A B v y z W'
    bd ssame scross p
  simpa only [act,lead] using h

variable [Fintype P]

/-- True original cyclic limit with arbitrary polynomial cancellation
columns B,W, allowing zero-velocity retained special pairs. This is
the same original divided-column theorem, not an alternate rank model. -/
theorem grid_of_actual_zeroPair_kernel2039
    (owner : Fin r → Fin a) (next : Fin a → Fin a) (noFix : ∀i,next i≠i)
    (l u : Q → Fin r) (same : ∀q,owner (l q)=owner (u q))
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ)
    (Bcoeff : Matrix (ArmIndex a b c r) P ℂ) (W : Matrix Q P ℂ)
    (G : ℕ) (hG : 0<G) (group : Fin r→H) (center : H→ℂ)
    (inj : Function.Injective center) (α β : Fin r→ℕ) (A B : P→ℕ)
    (v : Fin r→Fin a→ℂ)
    (bd : ∀q,l q≠u q→group (l q)=group (u q)→β (l q)≠β (u q))
    (cancel : baseTangentFA2039 owner next (packetSlope2039 G group center β 0)
      (packetVel2039 G α v 0) Y Z * Bcoeff+div0 owner next l u Y Z*W=0)
    (sameOrder : ∀q p,W q p≠0→l q≠u q→group (l q)=group (u q)→
      (α (l q)=α (u q) ∧ v (l q)=v (u q)) ∨
        A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q)))
    (crossOrder : ∀q p,W q p≠0→group (l q)≠group (u q)→
      A p<B p+G+min (α (l q)) (α (u q)))
    (fill : Function.Surjective (((baseTangentFA2039 owner next
        (packetSlope2039 G group center β 0) (packetVel2039 G α v 0) Y Z).fromCols
        (div0 owner next l u Y Z)).fromCols
        (packetLead2039 owner next l u group α β A B v Y Z W)).mulVec) :
    GridSpan a b c r := by
  classical
  have sepQ : ∀q,∀ᶠ t in 𝓝[≠] (0:ℂ),l q≠u q→
      packetSlope2039 G group center β t (l q)≠packetSlope2039 G group center β t (u q) := by
    intro q
    by_cases h:l q=u q
    · exact Eventually.of_forall (fun _ h' =>False.elim (h' h))
    · exact (packetSlopePair2039 G hG group center inj β l u bd q h).mono (fun _ ht _=>ht)
  exact grid_of_cyclicLimit2039 owner next noFix l u same
    (packetSlope2039 G group center β) (Filter.eventually_all.mpr sepQ) (packetVel2039 G α v)
    Y Z Bcoeff W cancel (fun t p=>t^(B p)/t^(A p))
    (packetLead2039 owner next l u group α β A B v Y Z W)
    (packetLeadingZeroPair2039 G hG owner next l u group center inj α β A B v Y Z W
      bd sameOrder crossOrder) fill

#print axioms packetLeadingZeroPair2039
#print axioms grid_of_actual_zeroPair_kernel2039
end
end RectangularH3.FA2039S
