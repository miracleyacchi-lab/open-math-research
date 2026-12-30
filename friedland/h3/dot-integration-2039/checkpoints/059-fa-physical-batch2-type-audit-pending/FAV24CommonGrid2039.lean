import FAV24PhysicalPolynomial2039
import FAV24ActualCofactorGridDiag2039

open RectangularH3 Matrix MvPolynomial
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H]

/-- Support over actual selected and complementary owner coordinates.
The combinatorial exponent checks are uniform on precisely these possible
nonzero cofactor entries, not assumptions about some convenient Y. -/
def cofactorIndexSupport2039 (src : P→Fin b→Bool) (q0 : P→Q) (qs : P→Fin b→Q)
    (q : Q) (p : P) : Prop := q=q0 p ∨ ∃i,src p i=true ∧ q=qs p i

omit [Fintype Q] [Fintype P] [DecidableEq H] in
theorem cofactor_actual_support2039 (Y : Fin r→Fin b→ℂ)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q) (q : Q) (p : P)
    (h : cofactorW2039 Y s m src q0 qs q p≠0) :
    cofactorIndexSupport2039 src q0 qs q p := by
  classical
  by_contra hn
  apply h
  exact cofactorW2039_zero Y s m src q0 qs q p
    (fun h'=>hn (.inl h'))
    (fun i ht h'=>hn (.inr ⟨i,ht,h'⟩))

/-- Actual V24 7.35 common-open conclusion for the new cofactor packet
system: all receiver witnesses can be separate specializations, but they
must each have the literal rows and the same fixed combinatorial plan.
No independent abstract W or projected matrix remains in the conclusion. -/
theorem grid_of_actual_receiver_witnesses2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (noFix : ∀i,next i≠i)
    (l u : Q→Fin r) (same : ∀q,owner (l q)=owner (u q))
    (s e : P→Fin r) (m : P→Fin b→Fin r)
    (src : P→Fin b→Bool) (q0 : P→Q) (qs : P→Fin b→Q) (dest : P→Fin a)
    (hl0 : ∀p,l (q0 p)=s p)
    (hls : ∀p i,src p i=true→l (qs p i)=m p i)
    (hu0 : ∀p,u (q0 p)=e p)
    (hus : ∀p i,src p i=true→u (qs p i)=e p)
    (nextOwner : ∀p i,src p i=false→ owner (m p i)=next (owner (e p)))
    (G : ℕ) (hG : 0<G) (group : Fin r→H) (center : H→ℂ)
    (inj : Function.Injective center)
    (α β : Fin r→ℕ) (A B : P→ℕ) (v : Fin r→Fin a→ℂ)
    (bd : ∀q,l q≠u q→group (l q)=group (u q)→β (l q)≠β (u q))
    (sameOrder : ∀q p,cofactorIndexSupport2039 src q0 qs q p→l q≠u q→
      group (l q)=group (u q)→ A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q)))
    (crossOrder : ∀q p,cofactorIndexSupport2039 src q0 qs q p→
      group (l q)≠group (u q)→A p<B p+G+min (α (l q)) (α (u q))) :
    let L := packetLeadRow2039 owner next l u group α β A B v
    let tag := physicalColumnOwner2039 (b:=b) (c:=c) owner next l dest
    (∀i q p,i≠dest p→cofactorIndexSupport2039 src q0 qs q p→L i q p=0) →
    (∀g,∃Y : Fin r→Fin b→ℂ,∃Z : Fin r→Fin c→ℂ,
      Function.Surjective (receiverBlock2039
        (physicalMatrix2039 owner next l u Y Z L s m src q0 qs) tag g).mulVec) →
    GridSpan a b c r := by
  classical
  dsimp only
  intro hs witnesses
  let L := packetLeadRow2039 owner next l u group α β A B v
  let tag := physicalColumnOwner2039 (b:=b) (c:=c) owner next l dest
  let WVar := (Fin r×Fin b)⊕(Fin r×Fin c)
  let Yp : Fin r→Fin b→MvPolynomial WVar ℂ := fun i j=>X (.inl (i,j))
  let Zp : Fin r→Fin c→MvPolynomial WVar ℂ := fun i j=>X (.inr (i,j))
  let T := physicalMatrix2039 owner next l u Yp Zp (fun i q p=>C (L i q p)) s m src q0 qs
  have support : ∀i j col,tag col≠i→T (i,j) col=0 := by
    apply physicalMatrix_support2039
    intro i q p hn h
    change C (L i q p)=0
    rw [show L i q p=0 from hs i q p hn h,map_zero]
  have read (w : WVar→ℂ) : T.map (eval w)=
      physicalMatrix2039 owner next l u (fun i j=>w (.inl (i,j))) (fun i j=>w (.inr (i,j)))
        L s m src q0 qs := by
    unfold T
    rw [physicalMatrix_map2039]
    simp [Yp,Zp]
  have localFill (g : Fin a) : ∃w:WVar→ℂ,
      Function.Surjective (receiverBlock2039 (T.map (eval w)) tag g).mulVec := by
    obtain ⟨Y,Z,h⟩ := witnesses g
    refine ⟨Sum.elim (fun z=>Y z.1 z.2) (fun z=>Z z.1 z.2),?_⟩
    rw [read]
    exact h
  obtain ⟨w,fill⟩ := receiver_common_open2039 T tag support localFill
  rw [read] at fill
  let Y := fun i j=>w (.inl (i,j))
  let Z := fun i j=>w (.inr (i,j))
  apply grid_of_actual_cofactor_packet_diag2039 owner next noFix l u same Y Z
    s e m src q0 qs hl0 hls hu0 hus nextOwner G hG group center inj α β A B v bd
  · intro q p h hn h'
    exact sameOrder q p (cofactor_actual_support2039 Y s m src q0 qs q p h) hn h'
  · intro q p h h'
    exact crossOrder q p (cofactor_actual_support2039 Y s m src q0 qs q p h) h'
  · have hx : chartX owner next (packetSlope2039 G group center β 0)
        (packetVel2039 G α v 0) 0 0 = physicalBaseX2039 owner := by
      funext i j
      by_cases h : j=owner i
      · simp [chartX,physicalBaseX2039,h]
      · simp [chartX,physicalBaseX2039,h]
    unfold baseTangentFA2039
    rw [hx]
    exact fill

#print axioms cofactor_actual_support2039
#print axioms grid_of_actual_receiver_witnesses2039
end
end RectangularH3.FA2039S
