import FAV24PacketLeadingDiag2039
import FAV24CofactorPhysical2039

open RectangularH3 Matrix Filter Topology
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H]

/-- Entire physical cyclic limit using the literal determinant-cofactor
construction. The remaining hypothesis is surjectivity of this ONE actual
polynomial baseline+lead matrix, not independent receiver supplies. -/
theorem grid_of_actual_cofactor_packet_diag2039
    (owner : Fin r → Fin a) (next : Fin a → Fin a) (noFix : ∀i,next i≠i)
    (l u : Q → Fin r) (same : ∀q,owner (l q)=owner (u q))
    (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ)
    (s e : P → Fin r) (m : P → Fin b → Fin r)
    (src : P → Fin b → Bool) (q0 : P → Q) (qs : P → Fin b → Q)
    (hl0 : ∀p,l (q0 p)=s p)
    (hls : ∀p i,src p i=true→l (qs p i)=m p i)
    (hu0 : ∀p,u (q0 p)=e p)
    (hus : ∀p i,src p i=true→u (qs p i)=e p)
    (nextOwner : ∀p i,src p i=false→ owner (m p i)=next (owner (e p)))
    (G : ℕ) (hG : 0<G) (group : Fin r → H) (center : H → ℂ)
    (inj : Function.Injective center)
    (α β : Fin r → ℕ) (A B : P → ℕ) (v : Fin r → Fin a → ℂ)
    (bd : ∀q,l q≠u q→ group (l q)=group (u q)→ β (l q)≠β (u q)) :
    let W := cofactorW2039 Y s m src q0 qs
    let slope := packetSlope2039 G group center β
    let vel := packetVel2039 G α v
    (∀ q p,W q p≠0→l q≠u q→group (l q)=group (u q) →
        A p+min (β (l q)) (β (u q))≤B p+min (α (l q)) (α (u q))) →
    (∀ q p,W q p≠0→group (l q)≠group (u q) →
        A p<B p+G+min (α (l q)) (α (u q))) →
    Function.Surjective (((baseTangentFA2039 owner next (slope 0) (vel 0) Y Z).fromCols
        (div0 owner next l u Y Z)).fromCols
        (packetLead2039 owner next l u group α β A B v Y Z W)).mulVec →
    GridSpan a b c r := by
  classical
  dsimp only
  intro hSame hCross fill
  have sepQ : ∀q,∀ᶠ t in 𝓝[≠] (0:ℂ),l q≠u q→
      packetSlope2039 G group center β t (l q)≠packetSlope2039 G group center β t (u q) := by
    intro q
    by_cases h : l q=u q
    · exact Eventually.of_forall (fun _ h' =>False.elim (h' h))
    · exact (packetSlopePair2039 G hG group center inj β l u bd q h).mono
        (fun _ ht _=>ht)
  have sep := Filter.eventually_all.mpr sepQ
  apply grid_of_cyclicLimit2039 owner next noFix l u same
    (packetSlope2039 G group center β) sep (packetVel2039 G α v) Y Z
    (cancelCoeff2039 (a:=a) (b:=b) e (cofactorG2039 Y s m src) Z)
    (cofactorW2039 Y s m src q0 qs)
  · exact cofactorCyclicCancel2039 owner next l u same Y Z s e m src q0 qs hl0 hls hu0 hus
      nextOwner (packetSlope2039 G group center β 0) (packetVel2039 G α v 0)
  · exact packetLeadingDiag2039 G hG owner next l u group center inj α β A B v Y Z
      (cofactorW2039 Y s m src q0 qs) bd hSame hCross
  · exact fill
#print axioms grid_of_actual_cofactor_packet_diag2039
end
end RectangularH3.FA2039S
