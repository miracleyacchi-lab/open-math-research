import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
namespace RectangularH3.Backwards107
def activeMonoPhi1320530853 : Fin 20→Fin 20→ℤ :=
![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,158,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,221,158,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,312,221,158,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,312,312,221,158,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,312,312,312,221,158,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,188,312,312,312,221,158,0],![0,0,0,0,0,0,0,0,0,0,0,0,-53,220,312,312,312,221,158,0],![0,0,0,0,0,0,0,0,0,0,0,-150,105,243,312,312,312,221,368,0],![0,0,0,0,0,0,0,0,0,0,-437,-55,169,243,312,312,312,221,368,0],![0,0,0,0,0,0,0,0,0,-724,-342,-55,197,289,312,312,312,221,368,0],![0,0,0,0,0,0,0,0,-821,-566,-279,36,197,289,312,312,312,221,368,0],![0,0,0,0,0,0,0,-1062,-617,-457,-142,59,220,289,312,312,312,221,368,0],![0,0,0,0,0,0,-1186,-812,-462,-274,-73,105,243,312,312,312,312,221,368,0],![0,0,0,0,0,-1186,-909,-630,-252,-178,0,169,311,312,312,312,312,221,368,0],![0,0,0,0,-1186,-825,-643,-336,-72,-44,0,289,311,312,312,312,312,221,368,0],![0,0,0,-1095,-645,-379,-192,-22,0,0,63,374,438,312,312,312,312,221,368,0],![0,0,-1147,-860,-505,-234,-161,0,0,0,197,374,438,312,312,312,312,221,368,0],![0,-874,-397,-205,155,312,376,0,0,105,374,374,438,312,312,312,312,221,368,0]]
def activeMonoPsi1320530853 : Fin 20→ℤ := ![0,-1886,-1567,-1438,-1146,-943,-824,-608,-321,-224,0,224,385,500,569,611,569,347,431,0]

/-- Smallest predecessor count allowed by the (clipped) exact X budget. -/
def activeZmin1320530853 (p q x : ℕ) : ℕ :=
  let d:=p+q-20
  let K:=20-x
  let N:=K*(53-x)+x-(165+d*p)
  max K ((N+(K-1)-1)/(K-1))

def activeMinEdge1320530853 (p q x : Fin 20) : Prop :=
  let z0:=activeZmin1320530853 p.val q.val x.val
  if hz : z0<20 then
    0<p.val → 0<q.val → 0<x.val → 20≤p.val+q.val →
    p.val+q.val-20+1≤20-x.val →
    161*(p.val:ℤ)≥activeMonoPhi1320530853 p q-activeMonoPhi1320530853 ⟨z0,hz⟩ x+
      activeMonoPsi1320530853 p-activeMonoPsi1320530853 q+2047
  else True

instance activeMinEdge1320530853Decidable (p q x : Fin 20) :
    Decidable (activeMinEdge1320530853 p q x) := by
  unfold activeMinEdge1320530853
  infer_instance

/-- Only three indices and one monotone table are checked, rather than
an independent check for every compatible source/receiver pair. -/
theorem active_min_edges1320530853 :
    ∀ p q x : Fin 20, activeMinEdge1320530853 p q x := by
  decide +kernel

theorem active_phi_monotone1320530853 :
    ∀ z z' x : Fin 20, 0<x.val → 20≤z.val+x.val → z.val≤z'.val →
      activeMonoPhi1320530853 z x≤activeMonoPhi1320530853 z' x := by
  decide +kernel

#print axioms active_min_edges1320530853
#print axioms active_phi_monotone1320530853
end RectangularH3.Backwards107
