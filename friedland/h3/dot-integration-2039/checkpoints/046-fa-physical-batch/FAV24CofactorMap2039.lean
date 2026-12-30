import FAV24CofactorPhysical2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
variable {r b : ℕ} {Q P : Type*} [DecidableEq Q]

/-- The one physical cofactor coefficient table is polynomial in all
raw second-factor coordinates; specialize it under a literal ring map. -/
theorem cofactorW_map2039 (f : R→+* S)
    (Y : Fin r→Fin b→R) (s : P→Fin r) (m : P→Fin b→Fin r)
    (src : P→Fin b→Bool) (q0 : P→Q) (qs : P→Fin b→Q) :
    (cofactorW2039 Y s m src q0 qs).map f =
      cofactorW2039 (fun i j=>f (Y i j)) s m src q0 qs := by
  classical
  ext q p
  have hdet : f (packetBasis2039 Y (m p)).det =
      (packetBasis2039 (fun i j=>f (Y i j)) (m p)).det :=
    f.map_det _
  have hc (i : Fin b) : f (packetCofactor2039 Y (m p) (s p) i) =
      packetCofactor2039 (fun i j=>f (Y i j)) (m p) (s p) i :=
    congrFun (packetCofactorMap2039 f Y (m p) (s p)) i
  change f (cofactorW2039 Y s m src q0 qs q p) = _
  simp only [cofactorW2039,map_sub,map_sum]
  congr 1
  · split <;> simp [hdet]
  · apply Finset.sum_congr rfl
    intro i _
    split <;> simp [hc]

#print axioms cofactorW_map2039
end
end RectangularH3.FA2039S
