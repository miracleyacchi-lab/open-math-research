import SecondOwnedRank143
import SecondOwnerEquiv144
import SecondFreeBasis144
namespace RectangularH3.Second
open Matrix
abbrev pairRow181 : Fin 286 ≃ Fin 13 × Fin 22 := (@finProdFinEquiv 13 22).symm
abbrev armRow181 : Fin 35 ≃ Fin 13 ⊕ Fin 22 := (@finSumFinEquiv 13 22).symm
def radialFlat181 : Matrix (Fin 242) (Fin 286) (ZMod 1009) :=
  (radialMatrix x181 y181).submatrix id pairRow181
def armFlat181 (W : Matrix (Fin 286) (Fin 44) (ZMod 1009)) (k : Fin 181) :
    Matrix (Fin 35) (Fin 44) (ZMod 1009) :=
  (ownArm (x181 (Fin.castLE (by decide : 181 ≤ 242) k))
    (y181 (Fin.castLE (by decide : 181 ≤ 242) k)) *
      W.submatrix pairRow181.symm id).submatrix armRow181 id
def ownerMatrix181 (W : Matrix (Fin 286) (Fin 44) (ZMod 1009))
    (H : Fin 181 → Matrix (Fin 44) (Fin 11) (ZMod 1009)) (j : Fin 61) :
    Matrix (Fin 13 ⊕ Fin 22) ({k : Fin 181 // owner181 k = j} × Fin 11) (ZMod 1009) :=
  let t : Fin 242 := ⟨181+j, by have := j.isLt; omega⟩
  let D : Matrix (Fin 13 × Fin 22) ({k : Fin 181 // owner181 k = j} × Fin 11) (ZMod 1009) :=
    fun i kd => (W.submatrix pairRow181.symm id * H kd.1.val) i kd.2
  ownArm (x181 t) (y181 t) * D
def ownerEarlyFlat181 (W : Matrix (Fin 286) (Fin 44) (ZMod 1009))
    (H : Fin 181 → Matrix (Fin 44) (Fin 11) (ZMod 1009)) (j : Fin 61) (hj : j.val < 60) :
    Matrix (Fin 35) (Fin 33) (ZMod 1009) :=
  (ownerMatrix181 W H j).submatrix armRow181 (earlyBlockEquiv181 j hj)
def ownerLastFlat181 (W : Matrix (Fin 286) (Fin 44) (ZMod 1009))
    (H : Fin 181 → Matrix (Fin 44) (Fin 11) (ZMod 1009)) :
    Matrix (Fin 35) (Fin 11) (ZMod 1009) :=
  (ownerMatrix181 W H ⟨60, by decide⟩).submatrix armRow181 lastBlockEquiv181
theorem grid_of_flat_checked_181_144 [Fact (Nat.Prime 1009)]
    (W : Matrix (Fin 286) (Fin 44) (ZMod 1009))
    (H : Fin 181 → Matrix (Fin 44) (Fin 11) (ZMod 1009))
    (hW : ∀ v, radialFlat181.mulVec v = 0 → ∃ u, W.mulVec u = v)
    (hH : ∀ k v, (armFlat181 W k).mulVec v = 0 → ∃ u, (H k).mulVec u = v)
    (hearly : ∀ j hj v, (ownerEarlyFlat181 W H j hj).mulVec v = 0 → v = 0)
    (hlast : ∀ v, (ownerLastFlat181 W H).mulVec v = 0 → v = 0) :
    GridSpan 13 22 181 (expected 13 22 181) := by
  rw [endpoint181_expected]
  apply grid_of_owned_rank143 (n := 61) (f := 11) (L := 33) x181 y181 (by decide)
    owner181 owner181_support (W.submatrix pairRow181.symm id) H
  · exact lift_checked_minor_basis144 _ id pairRow181 _ W rfl hW
  · intro k v hv
    apply hH k v
    change ((_ : Matrix (Fin 13 ⊕ Fin 22) (Fin 44) (ZMod 1009)).submatrix armRow181 id).mulVec v = 0
    funext i
    exact congrFun hv (armRow181 i)
  · intro j
    by_cases hj : j.val < 60
    · exact lift_checked_minor_kernel144 (ownerMatrix181 W H j) armRow181
        (earlyBlockEquiv181 j hj) _ rfl (hearly j hj)
    · have hje : j = ⟨60, by decide⟩ := by
        apply Fin.ext
        have := j.isLt
        change j.val = 60
        omega
      subst j
      exact lift_checked_minor_kernel144 (ownerMatrix181 W H ⟨60, by decide⟩) armRow181
        lastBlockEquiv181 _ rfl hlast
#print axioms grid_of_flat_checked_181_144
end RectangularH3.Second
