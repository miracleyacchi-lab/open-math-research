import ElevenActualCoordinateIdentity

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem actual_marked_coordinate
    (n r : I → ℕ)
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (d : GlobalVariation (V := V) n r)
    (s t : I) (i : Fin 6) (w : Fin (n s))
    {L : Type*} (e : Basis L ℂ (V t ⧸ S t i)) (l : L) :
    e.coord l (globalMarkedDifferential n r S d s t i (Pi.single w 1)) =
      e.coord l ((S t i).mkQ
        (d.1 (blockInsert n s (Pi.single (⟨i.val,by omega⟩,w) 1)) t)) := by
  classical
  have he : rowEmbedding (n s) i (Pi.single w 1) =
      (Pi.single (⟨i.val,by omega⟩,w) 1 : Ambient (n s)) := by
    funext p
    rcases p with ⟨u,v⟩
    by_cases hu : u = (⟨i.val,by omega⟩ : Fin 8) <;>
      by_cases hv : v = w <;>
      simp [rowEmbedding, pureCoordinates, Pi.single_apply, hu, hv, Prod.ext_iff]
  change e.coord l ((S t i).mkQ
    (d.1 (blockInsert n s (rowEmbedding (n s) i (Pi.single w 1))) t)) = _
  rw [he]

theorem marked_coordinate_ext
    {m : ℕ} {W L : Type*} [AddCommGroup W] [Module ℂ W]
    (e : Basis L ℂ W) (A B : (Fin m → ℂ) →ₗ[ℂ] W)
    (h : ∀ w l, e.coord l (A (Pi.single w 1)) =
      e.coord l (B (Pi.single w 1))) : A = B := by
  classical
  apply (Pi.basisFun ℂ (Fin m)).ext
  intro w
  apply e.repr.injective
  ext l
  simpa [Basis.coord_apply, Pi.basisFun_apply] using h w l

#print axioms actual_marked_coordinate
#print axioms marked_coordinate_ext

end RectangularH3.ElevenCore
