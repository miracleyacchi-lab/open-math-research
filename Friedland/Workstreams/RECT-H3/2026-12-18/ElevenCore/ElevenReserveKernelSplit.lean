import ElevenReserveRow

namespace RectangularH3.ElevenCore

variable {X Y V : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]

/-- The reserve graph is a complement of the old kernel.
No dimension computation or explicit basis completion is needed. -/
theorem reserve_kernel_split
    (F : X →ₗ[ℂ] V) (G : Y →ₗ[ℂ] V)
    (s : Y →ₗ[ℂ] X) (hs : ∀ y, F (s y) + G y = 0)
    (x : X) (y : Y) (h : F x + G y = 0) :
    ∃! k : F.ker, (x,y) = ((k : X) + s y,y) := by
  have hk : x - s y ∈ F.ker := by
    change F (x - s y) = 0
    rw [map_sub]
    have h' : F x = F (s y) := add_right_cancel (h.trans (hs y).symm)
    rw [h',sub_self]
  refine ⟨⟨x-s y,hk⟩,?_,?_⟩
  · simp
  · intro k he
    apply Subtype.ext
    have he' := congrArg Prod.fst he
    change x = (k : X) + s y at he'
    change (k : X) = x - s y
    rw [he',add_sub_cancel_right]

/-- A graph lift of any independent reserve family is independent,
because its projection is the original family. -/
theorem reserve_graph_independent {J : Type*}
    (s : Y →ₗ[ℂ] X) (v : J → Y)
    (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (fun j => (s (v j),v j)) := by
  let p : X × Y →ₗ[ℂ] Y := LinearMap.snd ℂ X Y
  apply LinearIndependent.of_comp p
  exact hv

end RectangularH3.ElevenCore
