import CyclicGlobalCompletion0005
import CyclicExactRoster2342

namespace RectangularH3.G29OneTarget
open LinearMap

abbrev NativeReceiverY0027 (g : Fin 25) := Fin (K g.val) → ℂ
abbrev NativeReceiverZ0027 (g : Fin 25) := Fin (ell g.val) → ℂ

/-- The exact finite family of remaining local physical rank obligations. Each
row can use its own seed and quotient charts, with their real kernels. The
simultaneous raw point is chosen by the filled-row polynomial bridge. -/
theorem grid_of_native_receiver_witnesses0027
    (h : ∀ g : Fin 25, ∃ (t : RawYZ2320 → ℂ)
        (P : (Fin 47 → ℂ) →ₗ[ℂ] NativeReceiverY0027 g)
        (Q : (Fin 75 → ℂ) →ₗ[ℂ] NativeReceiverZ0027 g),
      Function.Surjective P ∧ Function.Surjective Q ∧
      P.ker = yRemoved2320 t g ∧ Q.ker = zRemoved2320 t g ∧
      Function.Surjective (cyclicProjectedCompletion0005 nativeGroup2342 nativeCenter2342
        nativeSpeed2342 (fun _ g => g) g t P Q)) :
    GridSpan 25 47 75 608 := by
  apply grid_from_local_completed_rows0005 nativeGroup2342 nativeCenter2342 nativeSpeed2342
    (fun _ g => g) native_center_inj2342 native_speed_inj2342
  intro g
  obtain ⟨t,P,Q,hP,hQ,hy,hz,hRank⟩ := h g
  exact ⟨t,cyclic_completed_row_onto0005 nativeGroup2342 nativeCenter2342 nativeSpeed2342
    (fun _ g => g) g t P Q hP hQ hy.le hz.le hRank⟩

#print axioms grid_of_native_receiver_witnesses0027
end RectangularH3.G29OneTarget
