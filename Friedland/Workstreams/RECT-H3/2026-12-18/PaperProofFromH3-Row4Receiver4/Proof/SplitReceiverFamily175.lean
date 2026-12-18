import SplitReceiverExport175
import SplitReceiverSlice166

namespace RectangularH3.SmallWide.Split175
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split166
open RectangularH3.SmallWide.Split174 RectangularH3.FirstAxes.SixOne
open RectangularH3.EarlyTransport46
noncomputable section

/-- Receiver charts may be chosen independently, but their middle and third
raw tuples are chosen only once, after every nonzero guard is fixed. -/
theorem common_receiver_family {J : Type} [Fintype J]
    (g : J → Fin 15) (I : J → Type) [∀ j, Fintype (I j)]
    (T : ∀ j, ThirdFrame (g j))
    (M : ∀ j, I j → Matrix (Fin (66-m (g j))) (Fin (66-m (g j))) Poly)
    (lz : ∀ j, I j → Fin (66-m (g j)) → Fin 593)
    (h : ∀ j, ReceiverExport (g j) (T j) (M j) (lz j)) :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ j, Nonempty (ReceiverReady roster next address y z (g j)) := by
  classical
  choose den hd hl hr using h
  let guard := ∏ j, den j
  have hg : guard≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hd j)
  let A (j : J) := commonJointMatrix (g j) (T j) (M j) (lz j)
  obtain ⟨p,hp,hR⟩ := normalized_common_receiver_open A hl hg
  change eval p (∏ j, den j)≠0 at hp
  rw [map_prod] at hp
  exact ⟨midRaw (p ∘ Sum.inl), commonThirdRaw (p ∘ Sum.inr), fun j =>
    hr j p (Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j)) (hR j)⟩

theorem grid_of_receiver_exports
    (I : Fin 15 → Type) [∀ j, Fintype (I j)]
    (T : ∀ j, ThirdFrame j)
    (M : ∀ j, I j → Matrix (Fin (66-m j)) (Fin (66-m j)) Poly)
    (lz : ∀ j, I j → Fin (66-m j) → Fin 593)
    (h : ∀ j, ReceiverExport j (T j) (M j) (lz j)) :
    GridSpan 15 66 118 593 := by
  obtain ⟨y,z,hy⟩ := common_receiver_family id I T M lz h
  exact grid_of_ready_receivers roster next address y z hy

#print axioms grid_of_receiver_exports
#print axioms common_receiver_family
end
end RectangularH3.SmallWide.Split175
