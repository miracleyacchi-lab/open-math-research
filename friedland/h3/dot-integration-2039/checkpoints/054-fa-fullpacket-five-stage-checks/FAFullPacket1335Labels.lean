import FAFullPacket1335Data
open scoped BigOperators
namespace FAHall2039.FAFullPacket1335
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem labelBound : ∀ (i:Owner)(v:Fin (M i)), start i+v.val<101 := by decide +kernel
def ownerLabelFn (x:Σ i:Owner,Fin (M i)):Label :=
  ⟨start x.1+x.2.val,labelBound x.1 x.2⟩
theorem ownerLabel_inj : Function.Injective ownerLabelFn := by
  have h:∀ x y:Σ i:Owner,Fin (M i),ownerLabelFn x=ownerLabelFn y→x=y := by decide +kernel
  exact fun _ _ hxy=>h _ _ hxy
def ownerLabel : (Σ i:Owner,Fin (M i))↪Label := ⟨ownerLabelFn,ownerLabel_inj⟩
theorem ownerLabel_surj : Function.Surjective ownerLabelFn := by
  have h:∀ y:Label,∃ x:Σ i:Owner,Fin (M i), ownerLabelFn x=y := by decide +kernel
  exact h

end FAHall2039.FAFullPacket1335
