import D8LargeRelationRetainedCore1445
namespace RectangularH3.Case3aD8Gale.Retained1445
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem check25 : ∀ i : Fin 8, Check (.inr (Fin.ofNat 49 (25+i.val))) := by
  unfold Check
  decide +kernel

#print axioms check25
end RectangularH3.Case3aD8Gale.Retained1445
