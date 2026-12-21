import D8GaleArm1422
import D8NWordCache1445

namespace RectangularH3.Case3aD8Gale
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def cacheSlot31445 (u : Fin 2) : Fin 13 := ⟨6+u.val,by omega⟩
theorem nWordShard31445 : ∀ (u : Fin 2) (j : Fin 38),
    nWord1422 (cacheSlot31445 u) j = nWordCached1445 (cacheSlot31445 u) j := by
  decide +kernel
#print axioms nWordShard31445
end RectangularH3.Case3aD8Gale
