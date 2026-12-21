import D8GaleArm1422
import D8NWordCache1445

namespace RectangularH3.Case3aD8Gale
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def cacheSlot61445 (u : Fin 1) : Fin 13 := ⟨12+u.val,by omega⟩
theorem nWordShard61445 : ∀ (u : Fin 1) (j : Fin 38),
    nWord1422 (cacheSlot61445 u) j = nWordCached1445 (cacheSlot61445 u) j := by
  decide +kernel
#print axioms nWordShard61445
end RectangularH3.Case3aD8Gale
