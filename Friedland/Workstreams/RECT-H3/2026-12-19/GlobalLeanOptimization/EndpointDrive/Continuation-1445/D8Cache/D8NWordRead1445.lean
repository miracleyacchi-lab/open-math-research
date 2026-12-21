import D8NWordShard01445
import D8NWordShard11445
import D8NWordShard21445
import D8NWordShard31445
import D8NWordShard41445
import D8NWordShard51445
import D8NWordShard61445
namespace RectangularH3.Case3aD8Gale
theorem nWord_cached_read1445 (i : Fin 13) (j : Fin 38) :
    nWord1422 i j = nWordCached1445 i j := by
  by_cases h0 : i.val < 2
  ·
    let ii : Fin 2 := ⟨i.val-0,by omega⟩
    have he : cacheSlot01445 ii = i := Fin.ext (by dsimp [cacheSlot01445,ii]; omega)
    simpa only [he] using nWordShard01445 ii j
  by_cases h1 : i.val < 4
  ·
    let ii : Fin 2 := ⟨i.val-2,by omega⟩
    have he : cacheSlot11445 ii = i := Fin.ext (by dsimp [cacheSlot11445,ii]; omega)
    simpa only [he] using nWordShard11445 ii j
  by_cases h2 : i.val < 6
  ·
    let ii : Fin 2 := ⟨i.val-4,by omega⟩
    have he : cacheSlot21445 ii = i := Fin.ext (by dsimp [cacheSlot21445,ii]; omega)
    simpa only [he] using nWordShard21445 ii j
  by_cases h3 : i.val < 8
  ·
    let ii : Fin 2 := ⟨i.val-6,by omega⟩
    have he : cacheSlot31445 ii = i := Fin.ext (by dsimp [cacheSlot31445,ii]; omega)
    simpa only [he] using nWordShard31445 ii j
  by_cases h4 : i.val < 10
  ·
    let ii : Fin 2 := ⟨i.val-8,by omega⟩
    have he : cacheSlot41445 ii = i := Fin.ext (by dsimp [cacheSlot41445,ii]; omega)
    simpa only [he] using nWordShard41445 ii j
  by_cases h5 : i.val < 12
  ·
    let ii : Fin 2 := ⟨i.val-10,by omega⟩
    have he : cacheSlot51445 ii = i := Fin.ext (by dsimp [cacheSlot51445,ii]; omega)
    simpa only [he] using nWordShard51445 ii j
  let ii : Fin 1 := ⟨i.val-12,by omega⟩
  have he : cacheSlot61445 ii = i := Fin.ext (by dsimp [cacheSlot61445,ii]; omega)
  simpa only [he] using nWordShard61445 ii j
#print axioms nWord_cached_read1445
end RectangularH3.Case3aD8Gale
