import StarLocalRead0411
import StarProjectedSparse0338
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section
def evenNativeX : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 2258)
 (.leaf 6362))
 (.leaf 8728))
 (.fork (.fork (.leaf 17692)
 (.leaf 18136))
 (.leaf 8274)))
 (.fork (.fork (.fork (.leaf 6228)
 (.leaf 17618))
 (.leaf 17496))
 (.fork (.fork (.leaf 4368)
 (.leaf 14402))
 (.leaf 12451))))
 (.fork (.fork (.fork (.fork (.leaf 4896)
 (.leaf 16994))
 (.leaf 18178))
 (.fork (.fork (.leaf 4305)
 (.leaf 784))
 (.leaf 13011)))
 (.fork (.fork (.fork (.leaf 154)
 (.leaf 17411))
 (.leaf 16921))
 (.fork (.leaf 5218)
 (.leaf 674)))))

def evenNativeY : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 8758052)
 (.leaf 74468))
 (.leaf 864347))
 (.fork (.fork (.leaf 2901284)
 (.leaf 75841633))
 (.leaf 4760786)))
 (.fork (.fork (.fork (.leaf 149795)
 (.leaf 441452699))
 (.leaf 2363672))
 (.fork (.fork (.leaf 7083584)
 (.leaf 562937956))
 (.leaf 8753233))))
 (.fork (.fork (.fork (.fork (.leaf 4605131)
 (.leaf 9218057))
 (.leaf 8700108))
 (.fork (.fork (.leaf 6342755)
 (.leaf 419768035))
 (.leaf 336467)))
 (.fork (.fork (.fork (.leaf 4334748)
 (.leaf 544082201))
 (.leaf 110817))
 (.fork (.leaf 6886929)
 (.leaf 7188708)))))

def evenNativeZ : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 627291)
 (.leaf 71405858))
 (.leaf 4796960))
 (.fork (.fork (.leaf 6952064)
 (.leaf 4623270099))
 (.leaf 360484)))
 (.fork (.fork (.fork (.leaf 19994124)
 (.leaf 4838736977))
 (.leaf 39945216))
 (.fork (.fork (.leaf 23892675)
 (.leaf 327436500))
 (.leaf 57148611))))
 (.fork (.fork (.fork (.fork (.leaf 55681762)
 (.leaf 70105217))
 (.leaf 74200260))
 (.fork (.fork (.leaf 23704080)
 (.leaf 1108100760))
 (.leaf 67941064)))
 (.fork (.fork (.fork (.leaf 69843033)
 (.leaf 3293577496))
 (.leaf 56989796))
 (.fork (.leaf 71410788)
 (.leaf 18878473)))))

def evenX (t : Fin 23) (i : Fin 5) : ℂ := fx evenNativeX t i
def evenY (t : Fin 23) (i : Fin 10) : ℂ := fx evenNativeY t i
def evenZ (t : Fin 23) (i : Fin 11) : ℂ := fx evenNativeZ t i

def evenP : Marks 8 9 18 1 ℂ := oneFrom evenX evenY evenZ


#print axioms evenP
end
end RectangularH3.StarBlocks0338
