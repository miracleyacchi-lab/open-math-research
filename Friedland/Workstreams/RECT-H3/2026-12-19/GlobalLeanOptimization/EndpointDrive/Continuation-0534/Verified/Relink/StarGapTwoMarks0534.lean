import StarLocalRead0411
import StarProjectedSparse0338
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section
def gap_twoNativeX : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 2258)
 (.leaf 6362))
 (.leaf 8728))
 (.fork (.leaf 17692)
 (.leaf 8274)))
 (.fork (.fork (.leaf 6228)
 (.leaf 17496))
 (.fork (.leaf 4368)
 (.leaf 12451))))
 (.fork (.fork (.fork (.leaf 4896)
 (.leaf 18178))
 (.fork (.leaf 4305)
 (.leaf 13011)))
 (.fork (.fork (.leaf 154)
 (.leaf 16921))
 (.fork (.leaf 5218)
 (.leaf 674)))))
def gap_twoNativeY : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 16994)
 (.leaf 537793))
 (.leaf 17024))
 (.fork (.leaf 18716)
 (.leaf 83468)))
 (.fork (.fork (.leaf 14020)
 (.leaf 17700))
 (.fork (.leaf 6419)
 (.leaf 361552))))
 (.fork (.fork (.fork (.leaf 1811)
 (.leaf 8466))
 (.fork (.leaf 16651)
 (.leaf 885448)))
 (.fork (.fork (.leaf 8290)
 (.leaf 18121))
 (.fork (.leaf 18715)
 (.leaf 889042)))))
def gap_twoNativeZ : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 394852)
 (.leaf 37749961))
 (.leaf 9308))
 (.fork (.leaf 637073)
 (.leaf 41992963)))
 (.fork (.fork (.leaf 115457)
 (.leaf 17628))
 (.fork (.leaf 82632)
 (.leaf 3289610))))
 (.fork (.fork (.fork (.leaf 280098)
 (.leaf 829449))
 (.fork (.leaf 262226)
 (.leaf 40775969)))
 (.fork (.fork (.leaf 860224)
 (.leaf 149082))
 (.fork (.leaf 636611)
 (.leaf 23992540)))))
def gap_twoX (t : Fin 17) (i : Fin 5) : ℂ := fx gap_twoNativeX t i
def gap_twoY (t : Fin 17) (i : Fin 7) : ℂ := fx gap_twoNativeY t i
def gap_twoZ (t : Fin 17) (i : Fin 9) : ℂ := fx gap_twoNativeZ t i

def gap_twoP : Marks 5 7 12 1 ℂ := oneFrom gap_twoX gap_twoY gap_twoZ


#print axioms gap_twoP
end
end RectangularH3.StarBlocks0338
