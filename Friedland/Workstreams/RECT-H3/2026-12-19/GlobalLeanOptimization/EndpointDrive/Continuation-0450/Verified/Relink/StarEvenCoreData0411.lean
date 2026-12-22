import StarEvenCoreRData0411
import StarEvenCoreWPart00411
import StarEvenCoreWPart10411
import StarEvenCoreWPart20411
import StarEvenCoreWPart30411
import StarEvenCoreQPart00411
import StarEvenCoreQPart10411
import StarEvenCoreQPart20411
import StarEvenCoreQPart30411
namespace RectangularH3.StarBlocks0338.EvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
def X : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 2258)
 (.leaf 6362))
 (.leaf 8728))
 (.fork (.leaf 17692)
 (.leaf 8274)))
 (.fork (.fork (.leaf 6228)
 (.leaf 17496))
 (.fork (.leaf 4368)
 (.leaf 12451))))
 (.fork (.fork (.fork (.fork (.leaf 4896)
 (.leaf 16994))
 (.leaf 18178))
 (.fork (.leaf 4305)
 (.leaf 13011)))
 (.fork (.fork (.leaf 154)
 (.leaf 16921))
 (.fork (.leaf 5218)
 (.leaf 674)))))

def Y : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 8758052)
 (.leaf 74468))
 (.leaf 864347))
 (.fork (.leaf 2901284)
 (.leaf 4760786)))
 (.fork (.fork (.leaf 149795)
 (.leaf 2363672))
 (.fork (.leaf 7083584)
 (.leaf 8753233))))
 (.fork (.fork (.fork (.fork (.leaf 4605131)
 (.leaf 9218057))
 (.leaf 8700108))
 (.fork (.leaf 6342755)
 (.leaf 336467)))
 (.fork (.fork (.leaf 4334748)
 (.leaf 110817))
 (.fork (.leaf 6886929)
 (.leaf 7188708)))))

def Z : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 627291)
 (.leaf 71405858))
 (.leaf 4796960))
 (.fork (.leaf 6952064)
 (.leaf 360484)))
 (.fork (.fork (.leaf 19994124)
 (.leaf 39945216))
 (.fork (.leaf 23892675)
 (.leaf 57148611))))
 (.fork (.fork (.fork (.fork (.leaf 55681762)
 (.leaf 70105217))
 (.leaf 74200260))
 (.fork (.leaf 23704080)
 (.leaf 67941064)))
 (.fork (.fork (.leaf 69843033)
 (.leaf 56989796))
 (.fork (.leaf 71410788)
 (.leaf 18878473)))))

def W : Tree := .fork (.fork WPart0 WPart2) (.fork WPart1 WPart3)

def Q : Tree := .fork (.fork QPart0 QPart2) (.fork QPart1 QPart3)
def rids : Array (Fin 360) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359]
def row (i : Fin 360) : TensorIndex 5 8 9 := (rowId 5 8 9).symm rids[i.val]!

#print axioms row
end RectangularH3.StarBlocks0338.EvenCore
