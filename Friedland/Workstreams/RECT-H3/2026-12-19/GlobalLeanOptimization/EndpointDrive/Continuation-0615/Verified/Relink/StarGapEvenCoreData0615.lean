import StarGapEvenCoreRWPart000615
import StarGapEvenCoreRWPart010615
import StarGapEvenCoreRWPart020615
import StarGapEvenCoreRWPart030615
import StarGapEvenCoreRWPart040615
import StarGapEvenCoreRWPart050615
import StarGapEvenCoreRWPart060615
import StarGapEvenCoreRWPart070615
import StarGapEvenCoreQPart000615
import StarGapEvenCoreQPart010615
import StarGapEvenCoreQPart020615
import StarGapEvenCoreQPart030615
namespace RectangularH3.StarBlocks0338.GapEvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
def X : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 4764)
 (.leaf 12883))
 (.leaf 2))
 (.fork (.fork (.leaf 4321)
 (.leaf 12890))
 (.leaf 17116)))
 (.fork (.fork (.fork (.leaf 18083)
 (.leaf 12897))
 (.leaf 18571))
 (.fork (.fork (.leaf 2052)
 (.leaf 17666))
 (.leaf 13449))))
 (.fork (.fork (.fork (.fork (.leaf 16384)
 (.leaf 5714))
 (.leaf 13011))
 (.fork (.fork (.leaf 13844)
 (.leaf 5636))
 (.leaf 10448)))
 (.fork (.fork (.fork (.leaf 17563)
 (.leaf 16899))
 (.leaf 14540))
 (.fork (.fork (.leaf 9282)
 (.leaf 1627))
 (.leaf 5380)))))
def Y : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 193470738)
 (.leaf 24188548))
 (.leaf 157829257))
 (.fork (.fork (.leaf 170967824)
 (.leaf 273171466))
 (.leaf 577833218)))
 (.fork (.fork (.fork (.leaf 1193674)
 (.leaf 587990116))
 (.leaf 608769156))
 (.fork (.fork (.leaf 193016032)
 (.leaf 306202850))
 (.leaf 289488924))))
 (.fork (.fork (.fork (.fork (.leaf 172570756)
 (.leaf 609301260))
 (.leaf 579174476))
 (.fork (.fork (.leaf 40442116)
 (.leaf 320968852))
 (.leaf 558661696)))
 (.fork (.fork (.fork (.leaf 605030684)
 (.leaf 409576737))
 (.leaf 604545116))
 (.fork (.fork (.leaf 474007683)
 (.leaf 137201752))
 (.leaf 293877522)))))
def Z : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 27129874707)
 (.leaf 10243065929))
 (.leaf 21649958592))
 (.fork (.fork (.leaf 21947236612)
 (.leaf 38055724673))
 (.leaf 4703986188)))
 (.fork (.fork (.fork (.leaf 19751351899)
 (.leaf 26980660433))
 (.leaf 28086241355))
 (.fork (.fork (.leaf 27955171874)
 (.leaf 38948309257))
 (.leaf 30491022859))))
 (.fork (.fork (.fork (.fork (.leaf 12357476483)
 (.leaf 19739509888))
 (.leaf 28360675873))
 (.fork (.fork (.leaf 10251968787)
 (.leaf 37053333780))
 (.leaf 37899806298)))
 (.fork (.fork (.fork (.leaf 8659992736)
 (.leaf 4564484642))
 (.leaf 27036553920))
 (.fork (.fork (.leaf 30403248674)
 (.leaf 22069487636))
 (.leaf 20418016904)))))
def R : Tree := (.fork (.fork (.fork RPart00 RPart04) (.fork RPart02 RPart06)) (.fork (.fork RPart01 RPart05) (.fork RPart03 RPart07)))
def W : Tree := (.fork (.fork (.fork WPart00 WPart04) (.fork WPart02 WPart06)) (.fork (.fork WPart01 WPart05) (.fork WPart03 WPart07)))
def Q : Tree := (.fork (.fork QPart00 QPart02) (.fork QPart01 QPart03))
def rids : Array (Fin 600) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599]
def row (i : Fin 600) : TensorIndex 5 10 12 := (rowId 5 10 12).symm rids[i.val]!
theorem all_wide_tree : treeWideOK 600 R W=true :=
  (treeWideOK_fork0615 600 (.fork (.fork RPart00 RPart04) (.fork RPart02 RPart06)) (.fork (.fork RPart01 RPart05) (.fork RPart03 RPart07)) (.fork (.fork WPart00 WPart04) (.fork WPart02 WPart06)) (.fork (.fork WPart01 WPart05) (.fork WPart03 WPart07)) (treeWideOK_fork0615 600 (.fork RPart00 RPart04) (.fork RPart02 RPart06) (.fork WPart00 WPart04) (.fork WPart02 WPart06) (treeWideOK_fork0615 600 RPart00 RPart04 WPart00 WPart04 wide_part_00 wide_part_04) (treeWideOK_fork0615 600 RPart02 RPart06 WPart02 WPart06 wide_part_02 wide_part_06)) (treeWideOK_fork0615 600 (.fork RPart01 RPart05) (.fork RPart03 RPart07) (.fork WPart01 WPart05) (.fork WPart03 WPart07) (treeWideOK_fork0615 600 RPart01 RPart05 WPart01 WPart05 wide_part_01 wide_part_05) (treeWideOK_fork0615 600 RPart03 RPart07 WPart03 WPart07 wide_part_03 wide_part_07)))

theorem all_words (u : Fin 648) : W.at u=pack 8192 600 (entry R u) :=
  treeWideOK_pack0615 600 R W all_wide_tree u

#print axioms all_words
#print axioms row
end RectangularH3.StarBlocks0338.GapEvenCore
