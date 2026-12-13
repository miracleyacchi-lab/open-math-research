import ResearchVerification.Friedland.GenericSquareGrowth
import ResearchVerification.Friedland.SquareH2.TransposeMinor1009

/-! Exact 9 x 11 x 11 anchor from the retained December 7 factors.
Sparse pivot selection is untrusted; the actual permuted minor is checked. -/
namespace ResearchVerification.Friedland.SquareH2.OddLiteral911

open Matrix GroupedCollisionGlue
open scoped Nat

def factors : Array ℤ := #[1,152,0,0,0,0,0,0,0,823,688,0,0,0,0,0,0,994,134,140,325,614,0,0,0,0,0,0,418,769,450,
  1,528,0,0,0,0,0,0,0,190,588,0,0,0,0,0,0,323,187,734,393,462,0,0,0,0,0,0,563,569,674,
  0,0,1,548,0,0,0,0,0,203,787,0,0,0,0,0,0,567,354,873,474,919,0,0,0,0,0,0,273,277,50,
  0,0,1,827,0,0,0,0,0,502,463,0,0,0,0,0,0,267,524,335,838,659,0,0,0,0,0,0,770,406,815,
  0,0,0,0,1,945,0,0,0,462,20,0,0,0,0,0,0,971,663,173,434,195,0,0,0,0,0,0,89,861,754,
  0,0,0,0,1,541,0,0,0,245,986,0,0,0,0,0,0,986,749,879,213,195,0,0,0,0,0,0,290,977,10,
  0,0,0,0,0,0,147,627,199,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,429,993,959,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,678,74,765,1,1,0,0,0,0,0,0,235,261,22,1,1,0,0,0,0,0,0,782,247,359,
  1,781,0,0,0,0,0,0,0,0,0,917,527,0,0,0,0,928,829,98,0,0,165,186,0,0,0,0,111,928,103,
  1,647,0,0,0,0,0,0,0,0,0,481,781,0,0,0,0,547,749,503,0,0,338,981,0,0,0,0,225,435,302,
  0,0,1,69,0,0,0,0,0,0,0,625,587,0,0,0,0,662,208,923,0,0,219,727,0,0,0,0,840,137,837,
  0,0,1,7,0,0,0,0,0,0,0,873,252,0,0,0,0,796,428,169,0,0,200,596,0,0,0,0,223,911,417,
  0,0,0,0,1,453,0,0,0,0,0,117,204,0,0,0,0,266,202,776,0,0,617,341,0,0,0,0,247,977,724,
  0,0,0,0,1,221,0,0,0,0,0,991,756,0,0,0,0,640,95,559,0,0,871,407,0,0,0,0,382,439,263,
  0,0,0,0,0,0,652,869,298,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,189,874,81,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
  0,0,0,0,0,0,780,149,219,0,0,1,1,0,0,0,0,156,885,186,0,0,1,1,0,0,0,0,835,5,586,
  1,689,0,0,0,0,0,0,0,0,0,0,0,890,590,0,0,1007,419,79,0,0,0,0,925,797,0,0,102,84,824,
  1,799,0,0,0,0,0,0,0,0,0,0,0,554,806,0,0,215,481,559,0,0,0,0,429,324,0,0,127,764,338,
  0,0,1,119,0,0,0,0,0,0,0,0,0,960,795,0,0,479,524,891,0,0,0,0,180,895,0,0,382,502,373,
  0,0,1,878,0,0,0,0,0,0,0,0,0,759,567,0,0,605,656,758,0,0,0,0,943,799,0,0,770,990,546,
  0,0,0,0,1,762,0,0,0,0,0,0,0,923,408,0,0,212,376,977,0,0,0,0,85,880,0,0,573,357,27,
  0,0,0,0,1,951,0,0,0,0,0,0,0,788,734,0,0,468,663,603,0,0,0,0,914,407,0,0,149,397,808,
  0,0,0,0,0,0,790,511,1004,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
  0,0,0,0,0,0,194,915,616,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,
  0,0,0,0,0,0,494,215,996,0,0,0,0,1,1,0,0,966,788,389,0,0,0,0,1,1,0,0,532,759,774,
  1,638,0,0,0,0,0,0,0,0,0,0,0,0,0,614,309,274,385,972,0,0,0,0,0,0,979,698,302,900,518,
  1,297,0,0,0,0,0,0,0,0,0,0,0,0,0,342,619,42,689,699,0,0,0,0,0,0,339,754,333,733,539,
  0,0,1,510,0,0,0,0,0,0,0,0,0,0,0,814,38,249,652,542,0,0,0,0,0,0,349,943,167,807,100,
  0,0,1,737,0,0,0,0,0,0,0,0,0,0,0,112,89,100,924,510,0,0,0,0,0,0,424,618,465,12,479,
  0,0,0,0,1,740,0,0,0,0,0,0,0,0,0,72,142,37,937,792,0,0,0,0,0,0,870,969,161,933,10,
  0,0,0,0,1,440,0,0,0,0,0,0,0,0,0,843,785,45,719,708,0,0,0,0,0,0,926,94,960,376,648,
  0,0,0,0,0,0,923,490,359,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,0,9,1002,365,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
  0,0,0,0,0,0,795,858,776,0,0,0,0,0,0,1,1,582,581,688,0,0,0,0,0,0,1,1,306,44,5,
  80,627,502,951,877,748,395,655,309,0,0,0,0,0,0,0,0,227,439,596,0,0,0,0,0,0,0,0,502,116,102,
  863,851,2,942,848,387,204,67,560,0,0,0,0,0,0,0,0,886,166,927,0,0,0,0,0,0,0,0,120,603,386]
def selected : Array ℕ := #[186,187,188,189,190,191,192,193,194,217,218,219,220,221,222,223,224,225,465,466,467,468,469,470,471,472,473,496,497,498,499,
  500,501,502,503,504,744,745,746,747,748,749,750,751,752,775,776,777,778,779,780,781,782,783,1023,1024,1025,1026,1027,1028,1029,1030,
  1031,1054,1055,1056,1057,1058,1059,1060,1061,1062,197,485,198,516,199,764,200,795,201,1043,202,1074,208,474,209,505,210,753,211,784,212,
  1032,213,1063,228,486,229,517,230,765,231,796,232,1044,233,1075,239,475,240,506,241,754,242,785,243,1033,244,1064,478,766,479,797,
  480,1045,481,1076,489,755,490,786,491,1034,492,1065,509,767,510,798,511,1046,512,1077,520,756,521,787,522,1035,523,1066,759,1047,760,
  1078,770,1036,771,1067,790,1048,791,1079,801,1037,802,1068,259,260,261,262,263,264,270,271,272,273,274,275,537,536,540,541,542,543,
  548,547,551,552,553,554,816,815,818,817,821,822,827,826,829,828,832,833,1095,1094,1097,1096,1099,1098,1106,1105,1108,1107,1110,1109,196,
  237,207,226,477,518,488,507,758,799,769,788,1039,1080,1050,1069,203,204,205,214,215,216,234,235,236,245,246,247,482,483,484,493,
  494,495,513,514,515,524,525,526,761,762,763,772,773,774,792,793,794,803,804,805,1040,1041,1042,1051,1052,1053,1071,1072,1073,1082,1083,
  1084,11,42,12,43,13,44,14,45,15,46,16,47,22,53,23,54,24,55,25,56,26,57,27,58,73,104,74,105,75,106,
  76,107,77,108,78,109,84,115,85,116,86,117,87,118,88,119,89,120,135,166,136,167,137,168,138,169,139,170,140,171,146,
  177,147,178,148,179,149,180,150,181,151,182,289,320,288,319,292,323,293,324,294,325,295,326,300,331,299,330,303,334,304,335,
  305,336,306,337,351,382,350,381,354,385,355,386,356,387,357,388,362,393,361,392,365,396,366,397,367,398,368,399,413,444,412,
  443,416,447,417,448,418,449,419,450,424,455,423,454,427,458,428,459,429,460,430,461,568,599,567,598,570,601,569,600,573,604,
  574,605,579,610,578,609,581,612,580,611,584,615,585,616,630,661,629,660,632,663,631,662,635,666,636,667,641,672,640,671,643,
  674,642,673,646,677,647,678,692,723,691,722,694,725,693,724,697,728,698,729,703,734,702,733,705,736,704,735,708,739,709,740,
  847,878,846,877,849,880,848,879,851,882,850,881,858,889,857,888,860,891,859,890,862,893,861,892,909,940,908,939,911,942,910,
  941,913,944,912,943,920,951,919,950,922,953,921,952,924,955,923,954,971,1002,970,1001,973,1004,972,1003,975,1006,974,1005,982,1013,
  981,1012,984,1015,983,1014,986,1017,985,1016,1100,1111,9,10,71,72,133,134,290,291,352,353,414,415,571,572,633,634,695,696,852,
  853,914,915,976,977,40,41,102,103,164,165,321,322,383,384,445,446,602,603,664,665,726,727,883,884,945,946,1007,1008,257,258,
  268,269,538,539,549,550,819,820,830,831,1101,1112,17,18,19,29,30,79,80,81,91,92,141,142,143,153,154,296,297,298,308,
  309,358,359,360,370,371,420,421,422,432,433,575,576,577,587,588,637,638,639,649,650,699,700,701,711,712,854,855,856,866,867,
  916,917,918,928,929,978,979,980,990,991,48,49,50,110,111,112,172,173,174,327,328,329,389,390,391,451,452,453,606,607,608,
  668,669,670,730,731,732,885,886,887,947,948,949,1009,1010,1011,60,61,122,123,184,185,339,340,401,402,463,464,618,619,680,681,
  742,743,897,898,959,960,1021,1022,1103,1104,1114,1115,266,267,277,278,545,546,556,557,824,825,835,836,1122,1091,1123,1124,1092,0,31,
  63,94,125,156,249,155,20,21,51,248,52,62,3,34,5,36,279,310,342,373,404,435,528,301,302,332,333,341,372,403,282,
  313,343,374,406,437,530,405,281,312,394,363,364,395,284,315,558,589,621,652,683,714,807,582,583,613,614,620,651,682,1116,1147,
  561,592,563,594,837,868,962,900,931,993,1086,863,864,894,895,899,930,961,1117,1148,840,871,964,901,932,995,1088,839,870,925,926,
  956,957,963,842,873,965,904,935,996,1090,841,872,903,934,987,988,1018,64,95,127,158,251,2,33,113,82,83,114,126,1118,1149,
  67,98,128,159,253,4,66,35,97,144,145,175,346,377,407,438,532,283,314,345,376,425,426,456,622,653,685,716,809,560,591,
  644,645,675,676,684,1119,1150,625,656,686,717,811,810,562,593,624,655,706,741,1120,1151,1121,1152,845,876,907,938,969,8,39,70,
  101,132,256,163,254,287,318,349,380,411,442,535,533,566,597,628,659,690,721,814,812,626,564,378,285,6,69,255,38,7,37,
  68,99,100,130,534,813,1153,286,409,316,317,347,348,379,1155,1154,565,689,595,596,627,657,658,1093,843,874,998,875,844,905,906,
  936,937,967,157,250,436,529,715,808,994,1087,93,124,434,527,713,806,992,1085,176,737,252,457,531,707,1019,1089,131,441,161,162,
  410,440,688,719,720,968,999,1000,1143,1129,1125,1128,1131,1126,1127,1165,1130,1158,1132,1133,1134,1136,1137,1172,1163,1176,1138,1162,1139,1140,1161,
  1141,1142,1144,1145]
private def rowOrderChunk0 : Array ℕ := #[0,121,242,363,484,605,726,847,968,12,133,254,375,496,617,738,859,980,24,145,266,387,508,629,750,871,992,36,157,278,399,520,641,762,883,1004,48,169,290,411,532,653,774,895,1016,60,181,302,423,544,665,786,907,1028,72,193,314,435,556,677,798,919,1040,84]
private def rowOrderChunk1 : Array ℕ := #[205,326,447,568,689,810,931,1052,748,869,759,880,770,891,781,902,792,913,803,924,728,849,729,850,730,851,731,852,732,853,733,854,749,870,760,881,771,892,782,903,793,914,804,925,739,860,740,861,741,862,742,863,743,864,744,865,772,893,783,904,794,915,805,926]
private def rowOrderChunk2 : Array ℕ := #[752,873,753,874,754,875,755,876,773,894,784,905,795,916,806,927,763,884,764,885,765,886,766,887,796,917,807,928,776,897,777,898,797,918,808,929,787,908,788,909,990,1001,1012,1023,1034,1045,970,971,972,973,974,975,981,982,1014,1025,1036,1047,991,1002,994,995,996,997]
private def rowOrderChunk3 : Array ℕ := #[983,984,1005,1006,1038,1049,1013,1024,1015,1026,1018,1019,985,986,1007,1008,1029,1030,1035,1046,1037,1048,1039,1050,737,858,727,848,761,882,751,872,785,906,775,896,809,1051,799,1041,814,825,836,734,735,736,815,826,837,745,746,747,816,827,838,756,757,758,817,828,839,767,768,769]
private def rowOrderChunk4 : Array ℕ := #[818,829,840,778,779,780,819,830,841,789,790,791,820,831,842,800,801,802,821,832,843,811,812,813,22,143,33,154,44,165,55,176,66,187,77,198,2,123,3,124,4,125,5,126,6,127,7,128,264,385,275,396,286,407,297,418,308,429,319,440,244,365,245,366]
private def rowOrderChunk5 : Array ℕ := #[246,367,247,368,248,369,249,370,506,627,517,638,528,649,539,660,550,671,561,682,486,607,487,608,488,609,489,610,490,611,491,612,13,14,134,135,46,167,57,178,68,189,79,200,23,34,144,155,26,147,27,148,28,149,29,150,255,256,376,377,288,409,299,420]
private def rowOrderChunk6 : Array ℕ := #[310,431,321,442,265,276,386,397,268,389,269,390,270,391,271,392,497,498,618,619,530,651,541,662,552,673,563,684,507,518,628,639,510,631,511,632,512,633,513,634,15,16,136,137,37,38,158,159,70,191,81,202,45,56,166,177,47,58,168,179,50,171,51,172]
private def rowOrderChunk7 : Array ℕ := #[257,258,378,379,279,280,400,401,312,433,323,444,287,298,408,419,289,300,410,421,292,413,293,414,499,500,620,621,521,522,642,643,554,675,565,686,529,540,650,661,531,542,652,663,534,655,535,656,17,18,138,139,39,40,160,161,61,62,182,183,67,78,188,199]
private def rowOrderChunk8 : Array ℕ := #[69,80,190,201,71,82,192,203,259,260,380,381,281,282,402,403,303,304,424,425,309,320,430,441,311,322,432,443,313,324,434,445,501,502,622,623,523,524,644,645,545,546,666,667,551,562,672,683,553,564,674,685,555,566,676,687,921,941,1,11,243,253,485,495]
private def rowOrderChunk9 : Array ℕ := #[25,35,267,277,509,519,49,59,291,301,533,543,73,83,315,325,557,567,8,19,250,261,492,503,30,41,272,283,514,525,52,63,294,305,536,547,74,85,316,327,558,569,855,866,935,936,877,888,937,938,899,910,939,940,932,942,88,99,110,9,10,330,341,352]
private def rowOrderChunk10 : Array ℕ := #[251,252,572,583,594,493,494,90,101,112,31,32,332,343,354,273,274,574,585,596,515,516,92,103,114,53,54,334,345,356,295,296,576,587,598,537,538,94,105,116,75,76,336,347,358,317,318,578,589,600,559,560,89,100,111,331,342,353,573,584,595,91,102,113]
private def rowOrderChunk11 : Array ℕ := #[333,344,355,575,586,597,93,104,115,335,346,357,577,588,599,95,106,117,337,348,359,579,590,601,20,21,262,263,504,505,42,43,284,285,526,527,64,65,306,307,548,549,86,87,328,329,570,571,952,963,922,923,946,957,856,857,948,959,878,879,950,961,900,901]
private def rowOrderChunk12 : Array ℕ := #[822,1062,943,1064,1053,122,129,140,130,131,132,141,142,210,221,209,220,232,231,364,371,606,613,146,151,152,156,153,162,163,164,212,211,223,222,233,234,388,393,398,394,395,404,405,406,453,454,464,465,476,475,630,635,170,173,174,184,175,180,185,186,214,213,225]
private def rowOrderChunk13 : Array ℕ := #[224,235,236,96,107,412,415,654,657,194,195,196,197,208,204,206,207,216,215,227,226,237,238,217,218,436,437,438,449,439,446,448,450,457,458,469,468,480,479,678,679,680,681,688,690,691,692,699,700,710,711,722,721,372,373,374,382,383,384,451,462,452,463,474]
private def rowOrderChunk14 : Array ℕ := #[473,338,349,614,615,616,624,625,626,693,694,704,705,716,715,636,637,640,646,647,648,695,696,717,707,718,706,416,417,422,426,427,428,466,456,467,455,478,477,459,460,658,659,664,668,669,670,697,698,708,709,720,719,592,581,713,702,1073,1084,1042,1043,1044,976,977]
private def rowOrderChunk15 : Array ℕ := #[978,1056,1067,1078,987,988,998,999,1000,1058,1069,1080,1009,1010,1020,1022,1021,1060,1071,1082,1031,1032,951,962,949,960,947,958,979,867,868,1057,969,1068,989,1079,1003,1027,823,889,993,1059,890,1070,1011,1081,1065,944,911,912,1017,1033,1061,1072,1083,930,953,964,933,934,1063,920,1054,1074]
private def rowOrderChunk16 : Array ℕ := #[1085,1055,360,471,339,350,470,361,481,482,118,119,97,108,228,229,239,240,603,724,580,701,591,712,602,723,945,824,1066,965,845,844,846,966,967,1086,1087,1088,714,98,109,120,219,230,241,472,340,351,362,582,833,461,483,703,593,834,604,725,835,954,1075,955,956,1076]
private def rowOrderChunk17 : Array ℕ := #[1077]

def rowOrder : Array ℕ := ((((rowOrderChunk0 ++ rowOrderChunk1) ++ (rowOrderChunk2 ++ rowOrderChunk3)) ++ ((rowOrderChunk4 ++ rowOrderChunk5) ++ (rowOrderChunk6 ++ (rowOrderChunk7 ++ rowOrderChunk8)))) ++ (((rowOrderChunk9 ++ rowOrderChunk10) ++ (rowOrderChunk11 ++ rowOrderChunk12)) ++ ((rowOrderChunk13 ++ rowOrderChunk14) ++ (rowOrderChunk15 ++ (rowOrderChunk16 ++ rowOrderChunk17)))))

private def rowOrderLookup (i : ℕ) : ℕ :=
  (if i < 576 then (if i < 256 then (if i < 128 then (if i < 64 then (rowOrderChunk0[i - 0]?).getD 0 else (rowOrderChunk1[i - 64]?).getD 0) else (if i < 192 then (rowOrderChunk2[i - 128]?).getD 0 else (rowOrderChunk3[i - 192]?).getD 0)) else (if i < 384 then (if i < 320 then (rowOrderChunk4[i - 256]?).getD 0 else (rowOrderChunk5[i - 320]?).getD 0) else (if i < 448 then (rowOrderChunk6[i - 384]?).getD 0 else (if i < 512 then (rowOrderChunk7[i - 448]?).getD 0 else (rowOrderChunk8[i - 512]?).getD 0)))) else (if i < 832 then (if i < 704 then (if i < 640 then (rowOrderChunk9[i - 576]?).getD 0 else (rowOrderChunk10[i - 640]?).getD 0) else (if i < 768 then (rowOrderChunk11[i - 704]?).getD 0 else (rowOrderChunk12[i - 768]?).getD 0)) else (if i < 960 then (if i < 896 then (rowOrderChunk13[i - 832]?).getD 0 else (rowOrderChunk14[i - 896]?).getD 0) else (if i < 1024 then (rowOrderChunk15[i - 960]?).getD 0 else (if i < 1088 then (rowOrderChunk16[i - 1024]?).getD 0 else (rowOrderChunk17[i - 1088]?).getD 0)))))
private def rowInverseChunk0 : Array ℕ := #[0,570,292,294,296,298,300,302,594,635,636,571,9,352,353,424,425,496,497,595,728,729,280,364,18,576,368,370,372,374,600,650,651,282,365,577,27,428,429,500,501,601,734,735,284,436,356,440,36,582,444,446,606,665,666,286,437,358,441,583,45,504,505,607]
private def rowInverseChunk1 : Array ℕ := #[740,741,288,508,360,512,432,516,54,588,612,680,681,290,509,362,513,434,517,589,63,613,746,747,632,692,647,701,662,710,677,719,835,1036,1063,633,693,648,702,663,711,678,720,836,1037,1064,634,694,649,703,664,712,679,721,1034,1035,1065,1,773,293,295,297,299,301]
private def rowInverseChunk2 : Array ℕ := #[303,774,776,777,778,10,354,355,426,427,498,499,775,779,780,281,366,19,791,369,371,373,375,792,793,795,283,367,794,28,430,431,502,503,796,797,798,285,438,357,442,37,821,445,447,822,823,825,287,439,359,443,826,46,506,507,824,827,828,289,510,361,514,433]
private def rowInverseChunk3 : Array ℕ := #[518,55,841,842,843,844,291,511,363,515,435,519,846,64,847,848,845,783,781,800,799,830,829,850,849,855,856,1066,784,782,802,801,832,831,852,851,1038,1039,1067,786,785,803,804,833,834,853,854,1040,1041,1068,2,572,316,318,320,322,324,326,596,640,641,573,11,376]
private def rowInverseChunk4 : Array ℕ := #[377,448,449,520,521,597,730,731,304,388,20,578,392,394,396,398,602,655,656,306,389,579,29,452,453,524,525,603,736,737,308,460,380,464,38,584,468,470,608,670,671,310,461,382,465,585,47,528,529,609,742,743,312,532,384,536,456,540,56,590,614,685,686,314]
private def rowInverseChunk5 : Array ℕ := #[533,386,537,458,541,591,65,615,748,749,637,695,652,704,667,713,682,722,897,1028,1070,638,696,653,705,668,714,683,723,898,1029,1071,639,697,654,706,669,715,684,724,1026,1031,1072,3,787,317,319,321,323,325,327,788,885,886,887,12,378,379,450,451,522,523,888,889]
private def rowInverseChunk6 : Array ℕ := #[890,305,390,21,805,393,395,397,399,806,808,809,307,391,807,30,454,455,526,527,810,811,812,309,462,381,466,39,837,469,471,838,923,924,311,463,383,467,925,48,530,531,926,927,928,313,534,385,538,457,542,57,857,858,859,861,315,535,387,539,459,543,862,66]
private def rowInverseChunk7 : Array ℕ := #[863,860,864,891,893,813,814,932,930,865,866,935,936,1075,892,894,815,816,929,931,868,867,1030,1027,1069,896,895,818,817,934,933,870,869,1032,1033,1076,4,574,340,342,344,346,348,350,598,645,646,575,13,400,401,472,473,544,545,599,732,733,328,412,22,580,416,418]
private def rowInverseChunk8 : Array ℕ := #[420,422,604,660,661,330,413,581,31,476,477,548,549,605,738,739,332,484,404,488,40,586,492,494,610,675,676,334,485,406,489,587,49,552,553,611,744,745,336,556,408,560,480,564,58,592,616,690,691,338,557,410,561,482,565,593,67,617,750,751,642,698,657,707]
private def rowInverseChunk9 : Array ℕ := #[672,716,687,725,1044,950,1073,643,699,658,708,673,717,688,726,1046,949,1078,644,700,659,709,674,718,689,727,1048,1042,1080,5,789,341,343,345,347,349,351,790,899,900,901,14,402,403,474,475,546,547,902,903,904,329,414,23,819,417,419,421,423,820,911,912,331,415]
private def rowInverseChunk10 : Array ℕ := #[913,32,478,479,550,551,914,915,916,333,486,405,490,41,839,493,495,840,937,938,335,487,407,491,939,50,554,555,940,941,942,337,558,409,562,481,566,59,871,872,873,874,339,559,411,563,483,567,875,68,876,877,878,905,906,917,918,943,944,879,880,1045,952,1077]
private def rowInverseChunk11 : Array ℕ := #[907,908,922,920,945,946,881,882,1047,951,1062,910,909,919,921,948,947,884,883,1049,1043,1081,6,218,84,86,88,90,92,94,235,236,237,216,15,108,110,112,114,116,118,241,242,243,72,96,24,222,128,130,132,134,247,248,249,74,98,220,33,144,146,148,150,253]
private def rowInverseChunk12 : Array ℕ := #[254,255,76,100,120,136,42,226,156,158,259,260,261,78,102,122,138,224,51,164,166,265,266,267,80,104,124,140,152,160,60,230,271,272,273,82,106,126,142,154,162,228,69,277,278,279,232,238,244,250,256,262,268,274,768,998,1051,233,239,245,251,257,263,269]
private def rowInverseChunk13 : Array ℕ := #[275,1074,1079,1082,234,240,246,252,258,264,270,276,1055,1054,1056,7,219,85,87,89,91,93,95,618,758,759,217,16,109,111,113,115,117,119,619,989,990,73,97,25,223,129,131,133,135,622,762,763,75,99,221,34,145,147,149,151,623,999,1002,77,101,121,137,43]
private def rowInverseChunk14 : Array ℕ := #[227,157,159,626,766,767,79,103,123,139,225,52,165,167,627,1008,1009,81,105,125,141,153,161,61,1021,568,754,755,83,107,127,143,155,163,1015,70,630,1018,1019,620,621,624,625,628,629,569,631,770,1007,1050,756,986,760,984,764,982,752,1016,1083,1085,1086,757,987,761]
private def rowInverseChunk15 : Array ℕ := #[985,765,983,753,1017,1053,1057,1058,8,992,174,175,176,177,178,179,958,959,960,988,17,180,181,192,193,204,205,964,965,994,168,186,26,1000,188,189,190,191,966,967,968,169,187,996,35,194,195,206,207,972,973,1004,170,198,182,200,44,1010,202,203,974,976,975,171]
private def rowInverseChunk16 : Array ℕ := #[199,183,201,997,53,208,209,980,981,1011,172,210,184,212,196,214,62,231,955,956,957,173,211,185,213,197,215,229,71,772,1022,1025,961,991,969,1001,977,1012,769,1020,771,1006,1052,962,993,970,1003,978,1013,953,1023,1084,1087,1088,963,995,971,1005,979,1014,954,1024,1059,1060]
private def rowInverseChunk17 : Array ℕ := #[1061]

def rowInverse : Array ℕ := ((((rowInverseChunk0 ++ rowInverseChunk1) ++ (rowInverseChunk2 ++ rowInverseChunk3)) ++ ((rowInverseChunk4 ++ rowInverseChunk5) ++ (rowInverseChunk6 ++ (rowInverseChunk7 ++ rowInverseChunk8)))) ++ (((rowInverseChunk9 ++ rowInverseChunk10) ++ (rowInverseChunk11 ++ rowInverseChunk12)) ++ ((rowInverseChunk13 ++ rowInverseChunk14) ++ (rowInverseChunk15 ++ (rowInverseChunk16 ++ rowInverseChunk17)))))

private def rowInverseLookup (i : ℕ) : ℕ :=
  (if i < 576 then (if i < 256 then (if i < 128 then (if i < 64 then (rowInverseChunk0[i - 0]?).getD 0 else (rowInverseChunk1[i - 64]?).getD 0) else (if i < 192 then (rowInverseChunk2[i - 128]?).getD 0 else (rowInverseChunk3[i - 192]?).getD 0)) else (if i < 384 then (if i < 320 then (rowInverseChunk4[i - 256]?).getD 0 else (rowInverseChunk5[i - 320]?).getD 0) else (if i < 448 then (rowInverseChunk6[i - 384]?).getD 0 else (if i < 512 then (rowInverseChunk7[i - 448]?).getD 0 else (rowInverseChunk8[i - 512]?).getD 0)))) else (if i < 832 then (if i < 704 then (if i < 640 then (rowInverseChunk9[i - 576]?).getD 0 else (rowInverseChunk10[i - 640]?).getD 0) else (if i < 768 then (rowInverseChunk11[i - 704]?).getD 0 else (rowInverseChunk12[i - 768]?).getD 0)) else (if i < 960 then (if i < 896 then (rowInverseChunk13[i - 832]?).getD 0 else (rowInverseChunk14[i - 896]?).getD 0) else (if i < 1024 then (rowInverseChunk15[i - 960]?).getD 0 else (if i < 1088 then (rowInverseChunk16[i - 1024]?).getD 0 else (rowInverseChunk17[i - 1088]?).getD 0)))))

def X (t : Fin 38) (i : Fin 9) : ℤ := factors[t.val*31+i.val]?.getD 0
def Y (t : Fin 38) (j : Fin 11) : ℤ := factors[t.val*31+9+j.val]?.getD 0
def Z (t : Fin 38) (j : Fin 11) : ℤ := factors[t.val*31+20+j.val]?.getD 0

abbrev Row := Fin 9 × Fin 11 × Fin 11
abbrev Col := Fin 38 × (Fin 9 ⊕ (Fin 11 ⊕ Fin 11))
def rowCode : Row ≃ Fin 1089 :=
  ((Equiv.refl (Fin 9)).prodCongr finProdFinEquiv).trans finProdFinEquiv
def armCode : (Fin 9 ⊕ (Fin 11 ⊕ Fin 11)) ≃ Fin 31 :=
  ((Equiv.refl (Fin 9)).sumCongr finSumFinEquiv).trans finSumFinEquiv
def colCode : Col ≃ Fin 1178 :=
  ((Equiv.refl (Fin 38)).prodCongr armCode).trans finProdFinEquiv

def forward (i : Fin 1089) : Fin 1089 :=
  ⟨(rowOrderLookup i.val)%1089, Nat.mod_lt _ (by decide)⟩
def backward (i : Fin 1089) : Fin 1089 :=
  ⟨(rowInverseLookup i.val)%1089, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk0 : ∀ j : Fin 32, backward (forward (⟨0 + j.val, by omega⟩ : Fin 1089)) = (⟨0 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk1 : ∀ j : Fin 32, backward (forward (⟨32 + j.val, by omega⟩ : Fin 1089)) = (⟨32 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk2 : ∀ j : Fin 32, backward (forward (⟨64 + j.val, by omega⟩ : Fin 1089)) = (⟨64 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk3 : ∀ j : Fin 32, backward (forward (⟨96 + j.val, by omega⟩ : Fin 1089)) = (⟨96 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk4 : ∀ j : Fin 32, backward (forward (⟨128 + j.val, by omega⟩ : Fin 1089)) = (⟨128 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk5 : ∀ j : Fin 32, backward (forward (⟨160 + j.val, by omega⟩ : Fin 1089)) = (⟨160 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk6 : ∀ j : Fin 32, backward (forward (⟨192 + j.val, by omega⟩ : Fin 1089)) = (⟨192 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk7 : ∀ j : Fin 32, backward (forward (⟨224 + j.val, by omega⟩ : Fin 1089)) = (⟨224 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk8 : ∀ j : Fin 32, backward (forward (⟨256 + j.val, by omega⟩ : Fin 1089)) = (⟨256 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk9 : ∀ j : Fin 32, backward (forward (⟨288 + j.val, by omega⟩ : Fin 1089)) = (⟨288 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk10 : ∀ j : Fin 32, backward (forward (⟨320 + j.val, by omega⟩ : Fin 1089)) = (⟨320 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk11 : ∀ j : Fin 32, backward (forward (⟨352 + j.val, by omega⟩ : Fin 1089)) = (⟨352 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk12 : ∀ j : Fin 32, backward (forward (⟨384 + j.val, by omega⟩ : Fin 1089)) = (⟨384 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk13 : ∀ j : Fin 32, backward (forward (⟨416 + j.val, by omega⟩ : Fin 1089)) = (⟨416 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk14 : ∀ j : Fin 32, backward (forward (⟨448 + j.val, by omega⟩ : Fin 1089)) = (⟨448 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk15 : ∀ j : Fin 32, backward (forward (⟨480 + j.val, by omega⟩ : Fin 1089)) = (⟨480 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk16 : ∀ j : Fin 32, backward (forward (⟨512 + j.val, by omega⟩ : Fin 1089)) = (⟨512 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk17 : ∀ j : Fin 32, backward (forward (⟨544 + j.val, by omega⟩ : Fin 1089)) = (⟨544 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk18 : ∀ j : Fin 32, backward (forward (⟨576 + j.val, by omega⟩ : Fin 1089)) = (⟨576 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk19 : ∀ j : Fin 32, backward (forward (⟨608 + j.val, by omega⟩ : Fin 1089)) = (⟨608 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk20 : ∀ j : Fin 32, backward (forward (⟨640 + j.val, by omega⟩ : Fin 1089)) = (⟨640 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk21 : ∀ j : Fin 32, backward (forward (⟨672 + j.val, by omega⟩ : Fin 1089)) = (⟨672 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk22 : ∀ j : Fin 32, backward (forward (⟨704 + j.val, by omega⟩ : Fin 1089)) = (⟨704 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk23 : ∀ j : Fin 32, backward (forward (⟨736 + j.val, by omega⟩ : Fin 1089)) = (⟨736 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk24 : ∀ j : Fin 32, backward (forward (⟨768 + j.val, by omega⟩ : Fin 1089)) = (⟨768 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk25 : ∀ j : Fin 32, backward (forward (⟨800 + j.val, by omega⟩ : Fin 1089)) = (⟨800 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk26 : ∀ j : Fin 32, backward (forward (⟨832 + j.val, by omega⟩ : Fin 1089)) = (⟨832 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk27 : ∀ j : Fin 32, backward (forward (⟨864 + j.val, by omega⟩ : Fin 1089)) = (⟨864 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk28 : ∀ j : Fin 32, backward (forward (⟨896 + j.val, by omega⟩ : Fin 1089)) = (⟨896 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk29 : ∀ j : Fin 32, backward (forward (⟨928 + j.val, by omega⟩ : Fin 1089)) = (⟨928 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk30 : ∀ j : Fin 32, backward (forward (⟨960 + j.val, by omega⟩ : Fin 1089)) = (⟨960 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk31 : ∀ j : Fin 32, backward (forward (⟨992 + j.val, by omega⟩ : Fin 1089)) = (⟨992 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk32 : ∀ j : Fin 32, backward (forward (⟨1024 + j.val, by omega⟩ : Fin 1089)) = (⟨1024 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk33 : ∀ j : Fin 32, backward (forward (⟨1056 + j.val, by omega⟩ : Fin 1089)) = (⟨1056 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leftInvChunk34 : ∀ j : Fin 1, backward (forward (⟨1088 + j.val, by omega⟩ : Fin 1089)) = (⟨1088 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leftInv : ∀ i : Fin 1089, backward (forward i)=i := by
  intro i
  by_cases h544 : i.val < 544
  · by_cases h256 : i.val < 256
    · by_cases h128 : i.val < 128
      · by_cases h64 : i.val < 64
        · by_cases h32 : i.val < 32
          · let j : Fin 32 := ⟨i.val - 0, by omega⟩
            have hj : (⟨0 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk0 j
          · let j : Fin 32 := ⟨i.val - 32, by omega⟩
            have hj : (⟨32 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk1 j
        · by_cases h96 : i.val < 96
          · let j : Fin 32 := ⟨i.val - 64, by omega⟩
            have hj : (⟨64 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk2 j
          · let j : Fin 32 := ⟨i.val - 96, by omega⟩
            have hj : (⟨96 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk3 j
      · by_cases h192 : i.val < 192
        · by_cases h160 : i.val < 160
          · let j : Fin 32 := ⟨i.val - 128, by omega⟩
            have hj : (⟨128 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk4 j
          · let j : Fin 32 := ⟨i.val - 160, by omega⟩
            have hj : (⟨160 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk5 j
        · by_cases h224 : i.val < 224
          · let j : Fin 32 := ⟨i.val - 192, by omega⟩
            have hj : (⟨192 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk6 j
          · let j : Fin 32 := ⟨i.val - 224, by omega⟩
            have hj : (⟨224 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk7 j
    · by_cases h384 : i.val < 384
      · by_cases h320 : i.val < 320
        · by_cases h288 : i.val < 288
          · let j : Fin 32 := ⟨i.val - 256, by omega⟩
            have hj : (⟨256 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk8 j
          · let j : Fin 32 := ⟨i.val - 288, by omega⟩
            have hj : (⟨288 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk9 j
        · by_cases h352 : i.val < 352
          · let j : Fin 32 := ⟨i.val - 320, by omega⟩
            have hj : (⟨320 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk10 j
          · let j : Fin 32 := ⟨i.val - 352, by omega⟩
            have hj : (⟨352 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk11 j
      · by_cases h448 : i.val < 448
        · by_cases h416 : i.val < 416
          · let j : Fin 32 := ⟨i.val - 384, by omega⟩
            have hj : (⟨384 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk12 j
          · let j : Fin 32 := ⟨i.val - 416, by omega⟩
            have hj : (⟨416 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk13 j
        · by_cases h480 : i.val < 480
          · let j : Fin 32 := ⟨i.val - 448, by omega⟩
            have hj : (⟨448 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk14 j
          · by_cases h512 : i.val < 512
            · let j : Fin 32 := ⟨i.val - 480, by omega⟩
              have hj : (⟨480 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using leftInvChunk15 j
            · let j : Fin 32 := ⟨i.val - 512, by omega⟩
              have hj : (⟨512 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using leftInvChunk16 j
  · by_cases h832 : i.val < 832
    · by_cases h672 : i.val < 672
      · by_cases h608 : i.val < 608
        · by_cases h576 : i.val < 576
          · let j : Fin 32 := ⟨i.val - 544, by omega⟩
            have hj : (⟨544 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk17 j
          · let j : Fin 32 := ⟨i.val - 576, by omega⟩
            have hj : (⟨576 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk18 j
        · by_cases h640 : i.val < 640
          · let j : Fin 32 := ⟨i.val - 608, by omega⟩
            have hj : (⟨608 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk19 j
          · let j : Fin 32 := ⟨i.val - 640, by omega⟩
            have hj : (⟨640 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk20 j
      · by_cases h736 : i.val < 736
        · by_cases h704 : i.val < 704
          · let j : Fin 32 := ⟨i.val - 672, by omega⟩
            have hj : (⟨672 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk21 j
          · let j : Fin 32 := ⟨i.val - 704, by omega⟩
            have hj : (⟨704 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk22 j
        · by_cases h768 : i.val < 768
          · let j : Fin 32 := ⟨i.val - 736, by omega⟩
            have hj : (⟨736 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk23 j
          · by_cases h800 : i.val < 800
            · let j : Fin 32 := ⟨i.val - 768, by omega⟩
              have hj : (⟨768 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using leftInvChunk24 j
            · let j : Fin 32 := ⟨i.val - 800, by omega⟩
              have hj : (⟨800 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using leftInvChunk25 j
    · by_cases h960 : i.val < 960
      · by_cases h896 : i.val < 896
        · by_cases h864 : i.val < 864
          · let j : Fin 32 := ⟨i.val - 832, by omega⟩
            have hj : (⟨832 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk26 j
          · let j : Fin 32 := ⟨i.val - 864, by omega⟩
            have hj : (⟨864 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk27 j
        · by_cases h928 : i.val < 928
          · let j : Fin 32 := ⟨i.val - 896, by omega⟩
            have hj : (⟨896 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk28 j
          · let j : Fin 32 := ⟨i.val - 928, by omega⟩
            have hj : (⟨928 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk29 j
      · by_cases h1024 : i.val < 1024
        · by_cases h992 : i.val < 992
          · let j : Fin 32 := ⟨i.val - 960, by omega⟩
            have hj : (⟨960 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk30 j
          · let j : Fin 32 := ⟨i.val - 992, by omega⟩
            have hj : (⟨992 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk31 j
        · by_cases h1056 : i.val < 1056
          · let j : Fin 32 := ⟨i.val - 1024, by omega⟩
            have hj : (⟨1024 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using leftInvChunk32 j
          · by_cases h1088 : i.val < 1088
            · let j : Fin 32 := ⟨i.val - 1056, by omega⟩
              have hj : (⟨1056 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using leftInvChunk33 j
            · let j : Fin 1 := ⟨i.val - 1088, by omega⟩
              have hj : (⟨1088 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using leftInvChunk34 j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk0 : ∀ j : Fin 32, forward (backward (⟨0 + j.val, by omega⟩ : Fin 1089)) = (⟨0 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk1 : ∀ j : Fin 32, forward (backward (⟨32 + j.val, by omega⟩ : Fin 1089)) = (⟨32 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk2 : ∀ j : Fin 32, forward (backward (⟨64 + j.val, by omega⟩ : Fin 1089)) = (⟨64 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk3 : ∀ j : Fin 32, forward (backward (⟨96 + j.val, by omega⟩ : Fin 1089)) = (⟨96 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk4 : ∀ j : Fin 32, forward (backward (⟨128 + j.val, by omega⟩ : Fin 1089)) = (⟨128 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk5 : ∀ j : Fin 32, forward (backward (⟨160 + j.val, by omega⟩ : Fin 1089)) = (⟨160 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk6 : ∀ j : Fin 32, forward (backward (⟨192 + j.val, by omega⟩ : Fin 1089)) = (⟨192 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk7 : ∀ j : Fin 32, forward (backward (⟨224 + j.val, by omega⟩ : Fin 1089)) = (⟨224 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk8 : ∀ j : Fin 32, forward (backward (⟨256 + j.val, by omega⟩ : Fin 1089)) = (⟨256 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk9 : ∀ j : Fin 32, forward (backward (⟨288 + j.val, by omega⟩ : Fin 1089)) = (⟨288 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk10 : ∀ j : Fin 32, forward (backward (⟨320 + j.val, by omega⟩ : Fin 1089)) = (⟨320 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk11 : ∀ j : Fin 32, forward (backward (⟨352 + j.val, by omega⟩ : Fin 1089)) = (⟨352 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk12 : ∀ j : Fin 32, forward (backward (⟨384 + j.val, by omega⟩ : Fin 1089)) = (⟨384 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk13 : ∀ j : Fin 32, forward (backward (⟨416 + j.val, by omega⟩ : Fin 1089)) = (⟨416 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk14 : ∀ j : Fin 32, forward (backward (⟨448 + j.val, by omega⟩ : Fin 1089)) = (⟨448 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk15 : ∀ j : Fin 32, forward (backward (⟨480 + j.val, by omega⟩ : Fin 1089)) = (⟨480 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk16 : ∀ j : Fin 32, forward (backward (⟨512 + j.val, by omega⟩ : Fin 1089)) = (⟨512 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk17 : ∀ j : Fin 32, forward (backward (⟨544 + j.val, by omega⟩ : Fin 1089)) = (⟨544 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk18 : ∀ j : Fin 32, forward (backward (⟨576 + j.val, by omega⟩ : Fin 1089)) = (⟨576 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk19 : ∀ j : Fin 32, forward (backward (⟨608 + j.val, by omega⟩ : Fin 1089)) = (⟨608 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk20 : ∀ j : Fin 32, forward (backward (⟨640 + j.val, by omega⟩ : Fin 1089)) = (⟨640 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk21 : ∀ j : Fin 32, forward (backward (⟨672 + j.val, by omega⟩ : Fin 1089)) = (⟨672 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk22 : ∀ j : Fin 32, forward (backward (⟨704 + j.val, by omega⟩ : Fin 1089)) = (⟨704 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk23 : ∀ j : Fin 32, forward (backward (⟨736 + j.val, by omega⟩ : Fin 1089)) = (⟨736 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk24 : ∀ j : Fin 32, forward (backward (⟨768 + j.val, by omega⟩ : Fin 1089)) = (⟨768 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk25 : ∀ j : Fin 32, forward (backward (⟨800 + j.val, by omega⟩ : Fin 1089)) = (⟨800 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk26 : ∀ j : Fin 32, forward (backward (⟨832 + j.val, by omega⟩ : Fin 1089)) = (⟨832 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk27 : ∀ j : Fin 32, forward (backward (⟨864 + j.val, by omega⟩ : Fin 1089)) = (⟨864 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk28 : ∀ j : Fin 32, forward (backward (⟨896 + j.val, by omega⟩ : Fin 1089)) = (⟨896 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk29 : ∀ j : Fin 32, forward (backward (⟨928 + j.val, by omega⟩ : Fin 1089)) = (⟨928 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk30 : ∀ j : Fin 32, forward (backward (⟨960 + j.val, by omega⟩ : Fin 1089)) = (⟨960 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk31 : ∀ j : Fin 32, forward (backward (⟨992 + j.val, by omega⟩ : Fin 1089)) = (⟨992 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk32 : ∀ j : Fin 32, forward (backward (⟨1024 + j.val, by omega⟩ : Fin 1089)) = (⟨1024 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk33 : ∀ j : Fin 32, forward (backward (⟨1056 + j.val, by omega⟩ : Fin 1089)) = (⟨1056 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightInvChunk34 : ∀ j : Fin 1, forward (backward (⟨1088 + j.val, by omega⟩ : Fin 1089)) = (⟨1088 + j.val, by omega⟩ : Fin 1089) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rightInv : ∀ i : Fin 1089, forward (backward i)=i := by
  intro i
  by_cases h544 : i.val < 544
  · by_cases h256 : i.val < 256
    · by_cases h128 : i.val < 128
      · by_cases h64 : i.val < 64
        · by_cases h32 : i.val < 32
          · let j : Fin 32 := ⟨i.val - 0, by omega⟩
            have hj : (⟨0 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk0 j
          · let j : Fin 32 := ⟨i.val - 32, by omega⟩
            have hj : (⟨32 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk1 j
        · by_cases h96 : i.val < 96
          · let j : Fin 32 := ⟨i.val - 64, by omega⟩
            have hj : (⟨64 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk2 j
          · let j : Fin 32 := ⟨i.val - 96, by omega⟩
            have hj : (⟨96 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk3 j
      · by_cases h192 : i.val < 192
        · by_cases h160 : i.val < 160
          · let j : Fin 32 := ⟨i.val - 128, by omega⟩
            have hj : (⟨128 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk4 j
          · let j : Fin 32 := ⟨i.val - 160, by omega⟩
            have hj : (⟨160 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk5 j
        · by_cases h224 : i.val < 224
          · let j : Fin 32 := ⟨i.val - 192, by omega⟩
            have hj : (⟨192 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk6 j
          · let j : Fin 32 := ⟨i.val - 224, by omega⟩
            have hj : (⟨224 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk7 j
    · by_cases h384 : i.val < 384
      · by_cases h320 : i.val < 320
        · by_cases h288 : i.val < 288
          · let j : Fin 32 := ⟨i.val - 256, by omega⟩
            have hj : (⟨256 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk8 j
          · let j : Fin 32 := ⟨i.val - 288, by omega⟩
            have hj : (⟨288 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk9 j
        · by_cases h352 : i.val < 352
          · let j : Fin 32 := ⟨i.val - 320, by omega⟩
            have hj : (⟨320 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk10 j
          · let j : Fin 32 := ⟨i.val - 352, by omega⟩
            have hj : (⟨352 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk11 j
      · by_cases h448 : i.val < 448
        · by_cases h416 : i.val < 416
          · let j : Fin 32 := ⟨i.val - 384, by omega⟩
            have hj : (⟨384 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk12 j
          · let j : Fin 32 := ⟨i.val - 416, by omega⟩
            have hj : (⟨416 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk13 j
        · by_cases h480 : i.val < 480
          · let j : Fin 32 := ⟨i.val - 448, by omega⟩
            have hj : (⟨448 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk14 j
          · by_cases h512 : i.val < 512
            · let j : Fin 32 := ⟨i.val - 480, by omega⟩
              have hj : (⟨480 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using rightInvChunk15 j
            · let j : Fin 32 := ⟨i.val - 512, by omega⟩
              have hj : (⟨512 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using rightInvChunk16 j
  · by_cases h832 : i.val < 832
    · by_cases h672 : i.val < 672
      · by_cases h608 : i.val < 608
        · by_cases h576 : i.val < 576
          · let j : Fin 32 := ⟨i.val - 544, by omega⟩
            have hj : (⟨544 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk17 j
          · let j : Fin 32 := ⟨i.val - 576, by omega⟩
            have hj : (⟨576 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk18 j
        · by_cases h640 : i.val < 640
          · let j : Fin 32 := ⟨i.val - 608, by omega⟩
            have hj : (⟨608 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk19 j
          · let j : Fin 32 := ⟨i.val - 640, by omega⟩
            have hj : (⟨640 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk20 j
      · by_cases h736 : i.val < 736
        · by_cases h704 : i.val < 704
          · let j : Fin 32 := ⟨i.val - 672, by omega⟩
            have hj : (⟨672 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk21 j
          · let j : Fin 32 := ⟨i.val - 704, by omega⟩
            have hj : (⟨704 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk22 j
        · by_cases h768 : i.val < 768
          · let j : Fin 32 := ⟨i.val - 736, by omega⟩
            have hj : (⟨736 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk23 j
          · by_cases h800 : i.val < 800
            · let j : Fin 32 := ⟨i.val - 768, by omega⟩
              have hj : (⟨768 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using rightInvChunk24 j
            · let j : Fin 32 := ⟨i.val - 800, by omega⟩
              have hj : (⟨800 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using rightInvChunk25 j
    · by_cases h960 : i.val < 960
      · by_cases h896 : i.val < 896
        · by_cases h864 : i.val < 864
          · let j : Fin 32 := ⟨i.val - 832, by omega⟩
            have hj : (⟨832 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk26 j
          · let j : Fin 32 := ⟨i.val - 864, by omega⟩
            have hj : (⟨864 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk27 j
        · by_cases h928 : i.val < 928
          · let j : Fin 32 := ⟨i.val - 896, by omega⟩
            have hj : (⟨896 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk28 j
          · let j : Fin 32 := ⟨i.val - 928, by omega⟩
            have hj : (⟨928 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk29 j
      · by_cases h1024 : i.val < 1024
        · by_cases h992 : i.val < 992
          · let j : Fin 32 := ⟨i.val - 960, by omega⟩
            have hj : (⟨960 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk30 j
          · let j : Fin 32 := ⟨i.val - 992, by omega⟩
            have hj : (⟨992 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk31 j
        · by_cases h1056 : i.val < 1056
          · let j : Fin 32 := ⟨i.val - 1024, by omega⟩
            have hj : (⟨1024 + j.val, by omega⟩ : Fin 1089) = i := by
              apply Fin.ext
              dsimp [j]
              omega
            simpa only [hj] using rightInvChunk32 j
          · by_cases h1088 : i.val < 1088
            · let j : Fin 32 := ⟨i.val - 1056, by omega⟩
              have hj : (⟨1056 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using rightInvChunk33 j
            · let j : Fin 1 := ⟨i.val - 1088, by omega⟩
              have hj : (⟨1088 + j.val, by omega⟩ : Fin 1089) = i := by
                apply Fin.ext
                dsimp [j]
                omega
              simpa only [hj] using rightInvChunk34 j

def rowPerm : Fin 1089 ≃ Fin 1089 :=
  ⟨forward, backward, leftInv, rightInv⟩
def rowAt : Fin 1089 ≃ Row := rowPerm.trans rowCode.symm
def colAt (j : Fin 1089) : Col :=
  colCode.symm ⟨(selected[j.val]?.getD 0)%1178, Nat.mod_lt _ (by decide)⟩

def entry (q : Row) (c : Col) : ℤ :=
  match c with
  | (t,.inl i) => if i=q.1 then Y t q.2.1*Z t q.2.2 else 0
  | (t,.inr (.inl j)) => if j=q.2.1 then X t q.1*Z t q.2.2 else 0
  | (t,.inr (.inr k)) => if k=q.2.2 then X t q.1*Y t q.2.1 else 0

def minor : Matrix (Fin 1089) (Fin 1089) ℤ :=
  fun i j => entry (rowAt i) (colAt j)

theorem entry_eq (q : Row) (c : Col) :
    tangent (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ))
      (fun t k => (Z t k : ℂ)) q c = (entry q c : ℂ) := by
  rcases c with ⟨t,i|j|k⟩
  · by_cases h : i=q.1 <;> simp [tangent,entry,h,Int.cast_mul]
  · by_cases h : j=q.2.1 <;> simp [tangent,entry,h,Int.cast_mul]
  · by_cases h : k=q.2.2 <;> simp [tangent,entry,h,Int.cast_mul]
end ResearchVerification.Friedland.SquareH2.OddLiteral911
