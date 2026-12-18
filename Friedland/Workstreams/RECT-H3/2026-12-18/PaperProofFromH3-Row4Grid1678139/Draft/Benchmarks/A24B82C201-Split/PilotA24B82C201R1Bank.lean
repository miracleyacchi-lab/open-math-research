import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split186.Pilot24_82_201_R1

def spec (i : Fin 25) : BankSpec :=
  match i.val with
  | 0 => ⟨1242,0,54,28,[28],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 1 => ⟨1242,0,54,28,[29,28],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 2 => ⟨1242,0,54,28,[30,28,29],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 3 => ⟨1242,0,54,28,[31,28,29,30],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 4 => ⟨1242,0,54,28,[32,28,29,30,31],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 5 => ⟨1242,0,54,28,[33,28,29,30,31,32],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 6 => ⟨1242,0,54,28,[34,28,29,30,31,32,33],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 7 => ⟨1242,0,54,28,[35,28,29,30,31,32,33,34],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 8 => ⟨1242,0,54,28,[36,28,29,30,31,32,33,34,35],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 9 => ⟨1242,0,54,28,[37,28,29,30,31,32,33,34,35,36],[9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 10 => ⟨1242,0,54,28,[38,28,29,30,31,32,33,34,35,36,37],[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 11 => ⟨1242,0,54,28,[39,28,29,30,31,32,33,34,35,36,37,38],[11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 12 => ⟨1242,0,54,28,[40,28,29,30,31,32,33,34,35,36,37,38,39],[12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 13 => ⟨1242,0,54,28,[41,28,29,30,31,32,33,34,35,36,37,38,39,40],[13,14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 14 => ⟨1242,0,54,28,[42,28,29,30,31,32,33,34,35,36,37,38,39,40,41],[14,15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 15 => ⟨1242,0,54,28,[43,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42],[15,16,17,18,19,20,21,22,23,24,25,26],[],[]⟩
  | 16 => ⟨1242,0,54,28,[48,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],[20,21,22,23,24,25,26],[108,109,110,111],[]⟩
  | 17 => ⟨1188,1242,54,28,[45],[17,18,19,20,21,22,23,24,25,26],[332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348],[]⟩
  | 18 => ⟨1188,1242,54,28,[46,45],[18,19,20,21,22,23,24,25,26],[349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365],[]⟩
  | 19 => ⟨1188,1242,54,28,[47,45,46],[19,20,21,22,23,24,25,26],[366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382],[]⟩
  | 20 => ⟨1188,1242,54,28,[48,45,46,47],[20,21,22,23,24,25,26],[383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399],[]⟩
  | 21 => ⟨1188,1242,54,28,[50,45,46,47,48],[22,23,24,25,26],[580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597],[]⟩
  | 22 => ⟨1188,1242,54,28,[51,45,46,47,48,50],[23,24,25,26],[598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615],[]⟩
  | 23 => ⟨1188,1242,54,28,[52,45,46,47,48,50,51],[24,25,26],[616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633],[]⟩
  | 24 => ⟨1188,1242,54,28,[53,45,46,47,48,50,51,52],[25,26],[634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 25) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 1 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 2 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 3 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 4 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 5 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 6 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 7 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 8 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 9 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 10 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 11 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 12 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 13 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 14 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 15 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 16 => [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3]
  | 17 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 18 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 19 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 20 => [17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 21 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 22 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 23 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 24 => [18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | _ => []

def rawRow (i : Fin 93) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 1 => [some 1243,some 1242,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 2 => [some 1244,some 1242,some 1243,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 3 => [some 1245,some 1242,some 1243,some 1244,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 4 => [some 1246,some 1242,some 1243,some 1244,some 1245,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 5 => [some 1247,some 1242,some 1243,some 1244,some 1245,some 1246,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 6 => [some 1248,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 7 => [some 1249,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 8 => [some 1250,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 9 => [some 1251,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 10 => [some 1252,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 11 => [some 1253,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 12 => [some 1254,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 13 => [some 1255,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 14 => [some 1256,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 15 => [some 1257,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269]
  | 16 => [some 1270,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 1271,some 1270,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 1272,some 1270,some 1271,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 1273,some 1270,some 1271,some 1272,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 1274,some 1270,some 1271,some 1272,some 1273,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 1275,some 1270,some 1271,some 1272,some 1273,some 1274,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 1276,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 1277,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 1278,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 1279,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 26 => [some 1280,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 27 => [some 1281,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 28 => [some 1282,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 29 => [some 1283,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 30 => [some 1284,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 31 => [some 1285,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,none,none,none,none,none,none,none,none,none,none,none,none]
  | 32 => [some 108,some 109,some 110,some 111,some 1290,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,none,none,none,none,none,none,none]
  | 33 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 1291,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1290]
  | 34 => [some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 1292,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1290]
  | 35 => [some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 1293,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1290]
  | 36 => [some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 1294,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1290]
  | 37 => [some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 1295,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1290]
  | 38 => [some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 1296,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1290]
  | 39 => [some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 1258,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1217]
  | 40 => [some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 1259,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1218]
  | 41 => [some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 1260,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1219]
  | 42 => [some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 1261,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1220]
  | 43 => [some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 1262,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1221]
  | 44 => [some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 1263,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1222]
  | 45 => [some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 1264,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1223]
  | 46 => [some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 1265,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1224]
  | 47 => [some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 1266,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1225]
  | 48 => [some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 1267,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1226]
  | 49 => [some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 1268,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1227]
  | 50 => [some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 1269,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1228]
  | 51 => [some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 1286,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1229]
  | 52 => [some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 1287,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1230]
  | 53 => [some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 1288,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1231]
  | 54 => [some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 1289,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1281,some 1282,some 1283,some 1284,some 1285,some 1232]
  | 55 => [some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 1233,none,none,none,none,none,none,none,none,none,none]
  | 56 => [some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 1234,some 1233,none,none,none,none,none,none,none,none,none]
  | 57 => [some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 1235,some 1233,some 1234,none,none,none,none,none,none,none,none]
  | 58 => [some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 1236,some 1233,some 1234,some 1235,none,none,none,none,none,none,none]
  | 59 => [some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 1206,some 1207,some 1208,some 1209,some 1210,some 1211,some 1212,some 1213,some 1214,some 1215]
  | 60 => [some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 1207,some 1206,some 1208,some 1209,some 1210,some 1211,some 1212,some 1213,some 1214,some 1215]
  | 61 => [some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 1208,some 1206,some 1207,some 1209,some 1210,some 1211,some 1212,some 1213,some 1214,some 1215]
  | 62 => [some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 1209,some 1206,some 1207,some 1208,some 1210,some 1211,some 1212,some 1213,some 1214,some 1215]
  | 63 => [some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 1210,some 1206,some 1207,some 1208,some 1209,some 1211,some 1212,some 1213,some 1214,some 1215]
  | 64 => [some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 1211,some 1206,some 1207,some 1208,some 1209,some 1210,some 1212,some 1213,some 1214,some 1215]
  | 65 => [some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 1212,some 1206,some 1207,some 1208,some 1209,some 1210,some 1211,some 1213,some 1214,some 1215]
  | 66 => [some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 1213,some 1206,some 1207,some 1208,some 1209,some 1210,some 1211,some 1212,some 1214,some 1215]
  | 67 => [some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 1214,some 1206,some 1207,some 1208,some 1209,some 1210,some 1211,some 1212,some 1213,some 1215]
  | 68 => [some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 1215,some 1206,some 1207,some 1208,some 1209,some 1210,some 1211,some 1212,some 1213,some 1214]
  | 69 => [some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 1238,some 1233,some 1234,some 1235,some 1236,none,none,none,none,none]
  | 70 => [some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 1239,some 1233,some 1234,some 1235,some 1236,some 1238,none,none,none,none]
  | 71 => [some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 1240,some 1233,some 1234,some 1235,some 1236,some 1238,some 1239,none,none,none]
  | 72 => [some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 1241,some 1233,some 1234,some 1235,some 1236,some 1238,some 1239,some 1240,none,none]
  | 73 => [some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 1237,some 1233,some 1234,some 1235,some 1236]
  | 74 => [some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 1188]
  | 75 => [some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 1189]
  | 76 => [some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 1190]
  | 77 => [some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 1191]
  | 78 => [some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 798,some 799,some 800,some 801,some 802,some 803,some 804,some 805,some 806,some 807,some 808,some 809,some 1192]
  | 79 => [some 810,some 811,some 812,some 813,some 814,some 815,some 816,some 817,some 818,some 819,some 820,some 821,some 822,some 823,some 824,some 825,some 826,some 827,some 828,some 829,some 830,some 831,some 832,some 833,some 834,some 835,some 836,some 1193]
  | 80 => [some 837,some 838,some 839,some 840,some 841,some 842,some 843,some 844,some 845,some 846,some 847,some 848,some 849,some 850,some 851,some 852,some 853,some 854,some 855,some 856,some 857,some 858,some 859,some 860,some 861,some 862,some 863,some 1194]
  | 81 => [some 864,some 865,some 866,some 867,some 868,some 869,some 870,some 871,some 872,some 873,some 874,some 875,some 876,some 877,some 878,some 879,some 880,some 881,some 882,some 883,some 884,some 885,some 886,some 887,some 888,some 889,some 890,some 1195]
  | 82 => [some 891,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 905,some 906,some 907,some 908,some 909,some 910,some 911,some 912,some 913,some 914,some 915,some 916,some 917,some 1196]
  | 83 => [some 918,some 919,some 920,some 921,some 922,some 923,some 924,some 925,some 926,some 927,some 928,some 929,some 930,some 931,some 932,some 933,some 934,some 935,some 936,some 937,some 938,some 939,some 940,some 941,some 942,some 943,some 944,some 1197]
  | 84 => [some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967,some 968,some 969,some 970,some 971,some 1198]
  | 85 => [some 972,some 973,some 974,some 975,some 976,some 977,some 978,some 979,some 980,some 981,some 982,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 1199]
  | 86 => [some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006,some 1007,some 1008,some 1009,some 1010,some 1011,some 1012,some 1013,some 1014,some 1015,some 1016,some 1017,some 1018,some 1019,some 1020,some 1021,some 1022,some 1023,some 1024,some 1025,some 1200]
  | 87 => [some 1026,some 1027,some 1028,some 1029,some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 1042,some 1043,some 1044,some 1045,some 1046,some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1201]
  | 88 => [some 1053,some 1054,some 1055,some 1056,some 1057,some 1058,some 1059,some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1202]
  | 89 => [some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 1088,some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 1103,some 1104,some 1105,some 1106,some 1203]
  | 90 => [some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 1133,some 1204]
  | 91 => [some 1134,some 1135,some 1136,some 1137,some 1138,some 1139,some 1140,some 1141,some 1142,some 1143,some 1144,some 1145,some 1146,some 1147,some 1148,some 1149,some 1150,some 1151,some 1152,some 1153,some 1154,some 1155,some 1156,some 1157,some 1158,some 1159,some 1160,some 1205]
  | 92 => [some 1161,some 1162,some 1163,some 1164,some 1165,some 1166,some 1167,some 1168,some 1169,some 1170,some 1171,some 1172,some 1173,some 1174,some 1175,some 1176,some 1177,some 1178,some 1179,some 1180,some 1181,some 1182,some 1183,some 1184,some 1185,some 1186,some 1187,some 1216]
  | _ => []

def donorMass (i : Fin 25) : ℕ := (#[55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,54,54,54,54,54,54,54,54] : Array ℕ)[i.val]!
def successorMass (i : Fin 25) : ℕ := (#[54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,55,55,55,55,55,55,55,55] : Array ℕ)[i.val]!
def owner (i : Fin 25) : ℕ := (#[23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,22,22,22,22,22,22,22,22] : Array ℕ)[i.val]!
def offset (i : Fin 25) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,17,18,19,20,22,23,24,25] : Array ℕ)[i.val]!
def seat (i : Fin 25) : ℕ := (#[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,55,56,57,58,69,70,71,72] : Array ℕ)[i.val]!

def rawTag (i : Fin 25) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 93,Nat.mod_lt _ (by decide : 0 < 93)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 25) : BankOK 1297 82 (donorMass i) (successorMass i) 54
    (donorMass i-(82-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 25) : (receipt i).length=28 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 25) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 25) : (receipt i).all (fun j => j<28)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 25) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot24_82_201_R1

