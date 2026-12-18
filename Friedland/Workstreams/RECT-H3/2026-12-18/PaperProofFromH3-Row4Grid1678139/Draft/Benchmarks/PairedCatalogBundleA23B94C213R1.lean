import PairedInputA23B94C213
import PairedInputA23B94C213Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA23B94C213.R1
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 91) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 122,some 123,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371,some 1325]
  | 1 => [some 124,some 125,some 1343,some 1342,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371,some 1326]
  | 2 => [some 126,some 127,some 1344,some 1342,some 1343,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371,some 1327]
  | 3 => [some 128,some 129,some 1345,some 1342,some 1343,some 1344,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371,some 1328]
  | 4 => [some 130,some 131,some 1346,some 1342,some 1343,some 1344,some 1345,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371,some 1329]
  | 5 => [some 132,some 133,some 1347,some 1342,some 1343,some 1344,some 1345,some 1346,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371,some 1330]
  | 6 => [some 134,some 135,some 1348,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371,some 1331]
  | 7 => [some 136,some 137,some 138,some 1349,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 8 => [some 139,some 140,some 141,some 1350,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 9 => [some 142,some 143,some 144,some 1351,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 10 => [some 145,some 146,some 147,some 1352,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 11 => [some 148,some 149,some 150,some 1353,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 12 => [some 151,some 152,some 153,some 1354,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 13 => [some 154,some 155,some 156,some 1355,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1356,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 14 => [some 157,some 158,some 159,some 1356,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1357,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 15 => [some 160,some 161,some 162,some 1357,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1358,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 16 => [some 163,some 164,some 165,some 1358,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1359,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 17 => [some 166,some 167,some 168,some 1359,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1360,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 18 => [some 169,some 170,some 171,some 1360,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1361,some 1362,some 1363,some 1364,some 1365,some 1366,some 1367,some 1368,some 1369,some 1370,some 1371]
  | 19 => [some 172,some 173,some 174,some 1375,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 175,some 176,some 177,some 1376,some 1375,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 178,some 179,some 180,some 1377,some 1375,some 1376,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 181,some 182,some 183,some 1378,some 1375,some 1376,some 1377,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 184,some 185,some 186,some 1379,some 1375,some 1376,some 1377,some 1378,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 187,some 188,some 189,some 1380,some 1375,some 1376,some 1377,some 1378,some 1379,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 190,some 191,some 192,some 1381,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 26 => [some 193,some 194,some 195,some 1382,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 27 => [some 196,some 197,some 198,some 1383,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 28 => [some 199,some 200,some 201,some 1384,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 29 => [some 202,some 203,some 204,some 1385,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 30 => [some 205,some 206,some 207,some 1386,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 31 => [some 208,some 209,some 210,some 1387,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 32 => [some 211,some 212,some 213,some 1388,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 33 => [some 214,some 215,some 216,some 1389,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 34 => [some 217,some 218,some 219,some 1390,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 35 => [some 220,some 221,some 222,some 1391,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 36 => [some 223,some 224,some 225,some 1392,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,none,none,none,none,none,none,none,none,none,none,none,none]
  | 37 => [some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 1361,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1299]
  | 38 => [some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 1362,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1300]
  | 39 => [some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 1363,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1301]
  | 40 => [some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 1364,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1313]
  | 41 => [some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 1365,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1314]
  | 42 => [some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 1366,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1315]
  | 43 => [some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 1367,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1316]
  | 44 => [some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 1368,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1317]
  | 45 => [some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 1369,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1318]
  | 46 => [some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 1370,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1319]
  | 47 => [some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 1371,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1320]
  | 48 => [some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 1372,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1321]
  | 49 => [some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 1373,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1322]
  | 50 => [some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 1374,some 1342,some 1343,some 1344,some 1345,some 1346,some 1347,some 1348,some 1349,some 1350,some 1351,some 1352,some 1353,some 1354,some 1355,some 1356,some 1357,some 1358,some 1359,some 1360,some 1323]
  | 51 => [some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 1403,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,none,some 1324]
  | 52 => [some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 1393,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1289]
  | 53 => [some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 1394,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1290]
  | 54 => [some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 1395,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1291]
  | 55 => [some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 1396,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1292]
  | 56 => [some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 1397,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1293]
  | 57 => [some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 1398,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1294]
  | 58 => [some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 1399,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1295]
  | 59 => [some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 1400,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1296]
  | 60 => [some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 1401,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1297]
  | 61 => [some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 1402,some 1375,some 1376,some 1377,some 1378,some 1379,some 1380,some 1381,some 1382,some 1383,some 1384,some 1385,some 1386,some 1387,some 1388,some 1389,some 1390,some 1391,some 1392,some 1298]
  | 62 => [some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 1332,none,none,none,none,none,none,none,none,none,none]
  | 63 => [some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 1333,some 1332,none,none,none,none,none,none,none,none,none]
  | 64 => [some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 1334,some 1332,some 1333,none,none,none,none,none,none,none,none]
  | 65 => [some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 1335,some 1332,some 1333,some 1334,none,none,none,none,none,none,none]
  | 66 => [some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 1336,some 1332,some 1333,some 1334,some 1335,none,none,none,none,none,none]
  | 67 => [some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 1337,some 1332,some 1333,some 1334,some 1335,some 1336,none,none,none,none,none]
  | 68 => [some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 1338,some 1332,some 1333,some 1334,some 1335,some 1336,some 1337,none,none,none,none]
  | 69 => [some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 1340,some 1332,some 1333,some 1334,some 1335,some 1336,some 1337,some 1338,none,none]
  | 70 => [some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 1341,some 1332,some 1333,some 1334,some 1335,some 1336,some 1337,some 1338,some 1340,none]
  | 71 => [some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 1302,some 1303,some 1304,some 1305,some 1306,some 1307,some 1308,some 1309,some 1310]
  | 72 => [some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 1303,some 1302,some 1304,some 1305,some 1306,some 1307,some 1308,some 1309,some 1310]
  | 73 => [some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 798,some 799,some 800,some 801,some 802,some 803,some 804,some 805,some 806,some 807,some 1304,some 1302,some 1303,some 1305,some 1306,some 1307,some 1308,some 1309,some 1310]
  | 74 => [some 808,some 809,some 810,some 811,some 812,some 813,some 814,some 815,some 816,some 817,some 818,some 819,some 820,some 821,some 822,some 823,some 824,some 825,some 826,some 827,some 828,some 829,some 830,some 831,some 1305,some 1302,some 1303,some 1304,some 1306,some 1307,some 1308,some 1309,some 1310]
  | 75 => [some 832,some 833,some 834,some 835,some 836,some 837,some 838,some 839,some 840,some 841,some 842,some 843,some 844,some 845,some 846,some 847,some 848,some 849,some 850,some 851,some 852,some 853,some 854,some 855,some 1306,some 1302,some 1303,some 1304,some 1305,some 1307,some 1308,some 1309,some 1310]
  | 76 => [some 856,some 857,some 858,some 859,some 860,some 861,some 862,some 863,some 864,some 865,some 866,some 867,some 868,some 869,some 870,some 871,some 872,some 873,some 874,some 875,some 876,some 877,some 878,some 879,some 1307,some 1302,some 1303,some 1304,some 1305,some 1306,some 1308,some 1309,some 1310]
  | 77 => [some 880,some 881,some 882,some 883,some 884,some 885,some 886,some 887,some 888,some 889,some 890,some 891,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 1308,some 1302,some 1303,some 1304,some 1305,some 1306,some 1307,some 1309,some 1310]
  | 78 => [some 904,some 905,some 906,some 907,some 908,some 909,some 910,some 911,some 912,some 913,some 914,some 915,some 916,some 917,some 918,some 919,some 920,some 921,some 922,some 923,some 924,some 925,some 926,some 927,some 1309,some 1302,some 1303,some 1304,some 1305,some 1306,some 1307,some 1308,some 1310]
  | 79 => [some 928,some 929,some 930,some 931,some 932,some 933,some 934,some 935,some 936,some 937,some 938,some 939,some 940,some 941,some 942,some 943,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 1310,some 1302,some 1303,some 1304,some 1305,some 1306,some 1307,some 1308,some 1309]
  | 80 => [some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967,some 968,some 969,some 970,some 971,some 972,some 973,some 974,some 975,some 1311,some 1302,some 1303,some 1304,some 1305,some 1306,some 1307,some 1308,some 1309]
  | 81 => [some 976,some 977,some 978,some 979,some 980,some 981,some 982,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1312,some 1302,some 1303,some 1304,some 1305,some 1306,some 1307,some 1308,some 1309]
  | 82 => [some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006,some 1007,some 1008,some 1009,some 1010,some 1011,some 1012,some 1013,some 1014,some 1015,some 1016,some 1017,some 1018,some 1019,some 1020,some 1021,some 1022,some 1023,some 1024,some 1339,some 1332,some 1333,some 1334,some 1335,some 1336,some 1337,some 1338]
  | 83 => [some 1025,some 1026,some 1027,some 1028,some 1029,some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 1042,some 1043,some 1044,some 1045,some 1046,some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 1054,some 1055,some 1056,some 1281]
  | 84 => [some 1057,some 1058,some 1059,some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 1088,some 1282]
  | 85 => [some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 1103,some 1104,some 1105,some 1106,some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 1118,some 1119,some 1120,some 1283]
  | 86 => [some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 1133,some 1134,some 1135,some 1136,some 1137,some 1138,some 1139,some 1140,some 1141,some 1142,some 1143,some 1144,some 1145,some 1146,some 1147,some 1148,some 1149,some 1150,some 1151,some 1152,some 1284]
  | 87 => [some 1153,some 1154,some 1155,some 1156,some 1157,some 1158,some 1159,some 1160,some 1161,some 1162,some 1163,some 1164,some 1165,some 1166,some 1167,some 1168,some 1169,some 1170,some 1171,some 1172,some 1173,some 1174,some 1175,some 1176,some 1177,some 1178,some 1179,some 1180,some 1181,some 1182,some 1183,some 1184,some 1285]
  | 88 => [some 1185,some 1186,some 1187,some 1188,some 1189,some 1190,some 1191,some 1192,some 1193,some 1194,some 1195,some 1196,some 1197,some 1198,some 1199,some 1200,some 1201,some 1202,some 1203,some 1204,some 1205,some 1206,some 1207,some 1208,some 1209,some 1210,some 1211,some 1212,some 1213,some 1214,some 1215,some 1216,some 1286]
  | 89 => [some 1217,some 1218,some 1219,some 1220,some 1221,some 1222,some 1223,some 1224,some 1225,some 1226,some 1227,some 1228,some 1229,some 1230,some 1231,some 1232,some 1233,some 1234,some 1235,some 1236,some 1237,some 1238,some 1239,some 1240,some 1241,some 1242,some 1243,some 1244,some 1245,some 1246,some 1247,some 1248,some 1287]
  | 90 => [some 1249,some 1250,some 1251,some 1252,some 1253,some 1254,some 1255,some 1256,some 1257,some 1258,some 1259,some 1260,some 1261,some 1262,some 1263,some 1264,some 1265,some 1266,some 1267,some 1268,some 1269,some 1270,some 1271,some 1272,some 1273,some 1274,some 1275,some 1276,some 1277,some 1278,some 1279,some 1280,some 1288]
  | _ => []

def thirdLabels (i : Fin 91) : List ℕ :=
  match i.val with
  | 0 => [122,123,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1342,1325]
  | 1 => [124,125,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1343,1326]
  | 2 => [126,127,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1344,1327]
  | 3 => [128,129,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1345,1328]
  | 4 => [130,131,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1346,1329]
  | 5 => [132,133,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1347,1330]
  | 6 => [134,135,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1348,1331]
  | 7 => [136,137,138,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349,1349]
  | 8 => [139,140,141,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350,1350]
  | 9 => [142,143,144,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351,1351]
  | 10 => [145,146,147,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352,1352]
  | 11 => [148,149,150,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353]
  | 12 => [151,152,153,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354,1354]
  | 13 => [154,155,156,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355,1355]
  | 14 => [157,158,159,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356,1356]
  | 15 => [160,161,162,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357,1357]
  | 16 => [163,164,165,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358,1358]
  | 17 => [166,167,168,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359]
  | 18 => [169,170,171,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360,1360]
  | 19 => [172,173,174,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375,1375]
  | 20 => [175,176,177,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376,1376]
  | 21 => [178,179,180,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377,1377]
  | 22 => [181,182,183,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378,1378]
  | 23 => [184,185,186,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379,1379]
  | 24 => [187,188,189,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380,1380]
  | 25 => [190,191,192,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381,1381]
  | 26 => [193,194,195,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382,1382]
  | 27 => [196,197,198,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383,1383]
  | 28 => [199,200,201,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384,1384]
  | 29 => [202,203,204,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385,1385]
  | 30 => [205,206,207,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386,1386]
  | 31 => [208,209,210,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387,1387]
  | 32 => [211,212,213,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388,1388]
  | 33 => [214,215,216,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389,1389]
  | 34 => [217,218,219,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390,1390]
  | 35 => [220,221,222,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391,1391]
  | 36 => [223,224,225,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392,1392]
  | 37 => [226,227,228,229,230,231,232,233,234,235,236,237,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1361,1299]
  | 38 => [238,239,240,241,242,243,244,245,246,247,248,249,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1362,1300]
  | 39 => [250,251,252,253,254,255,256,257,258,259,260,261,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1363,1301]
  | 40 => [262,263,264,265,266,267,268,269,270,271,272,273,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1364,1313]
  | 41 => [274,275,276,277,278,279,280,281,282,283,284,285,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1365,1314]
  | 42 => [286,287,288,289,290,291,292,293,294,295,296,297,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1366,1315]
  | 43 => [298,299,300,301,302,303,304,305,306,307,308,309,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1367,1316]
  | 44 => [310,311,312,313,314,315,316,317,318,319,320,321,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1368,1317]
  | 45 => [322,323,324,325,326,327,328,329,330,331,332,333,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1369,1318]
  | 46 => [334,335,336,337,338,339,340,341,342,343,344,345,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1370,1319]
  | 47 => [346,347,348,349,350,351,352,353,354,355,356,357,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1371,1320]
  | 48 => [358,359,360,361,362,363,364,365,366,367,368,369,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1372,1321]
  | 49 => [370,371,372,373,374,375,376,377,378,379,380,381,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1373,1322]
  | 50 => [382,383,384,385,386,387,388,389,390,391,392,393,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1374,1323]
  | 51 => [394,395,396,397,398,399,400,401,402,403,404,405,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1403,1324]
  | 52 => [406,407,408,409,410,411,412,413,414,415,416,417,418,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1393,1289]
  | 53 => [419,420,421,422,423,424,425,426,427,428,429,430,431,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1394,1290]
  | 54 => [432,433,434,435,436,437,438,439,440,441,442,443,444,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1395,1291]
  | 55 => [445,446,447,448,449,450,451,452,453,454,455,456,457,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1396,1292]
  | 56 => [458,459,460,461,462,463,464,465,466,467,468,469,470,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1397,1293]
  | 57 => [471,472,473,474,475,476,477,478,479,480,481,482,483,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1398,1294]
  | 58 => [484,485,486,487,488,489,490,491,492,493,494,495,496,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1399,1295]
  | 59 => [497,498,499,500,501,502,503,504,505,506,507,508,509,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1400,1296]
  | 60 => [510,511,512,513,514,515,516,517,518,519,520,521,522,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1401,1297]
  | 61 => [523,524,525,526,527,528,529,530,531,532,533,534,535,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1402,1298]
  | 62 => [536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,1332,1332,1332,1332,1332,1332,1332,1332,1332,1332,1332]
  | 63 => [558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,1333,1333,1333,1333,1333,1333,1333,1333,1333,1333,1333]
  | 64 => [580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,1334,1334,1334,1334,1334,1334,1334,1334,1334,1334,1334]
  | 65 => [602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,1335,1335,1335,1335,1335,1335,1335,1335,1335,1335,1335]
  | 66 => [624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,1336,1336,1336,1336,1336,1336,1336,1336,1336,1336,1336]
  | 67 => [646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,1337,1337,1337,1337,1337,1337,1337,1337,1337,1337,1337]
  | 68 => [668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,1338,1338,1338,1338,1338,1338,1338,1338,1338,1338,1338]
  | 69 => [690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,1340,1340,1340,1340,1340,1340,1340,1340,1340,1340]
  | 70 => [713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,1341,1341,1341,1341,1341,1341,1341,1341,1341,1341]
  | 71 => [736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,1302,1302,1302,1302,1302,1302,1302,1302,1302]
  | 72 => [760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,1303,1303,1303,1303,1303,1303,1303,1303,1303]
  | 73 => [784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,1304,1304,1304,1304,1304,1304,1304,1304,1304]
  | 74 => [808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,1305,1305,1305,1305,1305,1305,1305,1305,1305]
  | 75 => [832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,1306,1306,1306,1306,1306,1306,1306,1306,1306]
  | 76 => [856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,1307,1307,1307,1307,1307,1307,1307,1307,1307]
  | 77 => [880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,1308,1308,1308,1308,1308,1308,1308,1308,1308]
  | 78 => [904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,1309,1309,1309,1309,1309,1309,1309,1309,1309]
  | 79 => [928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951,1310,1310,1310,1310,1310,1310,1310,1310,1310]
  | 80 => [952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,1311,1311,1311,1311,1311,1311,1311,1311,1311]
  | 81 => [976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1312,1312,1312,1312,1312,1312,1312,1312,1312]
  | 82 => [1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1339,1339,1339,1339,1339,1339,1339,1339]
  | 83 => [1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1281]
  | 84 => [1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1282]
  | 85 => [1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120,1283]
  | 86 => [1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,1151,1152,1284]
  | 87 => [1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167,1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1285]
  | 88 => [1185,1186,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,1199,1200,1201,1202,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,1215,1216,1286]
  | 89 => [1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231,1232,1233,1234,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1287]
  | 90 => [1249,1250,1251,1252,1253,1254,1255,1256,1257,1258,1259,1260,1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279,1280,1288]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,0,0,0,0,0,0,81765958937612480991153950294016,367955549716632092912679305412995,572379161760679745169155363603721,817365136473593912539775829788559,1022103185437555258711831315040788,1226526797481602910968273011379481,1471512772194517078338893477564319,1553598139461995219108728238854692,1594484862069740920638335743529766,1635369089302307914497759489151911,1717135048392226010558507650798632,1758021770999971712088115155473706,1798905998232538705947538901095851,1880671957322456802008287062742572,1921558679930202503537894567417646,1962442907162769497397318313039791,2044208866252687593458066474686512,2085095588860433294987673979361586,2125979816093000288847097724983731,2166864043325557986709577208240692,2248632478295554653530840537865014,2289516725023221784299898244291511,2330400952255788778154923943402552,2371285179488346476021801471073465,2453051138578264572082515004546490,2493937861184829681991405097918012,2534822088418577266904198254911165,2575703820275937665669849563504446,2575706315651134965334025738117055,2616590542883692663196470588989375,2657474770116241065061901921165376,2657474770116250361058915444089025,2698358997348808058921360297075010,2739243224581365756783770519773506,2780127451661617839576690421981635,2780127451813923454646250003046980,2821011679046481152508694856032836,2861895906279038777746163040871109,2861895906279038850371139709018950,2902780133511596548233584562004935,2943664360744154245528646784771015,2943664360744154246096029414990920,2984548587976711943958474267976905,3025432815209269641253536490742985,3025432815209269641820919120962890,3066317042441827339683363973948875,3107201269674385036978426196714955,3107201269674385037545808826934860,3148085496906942735408253679920845,3188969724139500432703315902686925,3188969724139500433270698532906830,3229853951372058131133143385892815,3270738178604615828428205608658895,3270738178604615828995588238878800,3311622405837173526858033091864785,3352506633069731224153095314630865,3352506633069731224720477944850770,3393390860302288922582922797836754,3393390860302288922582922797836755,3434275087534846620445367650822739,3434275087534846620445367650822740,3475159314767404318307812503808724,3475159314767404318307812503808725,3516043541999962016170257356794709,3516043541999962016170257356794710,3556927769232519714032702209780694,3556927769232519714032702209780695,3597811996465077411895147062766679,3597811996465077411895147062766680,3638696223697635109757591915752664,3638696223697635109757591915752665,3679580450930192807620036768738649,3679580450930192807620036768738650,2370963256439274050932407713212890,3270416255555540571531030882639419,81447545162214041249977459168337,40739477939300788498801306452483,694709939904405606198078683021698,786699451177660426388579602240146,1430626030090444167722086036769428,7779475875531007575546404] : Array ℕ)[x/16]! / 128^(x%16) % 128
def thirdData : ThirdReceipt 213 mass next (1 : Fin 23) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 91) : thirdData.check start 1404 33 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 91) (j : Fin 33) : Fin 1404 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 91) (j : Fin 33) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 91) : (thirdLabels i).length=33 := (thirdChecks i).1

theorem third (T : Fin 122 ⊕ Fin 91 ≃ Fin 213) :
    ∃ q : RawVar 1404 213 → ℂ,
      (pivotBlock T ((markRows (b:=213) (thirdHead roster next noFixed 1)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 1))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA23B94C213.R1


namespace RectangularH3.SmallWide.Paired186.InputA23B94C213.R1
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 91) : (rawLabels s).length=33 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (1 : Fin 23) 1404)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 91) (j : Fin 33) : Option (Fin 1404) :=
  rawBands.tag (1 : Fin 23) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 94 mass)
    (x : RawVar 1404 94 → ℂ) (z : ListOf 1404 213) (hx : ChartsAt roster next F x)
    (s : Fin 91) (j : Fin 33) {m : Fin 1404} (hm : rawTag s j=some m) :
    box (axis (1 : Fin 23)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (1 : Fin 23) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA23B94C213.R1


namespace RectangularH3.SmallWide.Split186.Pilot23_94_213_R1

def spec (i : Fin 28) : BankSpec :=
  match i.val with
  | 0 => ⟨1342,0,61,33,[33],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[172,173,174],[]⟩
  | 1 => ⟨1342,0,61,33,[34,33],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[175,176,177],[]⟩
  | 2 => ⟨1342,0,61,33,[35,33,34],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[178,179,180],[]⟩
  | 3 => ⟨1342,0,61,33,[36,33,34,35],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[181,182,183],[]⟩
  | 4 => ⟨1342,0,61,33,[37,33,34,35,36],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[184,185,186],[]⟩
  | 5 => ⟨1342,0,61,33,[38,33,34,35,36,37],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[187,188,189],[]⟩
  | 6 => ⟨1342,0,61,33,[39,33,34,35,36,37,38],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[190,191,192],[]⟩
  | 7 => ⟨1342,0,61,33,[40,33,34,35,36,37,38,39],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[193,194,195],[]⟩
  | 8 => ⟨1342,0,61,33,[41,33,34,35,36,37,38,39,40],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[196,197,198],[]⟩
  | 9 => ⟨1342,0,61,33,[42,33,34,35,36,37,38,39,40,41],[9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[199,200,201],[]⟩
  | 10 => ⟨1342,0,61,33,[43,33,34,35,36,37,38,39,40,41,42],[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[202,203,204],[]⟩
  | 11 => ⟨1342,0,61,33,[44,33,34,35,36,37,38,39,40,41,42,43],[11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[205,206,207],[]⟩
  | 12 => ⟨1342,0,61,33,[45,33,34,35,36,37,38,39,40,41,42,43,44],[12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[208,209,210],[]⟩
  | 13 => ⟨1342,0,61,33,[46,33,34,35,36,37,38,39,40,41,42,43,44,45],[13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[211,212,213],[]⟩
  | 14 => ⟨1342,0,61,33,[47,33,34,35,36,37,38,39,40,41,42,43,44,45,46],[14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],[214,215,216],[]⟩
  | 15 => ⟨1342,0,61,33,[48,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],[15,16,17,18,19,20,21,22,23,24,25,26,27,28],[217,218,219],[]⟩
  | 16 => ⟨1342,0,61,33,[49,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48],[16,17,18,19,20,21,22,23,24,25,26,27,28],[220,221,222],[]⟩
  | 17 => ⟨1342,0,61,33,[50,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49],[17,18,19,20,21,22,23,24,25,26,27,28],[223,224,225],[]⟩
  | 18 => ⟨1342,0,61,33,[61,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50],[28],[394,395,396,397,398,399,400,401,402,403,404,405,1324],[]⟩
  | 19 => ⟨1281,1342,61,32,[51],[19,20,21,22,23,24,25,26,27,28],[536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557],[]⟩
  | 20 => ⟨1281,1342,61,32,[52,51],[20,21,22,23,24,25,26,27,28],[558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579],[]⟩
  | 21 => ⟨1281,1342,61,32,[53,51,52],[21,22,23,24,25,26,27,28],[580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601],[]⟩
  | 22 => ⟨1281,1342,61,32,[54,51,52,53],[22,23,24,25,26,27,28],[602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623],[]⟩
  | 23 => ⟨1281,1342,61,32,[55,51,52,53,54],[23,24,25,26,27,28],[624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645],[]⟩
  | 24 => ⟨1281,1342,61,32,[56,51,52,53,54,55],[24,25,26,27,28],[646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667],[]⟩
  | 25 => ⟨1281,1342,61,32,[57,51,52,53,54,55,56],[25,26,27,28],[668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689],[]⟩
  | 26 => ⟨1281,1342,61,32,[59,51,52,53,54,55,56,57],[27,28],[690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712],[]⟩
  | 27 => ⟨1281,1342,61,32,[60,51,52,53,54,55,56,57,59],[28],[713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 28) : List ℕ :=
  match i.val with
  | 0 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 1 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 2 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 3 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 4 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 5 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 6 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 7 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 8 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 9 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 10 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 11 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 12 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 13 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 14 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 15 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 16 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 17 => [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,0,1,2]
  | 18 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,32]
  | 19 => [22,23,24,25,26,27,28,29,30,31,32,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 20 => [22,23,24,25,26,27,28,29,30,31,32,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 21 => [22,23,24,25,26,27,28,29,30,31,32,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 22 => [22,23,24,25,26,27,28,29,30,31,32,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 23 => [22,23,24,25,26,27,28,29,30,31,32,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 24 => [22,23,24,25,26,27,28,29,30,31,32,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 25 => [22,23,24,25,26,27,28,29,30,31,32,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 26 => [23,24,25,26,27,28,29,30,31,32,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 27 => [23,24,25,26,27,28,29,30,31,32,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | _ => []

def rawRow (i : Fin 91) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA23B94C213.R1.rawLabels i

def donorMass (i : Fin 28) : ℕ := (#[62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,61,61,61,61,61,61,61,61,61] : Array ℕ)[i.val]!
def successorMass (i : Fin 28) : ℕ := (#[61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,62,62,62,62,62,62,62,62,62] : Array ℕ)[i.val]!
def owner (i : Fin 28) : ℕ := (#[22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,21,21,21,21,21,21,21,21,21] : Array ℕ)[i.val]!
def offset (i : Fin 28) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,28,19,20,21,22,23,24,25,27,28] : Array ℕ)[i.val]!
def seat (i : Fin 28) : ℕ := (#[19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,51,62,63,64,65,66,67,68,69,70] : Array ℕ)[i.val]!

def rawTag (i : Fin 28) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 91,Nat.mod_lt _ (by decide : 0 < 91)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 28) : BankOK 1404 94 (donorMass i) (successorMass i) 61
    (donorMass i-(94-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 28) : (receipt i).length=33 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 28) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 28) : (receipt i).all (fun j => j<33)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 28) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot23_94_213_R1



namespace RectangularH3.SmallWide.Paired186.InputA23B94C213.R1
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot23_94_213_R1
noncomputable section

def unitSeat (i : Fin 63) : Fin 91 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,37,38,39,40,41,42,43,44,45,46,47,48,49,50,52,53,54,55,56,57,58,59,60,61,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90] : Array (Fin 91))[i.val]!
def bankSeat (i : Fin 28) : Fin 91 := ⟨RectangularH3.SmallWide.Split186.Pilot23_94_213_R1.seat i % 91,Nat.mod_lt _ (by decide : 0 < 91)⟩
def maskedTailNat (i : Fin 28) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,28,19,20,21,22,23,24,25,27,28] : Array ℕ)[i.val]!
def middleDecode (s : Fin 91) : Fin 63 ⊕ Fin 28 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inr 18,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inr 19,.inr 20,.inr 21,.inr 22,.inr 23,.inr 24,.inr 25,.inr 26,.inr 27,.inl 43,.inl 44,.inl 45,.inl 46,.inl 47,.inl 48,.inl 49,.inl 50,.inl 51,.inl 52,.inl 53,.inl 54,.inl 55,.inl 56,.inl 57,.inl 58,.inl 59,.inl 60,.inl 61,.inl 62] : Array (Fin 63 ⊕ Fin 28))[s.val]!

theorem seat_readback (s : Fin 91) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 63) : List ℕ :=
  match i.val with
  | 0 => [122,123,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1325]
  | 1 => [124,125,1343,1342,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1326]
  | 2 => [126,127,1344,1342,1343,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1327]
  | 3 => [128,129,1345,1342,1343,1344,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1328]
  | 4 => [130,131,1346,1342,1343,1344,1345,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1329]
  | 5 => [132,133,1347,1342,1343,1344,1345,1346,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1330]
  | 6 => [134,135,1348,1342,1343,1344,1345,1346,1347,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1331]
  | 7 => [136,137,138,1349,1342,1343,1344,1345,1346,1347,1348,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 8 => [139,140,141,1350,1342,1343,1344,1345,1346,1347,1348,1349,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 9 => [142,143,144,1351,1342,1343,1344,1345,1346,1347,1348,1349,1350,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 10 => [145,146,147,1352,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 11 => [148,149,150,1353,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 12 => [151,152,153,1354,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1355,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 13 => [154,155,156,1355,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 14 => [157,158,159,1356,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 15 => [160,161,162,1357,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 16 => [163,164,165,1358,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 17 => [166,167,168,1359,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 18 => [169,170,171,1360,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371]
  | 19 => [226,227,228,229,230,231,232,233,234,235,236,237,1361,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1299]
  | 20 => [238,239,240,241,242,243,244,245,246,247,248,249,1362,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1300]
  | 21 => [250,251,252,253,254,255,256,257,258,259,260,261,1363,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1301]
  | 22 => [262,263,264,265,266,267,268,269,270,271,272,273,1364,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1313]
  | 23 => [274,275,276,277,278,279,280,281,282,283,284,285,1365,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1314]
  | 24 => [286,287,288,289,290,291,292,293,294,295,296,297,1366,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1315]
  | 25 => [298,299,300,301,302,303,304,305,306,307,308,309,1367,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1316]
  | 26 => [310,311,312,313,314,315,316,317,318,319,320,321,1368,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1317]
  | 27 => [322,323,324,325,326,327,328,329,330,331,332,333,1369,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1318]
  | 28 => [334,335,336,337,338,339,340,341,342,343,344,345,1370,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1319]
  | 29 => [346,347,348,349,350,351,352,353,354,355,356,357,1371,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1320]
  | 30 => [358,359,360,361,362,363,364,365,366,367,368,369,1372,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1321]
  | 31 => [370,371,372,373,374,375,376,377,378,379,380,381,1373,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1322]
  | 32 => [382,383,384,385,386,387,388,389,390,391,392,393,1374,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1323]
  | 33 => [406,407,408,409,410,411,412,413,414,415,416,417,418,1393,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1289]
  | 34 => [419,420,421,422,423,424,425,426,427,428,429,430,431,1394,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1290]
  | 35 => [432,433,434,435,436,437,438,439,440,441,442,443,444,1395,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1291]
  | 36 => [445,446,447,448,449,450,451,452,453,454,455,456,457,1396,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1292]
  | 37 => [458,459,460,461,462,463,464,465,466,467,468,469,470,1397,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1293]
  | 38 => [471,472,473,474,475,476,477,478,479,480,481,482,483,1398,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1294]
  | 39 => [484,485,486,487,488,489,490,491,492,493,494,495,496,1399,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1295]
  | 40 => [497,498,499,500,501,502,503,504,505,506,507,508,509,1400,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1296]
  | 41 => [510,511,512,513,514,515,516,517,518,519,520,521,522,1401,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1297]
  | 42 => [523,524,525,526,527,528,529,530,531,532,533,534,535,1402,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1298]
  | 43 => [736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,1302,1303,1304,1305,1306,1307,1308,1309,1310]
  | 44 => [760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,1303,1302,1304,1305,1306,1307,1308,1309,1310]
  | 45 => [784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,1304,1302,1303,1305,1306,1307,1308,1309,1310]
  | 46 => [808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,1305,1302,1303,1304,1306,1307,1308,1309,1310]
  | 47 => [832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,1306,1302,1303,1304,1305,1307,1308,1309,1310]
  | 48 => [856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,1307,1302,1303,1304,1305,1306,1308,1309,1310]
  | 49 => [880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,1308,1302,1303,1304,1305,1306,1307,1309,1310]
  | 50 => [904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,1309,1302,1303,1304,1305,1306,1307,1308,1310]
  | 51 => [928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951,1310,1302,1303,1304,1305,1306,1307,1308,1309]
  | 52 => [952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,1311,1302,1303,1304,1305,1306,1307,1308,1309]
  | 53 => [976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1312,1302,1303,1304,1305,1306,1307,1308,1309]
  | 54 => [1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1339,1332,1333,1334,1335,1336,1337,1338]
  | 55 => [1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1281]
  | 56 => [1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1282]
  | 57 => [1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120,1283]
  | 58 => [1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,1151,1152,1284]
  | 59 => [1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167,1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1285]
  | 60 => [1185,1186,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,1199,1200,1201,1202,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,1215,1216,1286]
  | 61 => [1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231,1232,1233,1234,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1287]
  | 62 => [1249,1250,1251,1252,1253,1254,1255,1256,1257,1258,1259,1260,1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279,1280,1288]
  | _ => []


abbrev frameR1 : MidFrames 94 mass := catalogFrames massFits massOverlap (1 : Fin 23)

private theorem unitOK (i : Fin 63) : UnitListOK 1404 (start 1) (mass 1) 33 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR1 : UnitBlock (I:=Fin 63) (b:=94) (lab roster (1 : Fin 23)) :=
  listedUnitBlock (lab roster 1) (label_readback 1) unitLabel unitOK

def donor (i : Fin 28) : Fin 23 :=
  ⟨owner i % 23,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 28) :
    CatalogBankOK (r:=1404) (b:=94) (M:=mass) (next:=next) (donor i) (1 : Fin 23) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1404 94 (mass (donor i)) (mass (next (donor i))) 61
    (mass (donor i)-(94-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 28) : (spec i).receiverStart = start 1 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 28) : next (donor i) ≠ 1 := by
  fin_cases i <;> decide +kernel

def catalogBankR1 (i : Fin 28) : CatalogBank roster next frameR1 (1 : Fin 23) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 1) (label_readback 1) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR1 : CatalogMiddle roster next frameR1 (1 : Fin 23) (Fin 63) (Fin 28) (Fin 91) where
  unit := unitBlockR1
  bank := catalogBankR1
  decode := middleDecode

private theorem bankCutoff (i : Fin 28) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 28) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 28) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 28) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 28) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 28) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 1 := by
  fin_cases i <;> decide +kernel

def maskR1 (i : Fin 28) : CatalogMaskTrace (middleR1.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR1.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 28) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 91) (i : Fin 28) (h : middleR1.decode s = .inr i)
    (k : Fin (middleR1.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR1.bank i).order (.inl (.inr k))).val]! =
      start (middleR1.bank i).donor + coreWidth (middleR1.bank i).donor
        + (maskR1 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR1.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR1.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR1
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA23B94C213.R1


namespace RectangularH3.SmallWide.Paired186.InputA23B94C213.R1
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot23_94_213_R1
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 63) (j : Fin 33) :
    some (unitBlockR1.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 33, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 28) (j : Fin 33) :
    ((catalogBankR1 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR1 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot23_94_213_R1.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 91) (j : Fin 33) :
    (middleR1.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR1,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR1,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR1 (s : Fin 91) (j : Fin 33) : R1.rawTag s j = middleR1.tag s j :=
  rawBands.tag_eq_of_readback 1 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR1.tag middleTagValue s j

#print axioms tagAgreeR1
end
end RectangularH3.SmallWide.Paired186.InputA23B94C213.R1


namespace RectangularH3.SmallWide.Paired186.InputA23B94C213.R1
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot2394213_receiver1 :
    Nonempty (PairedReceiptCertificate (b:=94) (c:=213) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (1 : Fin 23)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR1 tagAgreeR1 maskR1 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot2394213_receiver1
end RectangularH3.SmallWide.Paired186.InputA23B94C213.R1
