import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R6

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨187,234,281,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[341,342,343,344,345,346,347,348,349,176],[]⟩
  | 1 => ⟨187,234,281,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[350,351,352,353,354,355,356,357,358,177],[]⟩
  | 2 => ⟨187,234,281,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[359,360,361,362,363,364,365,366,367,178],[]⟩
  | 3 => ⟨187,234,281,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[368,369,370,371,372,373,374,375,376,179],[]⟩
  | 4 => ⟨187,234,281,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[377,378,379,380,381,382,383,384,385,180],[]⟩
  | 5 => ⟨187,234,281,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[386,387,388,389,390,391,392,393,394,395],[]⟩
  | 6 => ⟨187,234,281,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[396,397,398,399,400,401,402,403,404,405],[]⟩
  | 7 => ⟨187,234,281,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[406,407,408,409,410,411,412,413,414,415],[]⟩
  | 8 => ⟨187,234,281,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[416,417,418,419,420,421,422,423,424,425],[]⟩
  | 9 => ⟨187,234,281,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16,17],[426,427,428,429,430,431,432,433,434,435],[]⟩
  | 10 => ⟨187,234,281,29,[39,29,30,31,32,33,34,35,36,37,38],[10,11,12,13,14,15,16,17],[436,437,438,439,440,441,442,443,444,445],[]⟩
  | 11 => ⟨187,234,281,29,[42,29,30,31,32,33,34,35,36,37,38,39],[13,14,15,16,17],[561,562,563,564,565,566,567,568,569,570,164,157],[]⟩
  | 12 => ⟨140,187,281,29,[41],[12,13,14,15,16,17],[657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678],[]⟩
  | 13 => ⟨140,187,281,29,[43,41],[14,15,16,17],[679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701],[]⟩
  | 14 => ⟨140,187,281,29,[44,41,43],[15,16,17],[702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724],[]⟩
  | 15 => ⟨140,187,281,29,[45,41,43,44],[16,17],[725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747],[]⟩
  | 16 => ⟨140,187,281,29,[46,41,43,44,45],[17],[748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 3 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 4 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 9 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 10 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 11 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,27,28]
  | 12 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 13 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 14 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 15 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 16 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 147]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 188,some 187,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 148]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 189,some 187,some 188,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 149]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 190,some 187,some 188,some 189,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 150]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 191,some 187,some 188,some 189,some 190,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 151]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 192,some 187,some 188,some 189,some 190,some 191,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 152]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 193,some 187,some 188,some 189,some 190,some 191,some 192,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 153]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 194,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 154]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 195,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 155]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 196,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 156]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 197,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 169]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 198,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 170]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 199,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 200,some 201,some 202,some 203,some 204,some 205,some 171]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 200,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 201,some 202,some 203,some 204,some 205,some 172]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 201,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 202,some 203,some 204,some 205,some 173]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 328,some 329,some 330,some 331,some 202,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 203,some 204,some 205,some 174]
  | 16 => [some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 203,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 204,some 205,some 175]
  | 17 => [some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 216,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 176]
  | 18 => [some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 217,some 216,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 177]
  | 19 => [some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 218,some 216,some 217,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 178]
  | 20 => [some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 219,some 216,some 217,some 218,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 179]
  | 21 => [some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 220,some 216,some 217,some 218,some 219,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 180]
  | 22 => [some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 221,some 216,some 217,some 218,some 219,some 220,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 222,some 216,some 217,some 218,some 219,some 220,some 221,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 223,some 216,some 217,some 218,some 219,some 220,some 221,some 222,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 224,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,none,none,none,none,none,none,none,none,none,none]
  | 26 => [some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 225,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,none,none,none,none,none,none,none,none,none]
  | 27 => [some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 226,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,none,none,none,none,none,none,none,none]
  | 28 => [some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 204,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 165,some 157]
  | 29 => [some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 205,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 166,some 157]
  | 30 => [some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 206,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 167,some 157]
  | 31 => [some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 207,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 168,some 157]
  | 32 => [some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 208,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 182,some 181]
  | 33 => [some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 209,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 140]
  | 34 => [some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 210,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 141]
  | 35 => [some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 211,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 142]
  | 36 => [some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 212,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 143]
  | 37 => [some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 213,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 144]
  | 38 => [some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 214,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 145]
  | 39 => [some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 215,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 146]
  | 40 => [some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 229,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,none,none,none,none,none,some 164,some 157]
  | 41 => [some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 230,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 229,some 160,some 157]
  | 42 => [some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 231,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 229,some 161,some 157]
  | 43 => [some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 232,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 229,some 162,some 157]
  | 44 => [some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 233,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 229,some 163,some 157]
  | 45 => [some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 227,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 158,some 157]
  | 46 => [some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 228,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 159,some 157]
  | 47 => [some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 181,none,none,none,none,none,none]
  | 48 => [some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 183,some 181,none,none,none,none]
  | 49 => [some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 184,some 181,some 183,none,none,none]
  | 50 => [some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 185,some 181,some 183,some 184,none,none]
  | 51 => [some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 186,some 181,some 183,some 184,some 185,none]
  | 52 => [some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 157,some 158]
  | _ => []

def donorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[4,4,4,4,4,4,4,4,4,4,4,4,3,3,3,3,3] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,13,12,14,15,16,17] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[17,18,19,20,21,22,23,24,25,26,27,40,47,48,49,50,51] : Array ℕ)[i.val]!

def rawTag (i : Fin 17) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 17) : BankOK 798 76 (donorMass i) (successorMass i) 47
    (donorMass i-(76-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 17) : (receipt i).length=29 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 17) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 17) : (receipt i).all (fun j => j<29)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 17) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R6

