import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R7

def spec (i : Fin 19) : BankSpec :=
  match i.val with
  | 0 => ⟨234,281,328,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,222],[]⟩
  | 1 => ⟨234,281,328,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[153,154,155,156,157,158,159,160,161,223],[]⟩
  | 2 => ⟨234,281,328,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[162,163,164,165,166,167,168,169,170,224],[]⟩
  | 3 => ⟨234,281,328,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[171,172,173,174,175,176,177,178,179,225],[]⟩
  | 4 => ⟨234,281,328,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[180,181,182,183,184,185,186,375,376,226],[]⟩
  | 5 => ⟨234,281,328,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[377,378,379,380,381,382,383,384,385,386],[]⟩
  | 6 => ⟨234,281,328,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[387,388,389,390,391,392,393,394,395,396],[]⟩
  | 7 => ⟨234,281,328,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[397,398,399,400,401,402,403,404,405,406],[]⟩
  | 8 => ⟨234,281,328,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[407,408,409,410,411,412,413,414,415,416],[]⟩
  | 9 => ⟨234,281,328,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16,17],[417,418,419,420,421,422,423,424,425,426],[]⟩
  | 10 => ⟨234,281,328,29,[39,29,30,31,32,33,34,35,36,37,38],[10,11,12,13,14,15,16,17],[427,428,429,430,431,432,433,434,435,436],[]⟩
  | 11 => ⟨234,281,328,29,[42,29,30,31,32,33,34,35,36,37,38,39],[13,14,15,16,17],[573,574,575,576,577,578,579,580,581,582,583,193],[]⟩
  | 12 => ⟨234,281,328,29,[46,29,30,31,32,33,34,35,36,37,38,39,42],[17],[584,585,586,587,588,589,590,591,592,593,594,595,596,208,204],[]⟩
  | 13 => ⟨187,234,328,29,[40],[11,12,13,14,15,16,17],[668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | 14 => ⟨187,234,328,29,[41,40],[12,13,14,15,16,17],[689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709],[]⟩
  | 15 => ⟨187,234,328,29,[43,40,41],[14,15,16,17],[710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731],[]⟩
  | 16 => ⟨187,234,328,29,[44,40,41,43],[15,16,17],[732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753],[]⟩
  | 17 => ⟨187,234,328,29,[45,40,41,43,44],[16,17],[754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775],[]⟩
  | 18 => ⟨187,234,328,29,[46,40,41,43,44,45],[17],[776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 19) : List ℕ :=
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
  | 11 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,28]
  | 12 => [13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12,27,28]
  | 13 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 14 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 15 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 16 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 17 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 18 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 194]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 235,some 234,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 195]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 236,some 234,some 235,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 196]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 237,some 234,some 235,some 236,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 197]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 238,some 234,some 235,some 236,some 237,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 198]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 239,some 234,some 235,some 236,some 237,some 238,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 199]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 240,some 234,some 235,some 236,some 237,some 238,some 239,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 200]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 241,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 201]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 242,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 202]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 243,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 203]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 244,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 216]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 245,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 217]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 246,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 247,some 248,some 249,some 250,some 251,some 252,some 218]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 247,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 248,some 249,some 250,some 251,some 252,some 219]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 248,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 249,some 250,some 251,some 252,some 220]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 249,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 250,some 251,some 252,some 221]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 263,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 222]
  | 17 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 264,some 263,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 223]
  | 18 => [some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 265,some 263,some 264,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 224]
  | 19 => [some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 266,some 263,some 264,some 265,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 225]
  | 20 => [some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 375,some 376,some 267,some 263,some 264,some 265,some 266,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 226]
  | 21 => [some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 268,some 263,some 264,some 265,some 266,some 267,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 269,some 263,some 264,some 265,some 266,some 267,some 268,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 270,some 263,some 264,some 265,some 266,some 267,some 268,some 269,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 271,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 272,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,none,none,none,none,none,none,none,none,none]
  | 26 => [some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 273,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,none,none,none,none,none,none,none,none]
  | 27 => [some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 250,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 209,some 204]
  | 28 => [some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 251,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 210,some 204]
  | 29 => [some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 252,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 211,some 204]
  | 30 => [some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 253,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 212,some 204]
  | 31 => [some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 254,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 213,some 204]
  | 32 => [some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 255,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 214,some 204]
  | 33 => [some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 256,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 215,some 204]
  | 34 => [some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 257,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 187]
  | 35 => [some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 258,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 188]
  | 36 => [some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 259,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 189]
  | 37 => [some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 260,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 190]
  | 38 => [some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 261,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 191]
  | 39 => [some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 262,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 192]
  | 40 => [some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 276,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,none,none,none,none,none,some 193]
  | 41 => [some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 280,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 276,none,some 208,some 204]
  | 42 => [some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 277,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 276,some 205,some 204]
  | 43 => [some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 278,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 276,some 206,some 204]
  | 44 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 279,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 276,some 207,some 204]
  | 45 => [some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 274,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 229,some 227,some 228]
  | 46 => [some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 275,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 204,some 205]
  | 47 => [some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 227,none,none,none,none,none,none,none]
  | 48 => [some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 228,some 227,none,none,none,none,none,none]
  | 49 => [some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 230,some 227,some 228,none,none,none,none]
  | 50 => [some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 231,some 227,some 228,some 230,none,none,none]
  | 51 => [some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 232,some 227,some 228,some 230,some 231,none,none]
  | 52 => [some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 233,some 227,some 228,some 230,some 231,some 232,none]
  | _ => []

def donorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 19) : ℕ := (#[5,5,5,5,5,5,5,5,5,5,5,5,5,4,4,4,4,4,4] : Array ℕ)[i.val]!
def offset (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,13,17,11,12,14,15,16,17] : Array ℕ)[i.val]!
def seat (i : Fin 19) : ℕ := (#[16,17,18,19,20,21,22,23,24,25,26,40,41,47,48,49,50,51,52] : Array ℕ)[i.val]!

def rawTag (i : Fin 19) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 19) : BankOK 798 76 (donorMass i) (successorMass i) 47
    (donorMass i-(76-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 19) : (receipt i).length=29 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 19) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 19) : (receipt i).all (fun j => j<29)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 19) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R7

