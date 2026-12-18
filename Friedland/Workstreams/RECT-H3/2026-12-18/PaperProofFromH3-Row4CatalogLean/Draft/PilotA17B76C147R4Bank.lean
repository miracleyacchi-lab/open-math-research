import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R4

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨93,140,187,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[449,450,451,452,453,454,455,456,457,83],[]⟩
  | 1 => ⟨93,140,187,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[458,459,460,461,462,463,464,465,466,84],[]⟩
  | 2 => ⟨93,140,187,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[467,468,469,470,471,472,473,474,475,85],[]⟩
  | 3 => ⟨93,140,187,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[476,477,478,479,480,481,482,483,484,86],[]⟩
  | 4 => ⟨93,140,187,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[485,486,487,488,489,490,491,492,493,87],[]⟩
  | 5 => ⟨93,140,187,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[494,495,496,497,498,499,500,501,502,88],[]⟩
  | 6 => ⟨93,140,187,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[503,504,505,506,507,508,509,510,511,512],[]⟩
  | 7 => ⟨93,140,187,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[513,514,515,516,517,518,519,520,521,522],[]⟩
  | 8 => ⟨93,140,187,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[523,524,525,526,527,528,529,530,531,532],[]⟩
  | 9 => ⟨93,140,187,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16,17],[533,534,535,536,537,538,539,540,541,542],[]⟩
  | 10 => ⟨93,140,187,29,[39,29,30,31,32,33,34,35,36,37,38],[10,11,12,13,14,15,16,17],[543,544,545,546,547,548,549,550,551,552],[]⟩
  | 11 => ⟨93,140,187,29,[40,29,30,31,32,33,34,35,36,37,38,39],[11,12,13,14,15,16,17],[553,554,555,556,557,558,559,560,561,562],[]⟩
  | 12 => ⟨93,140,187,29,[42,29,30,31,32,33,34,35,36,37,38,39,40],[13,14,15,16,17],[563,564,565,566,567,568,569,570,571,572,53],[]⟩
  | 13 => ⟨93,140,187,29,[46,29,30,31,32,33,34,35,36,37,38,39,40,42],[17],[573,574,575,576,577,578,579,580,581,582,583,584,585,52],[]⟩
  | 14 => ⟨46,93,187,29,[43],[14,15,16,17],[643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666],[]⟩
  | 15 => ⟨46,93,187,29,[44,43],[15,16,17],[667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690],[]⟩
  | 16 => ⟨46,93,187,29,[46,43,44],[17],[691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 3 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 4 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 5 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 9 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 10 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 11 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 12 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 13 => [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,28]
  | 14 => [24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 15 => [24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 16 => [25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 54]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 94,some 93,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 55]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 95,some 93,some 94,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 56]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 96,some 93,some 94,some 95,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 57]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 97,some 93,some 94,some 95,some 96,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 58]
  | 5 => [some 45,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 98,some 93,some 94,some 95,some 96,some 97,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 59]
  | 6 => [some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 99,some 93,some 94,some 95,some 96,some 97,some 98,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 60]
  | 7 => [some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 100,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 61]
  | 8 => [some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 101,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 62]
  | 9 => [some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 102,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 63]
  | 10 => [some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 103,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 64]
  | 11 => [some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 104,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 65]
  | 12 => [some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 105,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 106,some 107,some 108,some 109,some 110,some 111,some 66]
  | 13 => [some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 106,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 107,some 108,some 109,some 110,some 111,some 67]
  | 14 => [some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 107,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 108,some 109,some 110,some 111,some 68]
  | 15 => [some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 108,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 109,some 110,some 111,some 69]
  | 16 => [some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 109,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 110,some 111,some 70]
  | 17 => [some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 110,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 111,some 71]
  | 18 => [some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 111,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 72]
  | 19 => [some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 112,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 73]
  | 20 => [some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 113,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 74]
  | 21 => [some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 114,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 75]
  | 22 => [some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 115,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 76]
  | 23 => [some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 116,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 77]
  | 24 => [some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 117,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 78]
  | 25 => [some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 118,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 79]
  | 26 => [some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 119,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 80]
  | 27 => [some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 120,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 81]
  | 28 => [some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 121,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 82]
  | 29 => [some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 122,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 83]
  | 30 => [some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 123,some 122,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 84]
  | 31 => [some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 124,some 122,some 123,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 85]
  | 32 => [some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 125,some 122,some 123,some 124,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 86]
  | 33 => [some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 126,some 122,some 123,some 124,some 125,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 87]
  | 34 => [some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 127,some 122,some 123,some 124,some 125,some 126,none,none,none,none,none,none,none,none,none,none,none,none,none,some 88]
  | 35 => [some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 128,some 122,some 123,some 124,some 125,some 126,some 127,none,none,none,none,none,none,none,none,none,none,none,none]
  | 36 => [some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 129,some 122,some 123,some 124,some 125,some 126,some 127,some 128,none,none,none,none,none,none,none,none,none,none,none]
  | 37 => [some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 130,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,none,none,none,none,none,none,none,none,none,none]
  | 38 => [some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 131,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,none,none,none,none,none,none,none,none,none]
  | 39 => [some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 132,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,none,none,none,none,none,none,none,none]
  | 40 => [some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 133,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,none,none,none,none,none,none,none]
  | 41 => [some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 135,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,none,none,none,none,none,some 53]
  | 42 => [some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 139,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 135,none,some 52]
  | 43 => [some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 136,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 135,some 49]
  | 44 => [some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 137,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 135,some 50]
  | 45 => [some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 138,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 135,some 51]
  | 46 => [some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 134,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 48]
  | 47 => [some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 89,none,none,none,none]
  | 48 => [some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 90,some 89,none,none,none]
  | 49 => [some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 92,some 89,some 90,none]
  | 50 => [some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 91,some 89,some 90]
  | 51 => [some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 46]
  | 52 => [some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 47]
  | _ => []

def donorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,13,17,14,15,17] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[29,30,31,32,33,34,35,36,37,38,39,40,41,42,47,48,49] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R4

