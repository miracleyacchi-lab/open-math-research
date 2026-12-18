import PairedPhysical188
import PairedOrdinaryThird6187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Paired187.Ordinary
noncomputable section

def rawReceipt6 (s : Fin 45) : List (Option ℕ) := match s.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 131]
  | 1 => [some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 173,some 172,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 132]
  | 2 => [some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 174,some 172,some 173,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 133]
  | 3 => [some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 175,some 172,some 173,some 174,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 134]
  | 4 => [some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 176,some 172,some 173,some 174,some 175,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 135]
  | 5 => [some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 177,some 172,some 173,some 174,some 175,some 176,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 136]
  | 6 => [some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 178,some 172,some 173,some 174,some 175,some 176,some 177,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 137]
  | 7 => [some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 179,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 138]
  | 8 => [some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 180,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 139]
  | 9 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 181,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 182,some 183,some 184,some 185,some 186,some 187,some 140]
  | 10 => [some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 182,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 183,some 184,some 185,some 186,some 187,some 141]
  | 11 => [some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 301,some 302,some 303,some 183,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 184,some 185,some 186,some 187,some 157]
  | 12 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 184,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 185,some 186,some 187,some 158]
  | 13 => [some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 200,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 159]
  | 14 => [some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 201,some 200,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 160]
  | 15 => [some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 202,some 200,some 201,none,none,none,none,none,none,none,none,none,none,none,none,none,some 161]
  | 16 => [some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 203,some 200,some 201,some 202,none,none,none,none,none,none,none,none,none,none,none,none,some 162]
  | 17 => [some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 204,some 200,some 201,some 202,some 203,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 205,some 200,some 201,some 202,some 203,some 204,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 207,some 200,some 201,some 202,some 203,some 204,some 205,none,none,none,none,none,none,none,none,some 130]
  | 20 => [some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 185,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 143,some 142,some 144]
  | 21 => [some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 186,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 144,some 142,some 143]
  | 22 => [some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 187,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 145,some 142,some 143]
  | 23 => [some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 188,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 146,some 142,some 143]
  | 24 => [some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 189,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 147,some 142,some 143]
  | 25 => [some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 190,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 148,some 142,some 143]
  | 26 => [some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 191,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 149,some 142,some 143]
  | 27 => [some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 192,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 150,some 142,some 143]
  | 28 => [some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 193,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 151,some 142,some 143]
  | 29 => [some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 194,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 152,some 142,some 143]
  | 30 => [some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 195,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 153,some 142,some 143]
  | 31 => [some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 196,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 154,some 142,some 143]
  | 32 => [some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 197,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 155,some 142,some 143]
  | 33 => [some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 198,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 156,some 142,some 143]
  | 34 => [some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 199,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 129]
  | 35 => [some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 208,some 200,some 201,some 202,some 203,some 204,some 205,some 207,some 166,some 163,some 164,some 165,none,none,none,none,none,none]
  | 36 => [some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 209,some 200,some 201,some 202,some 203,some 204,some 205,some 207,some 167,some 163,some 164,some 165,some 166,none,none,none,none,none]
  | 37 => [some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 210,some 200,some 201,some 202,some 203,some 204,some 205,some 207,some 168,some 163,some 164,some 165,some 166,some 167,none,none,none,none]
  | 38 => [some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 211,some 200,some 201,some 202,some 203,some 204,some 205,some 207,some 169,some 163,some 164,some 165,some 166,some 167,some 168,none,none,none]
  | 39 => [some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 212,some 200,some 201,some 202,some 203,some 204,some 205,some 207,some 171,some 163,some 164,some 165,some 166,some 167,some 168,some 169,none]
  | 40 => [some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 213,some 200,some 201,some 202,some 203,some 204,some 205,some 207,some 170,some 163,some 164,some 165,some 166,some 167,some 168,some 169]
  | 41 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 214,some 200,some 201,some 202,some 203,some 204,some 205,some 207,some 142,some 143,some 144]
  | 42 => [some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 206,some 200,some 201,some 202,some 203,some 204,some 205,some 165,some 163,some 164,none,none,none,none,none,none,none]
  | 43 => [some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 163,none,none,none,none,none,none,none,none,none]
  | 44 => [some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 164,some 163,none,none,none,none,none,none,none,none]
  | _ => []

def unitSlots6 (s : Fin 30) : Fin 45 :=
  (#[0,1,2,3,4,5,6,7,8,9,10,11,12,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,40,41] : Array (Fin 45))[s.val]!

theorem thirdLength6 (s : Fin 45) : (labels6 s).length=28 := (checks6 s).1

set_option maxHeartbeats 1600000 in
theorem rawCheck6 (s : Fin 45) : (rawReceipt6 s).length=28 ∧
    ((rawReceipt6 s).zip (labels6 s)).all (checkRaw188 6)=true := by
  fin_cases s <;> decide +kernel

abbrev rawMiddle6 := rawMiddle188 6 rawReceipt6 labels6 rawCheck6

theorem raw_origin6 (y : ListOf 689 71) (z : ListOf 689 131)
    (H : ∀ i, Matrix (Fin 71) (Fin (71-mass i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab roster i)) (H i))
    (hP : ∀ i (j : Fin (71-mass (next i)) ↪ Fin (mass i)),
      (((labels y (lab roster i))*H (next i)).submatrix j id).det≠0)
    (s : Fin 45) (j : Fin 28) {m : Fin 689} (hm : rawMiddle6 s j=some m) :
    box (axis (6:Fin 16)) (y m) (z (mark6 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) y z :=
  raw_origin188 6 rawReceipt6 labels6 mark6 rawCheck6
    thirdLength6 mark6_readback y z H hH hP s j hm

#print axioms rawCheck6
#print axioms raw_origin6
end
end RectangularH3.SmallWide.Paired186.Ordinary
