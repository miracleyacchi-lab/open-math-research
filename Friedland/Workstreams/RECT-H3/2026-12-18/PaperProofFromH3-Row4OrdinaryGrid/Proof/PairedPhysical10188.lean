import PairedPhysical188
import PairedOrdinaryThird10187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Paired187.Ordinary
noncomputable section

def rawReceipt10 (s : Fin 45) : List (Option ℕ) := match s.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 317,some 315]
  | 1 => [some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 345,some 344,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 318,some 315]
  | 2 => [some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 346,some 344,some 345,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 319,some 315]
  | 3 => [some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 347,some 344,some 345,some 346,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 320,some 315]
  | 4 => [some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 348,some 344,some 345,some 346,some 347,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 321,some 315]
  | 5 => [some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 349,some 344,some 345,some 346,some 347,some 348,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 322,some 315]
  | 6 => [some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 350,some 344,some 345,some 346,some 347,some 348,some 349,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 323,some 315]
  | 7 => [some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 351,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 324,some 315]
  | 8 => [some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 352,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 325,some 315]
  | 9 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 353,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 354,some 355,some 356,some 357,some 358,some 359,some 326,some 315]
  | 10 => [some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 354,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 355,some 356,some 357,some 358,some 359,some 327,some 315]
  | 11 => [some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 355,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 356,some 357,some 358,some 359,some 328,some 315]
  | 12 => [some 120,some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 356,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 357,some 358,some 359,some 301]
  | 13 => [some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 357,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 358,some 359,some 302]
  | 14 => [some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 358,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 359,some 303]
  | 15 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 359,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 304]
  | 16 => [some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 360,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 305]
  | 17 => [some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 361,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 306]
  | 18 => [some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 362,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 307]
  | 19 => [some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 363,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 308]
  | 20 => [some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 364,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 309]
  | 21 => [some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 365,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 310]
  | 22 => [some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 366,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 311]
  | 23 => [some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 367,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 312]
  | 24 => [some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 368,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 313]
  | 25 => [some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 369,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 314]
  | 26 => [some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 370,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 329]
  | 27 => [some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 371,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 330]
  | 28 => [some 296,some 297,some 298,some 299,some 300,some 473,some 474,some 475,some 476,some 477,some 478,some 372,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 331]
  | 29 => [some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 373,some 372,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 332]
  | 30 => [some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 374,some 372,some 373,none,none,none,none,none,none,none,none,none,none,none,none,none,some 333]
  | 31 => [some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 375,some 372,some 373,some 374,none,none,none,none,none,none,none,none,none,none,none,none,some 334]
  | 32 => [some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 376,some 372,some 373,some 374,some 375,none,none,none,none,none,none,none,none,none,none,none,some 335]
  | 33 => [some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 377,some 372,some 373,some 374,some 375,some 376,none,none,none,none,none,none,none,none,none,none,some 336]
  | 34 => [some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 378,some 372,some 373,some 374,some 375,some 376,some 377,none,none,none,none,none,none,none,none,none]
  | 35 => [some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 379,some 372,some 373,some 374,some 375,some 376,some 377,some 378,none,none,none,none,none,none,none,none]
  | 36 => [some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 386,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,none,some 316,some 315]
  | 37 => [some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 380,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 339,some 337,some 338,none,none,none,none,none]
  | 38 => [some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 381,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 340,some 337,some 338,some 339,none,none,none,none]
  | 39 => [some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 382,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 341,some 337,some 338,some 339,some 340,none,none,none]
  | 40 => [some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 383,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 343,some 337,some 338,some 339,some 340,some 341,none]
  | 41 => [some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 384,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 342,some 337,some 338,some 339,some 340,some 341]
  | 42 => [some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 385,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 315,some 316]
  | 43 => [some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 337,none,none,none,none,none,none,none]
  | 44 => [some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 338,some 337,none,none,none,none,none,none]
  | _ => []

def unitSlots10 (s : Fin 30) : Fin 45 :=
  (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,41,42] : Array (Fin 45))[s.val]!

theorem thirdLength10 (s : Fin 45) : (labels10 s).length=28 := (checks10 s).1

set_option maxHeartbeats 1600000 in
theorem rawCheck10 (s : Fin 45) : (rawReceipt10 s).length=28 ∧
    ((rawReceipt10 s).zip (labels10 s)).all (checkRaw188 10)=true := by
  fin_cases s <;> decide +kernel

abbrev rawMiddle10 := rawMiddle188 10 rawReceipt10 labels10 rawCheck10

theorem raw_origin10 (y : ListOf 689 71) (z : ListOf 689 131)
    (H : ∀ i, Matrix (Fin 71) (Fin (71-mass i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab roster i)) (H i))
    (hP : ∀ i (j : Fin (71-mass (next i)) ↪ Fin (mass i)),
      (((labels y (lab roster i))*H (next i)).submatrix j id).det≠0)
    (s : Fin 45) (j : Fin 28) {m : Fin 689} (hm : rawMiddle10 s j=some m) :
    box (axis (10:Fin 16)) (y m) (z (mark10 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) y z :=
  raw_origin188 10 rawReceipt10 labels10 mark10 rawCheck10
    thirdLength10 mark10_readback y z H hH hP s j hm

#print axioms rawCheck10
#print axioms raw_origin10
end
end RectangularH3.SmallWide.Paired186.Ordinary
