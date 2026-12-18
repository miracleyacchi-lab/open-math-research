import PairedPhysical188
import PairedOrdinaryThird3187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Paired187.Ordinary
noncomputable section

def rawReceipt3 (s : Fin 45) : List (Option ℕ) := match s.val with
  | 0 => [some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 2]
  | 1 => [some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 44,some 43,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 3]
  | 2 => [some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 45,some 43,some 44,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 4]
  | 3 => [some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 46,some 43,some 44,some 45,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 5]
  | 4 => [some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 47,some 43,some 44,some 45,some 46,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 6]
  | 5 => [some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 48,some 43,some 44,some 45,some 46,some 47,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 7]
  | 6 => [some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 49,some 43,some 44,some 45,some 46,some 47,some 48,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 8]
  | 7 => [some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 50,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 9]
  | 8 => [some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 51,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 10]
  | 9 => [some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 52,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 53,some 54,some 55,some 56,some 57,some 58,some 11]
  | 10 => [some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 53,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 54,some 55,some 56,some 57,some 58,some 28]
  | 11 => [some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 54,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 55,some 56,some 57,some 58,some 29]
  | 12 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 71,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 30]
  | 13 => [some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 72,some 71,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 31]
  | 14 => [some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 73,some 71,some 72,none,none,none,none,none,none,none,none,none,none,none,none,none,some 32]
  | 15 => [some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 74,some 71,some 72,some 73,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 75,some 71,some 72,some 73,some 74,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 56,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 57,some 58,some 1]
  | 18 => [some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 57,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 15,some 12,some 13,some 14]
  | 19 => [some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 58,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 16,some 12,some 13,some 14]
  | 20 => [some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 59,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 17,some 12,some 13,some 14]
  | 21 => [some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 60,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 18,some 12,some 13,some 14]
  | 22 => [some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 61,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 19,some 12,some 13,some 14]
  | 23 => [some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 62,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 20,some 12,some 13,some 14]
  | 24 => [some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 63,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 21,some 12,some 13,some 14]
  | 25 => [some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 64,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 22,some 12,some 13,some 14]
  | 26 => [some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 65,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 23,some 12,some 13,some 14]
  | 27 => [some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 66,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 24,some 12,some 13,some 14]
  | 28 => [some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 67,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 25,some 12,some 13,some 14]
  | 29 => [some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 68,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 26,some 12,some 13,some 14]
  | 30 => [some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 69,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 27,some 12,some 13,some 14]
  | 31 => [some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 70,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 0]
  | 32 => [some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 55,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 14,some 12,some 13,some 15]
  | 33 => [some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 76,some 71,some 72,some 73,some 74,some 75,some 35,some 33,some 34,none,none,none,none,none,none,none,none]
  | 34 => [some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 77,some 71,some 72,some 73,some 74,some 75,some 36,some 33,some 34,some 35,none,none,none,none,none,none,none]
  | 35 => [some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 78,some 71,some 72,some 73,some 74,some 75,some 37,some 33,some 34,some 35,some 36,none,none,none,none,none,none]
  | 36 => [some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 79,some 71,some 72,some 73,some 74,some 75,some 38,some 33,some 34,some 35,some 36,some 37,none,none,none,none,none]
  | 37 => [some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 80,some 71,some 72,some 73,some 74,some 75,some 39,some 33,some 34,some 35,some 36,some 37,some 38,none,none,none,none]
  | 38 => [some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 81,some 71,some 72,some 73,some 74,some 75,some 40,some 33,some 34,some 35,some 36,some 37,some 38,some 39,none,none,none]
  | 39 => [some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 82,some 71,some 72,some 73,some 74,some 75,some 41,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40]
  | 40 => [some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 83,some 71,some 72,some 73,some 74,some 75,some 42,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40]
  | 41 => [some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 84,some 71,some 72,some 73,some 74,some 75,some 12,some 13,some 14,some 15]
  | 42 => [some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 85,some 71,some 72,some 73,some 74,some 75,some 13,some 12,some 14,some 15]
  | 43 => [some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 33,none,none,none,none,none,none,none,none,none,none]
  | 44 => [some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 34,some 33,none,none,none,none,none,none,none,none,none]
  | _ => []

def unitSlots3 (s : Fin 32) : Fin 45 :=
  (#[0,1,2,3,4,5,6,7,8,9,10,11,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,39,40,41,42] : Array (Fin 45))[s.val]!

theorem thirdLength3 (s : Fin 45) : (labels3 s).length=28 := (checks3 s).1

set_option maxHeartbeats 1600000 in
theorem rawCheck3 (s : Fin 45) : (rawReceipt3 s).length=28 ∧
    ((rawReceipt3 s).zip (labels3 s)).all (checkRaw188 3)=true := by
  fin_cases s <;> decide +kernel

abbrev rawMiddle3 := rawMiddle188 3 rawReceipt3 labels3 rawCheck3

theorem raw_origin3 (y : ListOf 689 71) (z : ListOf 689 131)
    (H : ∀ i, Matrix (Fin 71) (Fin (71-mass i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab roster i)) (H i))
    (hP : ∀ i (j : Fin (71-mass (next i)) ↪ Fin (mass i)),
      (((labels y (lab roster i))*H (next i)).submatrix j id).det≠0)
    (s : Fin 45) (j : Fin 28) {m : Fin 689} (hm : rawMiddle3 s j=some m) :
    box (axis (3:Fin 16)) (y m) (z (mark3 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) y z :=
  raw_origin188 3 rawReceipt3 labels3 mark3 rawCheck3
    thirdLength3 mark3_readback y z H hH hP s j hm

#print axioms rawCheck3
#print axioms raw_origin3
end
end RectangularH3.SmallWide.Paired186.Ordinary
