import PairedPhysical188
import PairedOrdinaryThird1187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Paired187.Ordinary
noncomputable section

def rawReceipt1 (s : Fin 45) : List (Option ℕ) := match s.val with
  | 0 => [some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 606]
  | 1 => [some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 646,some 645,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 607]
  | 2 => [some 106,some 107,some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 647,some 645,some 646,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 608]
  | 3 => [some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 648,some 645,some 646,some 647,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 609]
  | 4 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 649,some 645,some 646,some 647,some 648,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 610]
  | 5 => [some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 650,some 645,some 646,some 647,some 648,some 649,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 611]
  | 6 => [some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 651,some 645,some 646,some 647,some 648,some 649,some 650,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 612]
  | 7 => [some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 652,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 613]
  | 8 => [some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 653,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 614]
  | 9 => [some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 654,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 629]
  | 10 => [some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 655,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 656,some 657,some 658,some 659,some 660,some 661,some 630]
  | 11 => [some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 656,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 657,some 658,some 659,some 660,some 661,some 631]
  | 12 => [some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 673,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 632]
  | 13 => [some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 674,some 673,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 633]
  | 14 => [some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 675,some 673,some 674,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 634]
  | 15 => [some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 676,some 673,some 674,some 675,none,none,none,none,none,none,none,none,none,none,none,none,none,some 635]
  | 16 => [some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 677,some 673,some 674,some 675,some 676,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 678,some 673,some 674,some 675,some 676,some 677,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 657,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 618,some 615,some 617]
  | 19 => [some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 658,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 619,some 615,some 617]
  | 20 => [some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 659,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 620,some 615,some 617]
  | 21 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 660,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 621,some 615,some 617]
  | 22 => [some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 661,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 622,some 615,some 617]
  | 23 => [some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 662,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 623,some 615,some 617]
  | 24 => [some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 663,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 624,some 615,some 617]
  | 25 => [some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 664,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 625,some 615,some 617]
  | 26 => [some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 665,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 626,some 615,some 617]
  | 27 => [some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 666,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 627,some 615,some 617]
  | 28 => [some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 667,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 628,some 615,some 617]
  | 29 => [some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 668,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 616,some 615]
  | 30 => [some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 669,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 602]
  | 31 => [some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 670,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 603]
  | 32 => [some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 671,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 604]
  | 33 => [some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 672,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 605]
  | 34 => [some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 685,some 673,some 674,some 675,some 676,some 677,some 678,none,none,none,none,some 617,some 615,some 618]
  | 35 => [some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 688,some 673,some 674,some 675,some 676,some 677,some 678,some 685,none,some 615,some 616,some 617,some 618]
  | 36 => [some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 686,some 673,some 674,some 675,some 676,some 677,some 678,some 685,some 643,some 636,some 637,some 638,some 639,some 640,some 641,some 642,none,none]
  | 37 => [some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 687,some 673,some 674,some 675,some 676,some 677,some 678,some 685,some 644,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,none]
  | 38 => [some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 679,some 673,some 674,some 675,some 676,some 677,some 678,some 637,some 636,none,none,none,none,none,none,none,none]
  | 39 => [some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 680,some 673,some 674,some 675,some 676,some 677,some 678,some 638,some 636,some 637,none,none,none,none,none,none,none]
  | 40 => [some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 681,some 673,some 674,some 675,some 676,some 677,some 678,some 639,some 636,some 637,some 638,none,none,none,none,none,none]
  | 41 => [some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 682,some 673,some 674,some 675,some 676,some 677,some 678,some 640,some 636,some 637,some 638,some 639,none,none,none,none,none]
  | 42 => [some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 683,some 673,some 674,some 675,some 676,some 677,some 678,some 641,some 636,some 637,some 638,some 639,some 640,none,none,none,none]
  | 43 => [some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 684,some 673,some 674,some 675,some 676,some 677,some 678,some 642,some 636,some 637,some 638,some 639,some 640,some 641,none,none,none]
  | 44 => [some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 636,none,none,none,none,none,none,none,none,none]
  | _ => []

def unitSlots1 (s : Fin 28) : Fin 45 :=
  (#[0,1,2,3,4,5,6,7,8,9,10,11,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] : Array (Fin 45))[s.val]!

theorem thirdLength1 (s : Fin 45) : (labels1 s).length=28 := (checks1 s).1

set_option maxHeartbeats 1600000 in
theorem rawCheck1 (s : Fin 45) : (rawReceipt1 s).length=28 ∧
    ((rawReceipt1 s).zip (labels1 s)).all (checkRaw188 1)=true := by
  fin_cases s <;> decide +kernel

abbrev rawMiddle1 := rawMiddle188 1 rawReceipt1 labels1 rawCheck1

theorem raw_origin1 (y : ListOf 689 71) (z : ListOf 689 131)
    (H : ∀ i, Matrix (Fin 71) (Fin (71-mass i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab roster i)) (H i))
    (hP : ∀ i (j : Fin (71-mass (next i)) ↪ Fin (mass i)),
      (((labels y (lab roster i))*H (next i)).submatrix j id).det≠0)
    (s : Fin 45) (j : Fin 28) {m : Fin 689} (hm : rawMiddle1 s j=some m) :
    box (axis (1:Fin 16)) (y m) (z (mark1 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) y z :=
  raw_origin188 1 rawReceipt1 labels1 mark1 rawCheck1
    thirdLength1 mark1_readback y z H hH hP s j hm

#print axioms rawCheck1
#print axioms raw_origin1
end
end RectangularH3.SmallWide.Paired186.Ordinary
