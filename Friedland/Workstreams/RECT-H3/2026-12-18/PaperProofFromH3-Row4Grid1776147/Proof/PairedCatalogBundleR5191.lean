import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R5
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 111]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 141,some 140,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 112]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 142,some 140,some 141,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 113]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 143,some 140,some 141,some 142,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 114]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 144,some 140,some 141,some 142,some 143,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 115]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 145,some 140,some 141,some 142,some 143,some 144,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 116]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 146,some 140,some 141,some 142,some 143,some 144,some 145,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 117]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 147,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 118]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 148,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 119]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 149,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 120]
  | 10 => [some 90,some 91,some 92,some 281,some 282,some 283,some 284,some 285,some 286,some 150,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 121]
  | 11 => [some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 151,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 122]
  | 12 => [some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 152,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 153,some 154,some 155,some 156,some 157,some 158,some 123]
  | 13 => [some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 153,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 154,some 155,some 156,some 157,some 158,some 124]
  | 14 => [some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 154,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 155,some 156,some 157,some 158,some 125]
  | 15 => [some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 155,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 156,some 157,some 158,some 126]
  | 16 => [some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 156,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 157,some 158,some 127]
  | 17 => [some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 169,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 128]
  | 18 => [some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 170,some 169,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 129]
  | 19 => [some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 171,some 169,some 170,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 130]
  | 20 => [some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 172,some 169,some 170,some 171,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 131]
  | 21 => [some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 173,some 169,some 170,some 171,some 172,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 132]
  | 22 => [some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 174,some 169,some 170,some 171,some 172,some 173,none,none,none,none,none,none,none,none,none,none,none,none,none,some 133]
  | 23 => [some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 175,some 169,some 170,some 171,some 172,some 173,some 174,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 176,some 169,some 170,some 171,some 172,some 173,some 174,some 175,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 177,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,none,none,none,none,none,none,none,none,none,none]
  | 26 => [some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 178,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,none,none,none,none,none,none,none,none,none]
  | 27 => [some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 179,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,none,none,none,none,none,none,none,none]
  | 28 => [some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 180,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,none,none,none,none,none,none,none]
  | 29 => [some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 157,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 98]
  | 30 => [some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 158,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 99]
  | 31 => [some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 159,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 100]
  | 32 => [some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 160,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 101]
  | 33 => [some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 161,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 102]
  | 34 => [some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 162,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 103]
  | 35 => [some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 163,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 104]
  | 36 => [some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 164,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 105]
  | 37 => [some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 165,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 106]
  | 38 => [some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 166,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 107]
  | 39 => [some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 167,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 108]
  | 40 => [some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 168,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 109]
  | 41 => [some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 182,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,none,none,none,none,none,some 110]
  | 42 => [some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 183,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 182,some 94]
  | 43 => [some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 184,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 182,some 95]
  | 44 => [some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 185,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 182,some 96]
  | 45 => [some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 186,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 182,some 97]
  | 46 => [some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 181,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 93]
  | 47 => [some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 134,none,none,none,none,none,none]
  | 48 => [some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 136,some 134,none,none,none,none]
  | 49 => [some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 137,some 134,some 136,none,none,none]
  | 50 => [some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 138,some 134,some 136,some 137,none,none]
  | 51 => [some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 139,some 134,some 136,some 137,some 138]
  | 52 => [some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 135,some 134]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,140,140,140,140,140,140,140,140,140,140,140,140,140,140,140,140,140,140,140,111]
  | 1 => [9,10,11,12,13,14,15,16,17,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,112]
  | 2 => [18,19,20,21,22,23,24,25,26,142,142,142,142,142,142,142,142,142,142,142,142,142,142,142,142,142,142,142,113]
  | 3 => [27,28,29,30,31,32,33,34,35,143,143,143,143,143,143,143,143,143,143,143,143,143,143,143,143,143,143,143,114]
  | 4 => [36,37,38,39,40,41,42,43,44,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,115]
  | 5 => [45,46,47,48,49,50,51,52,53,145,145,145,145,145,145,145,145,145,145,145,145,145,145,145,145,145,145,145,116]
  | 6 => [54,55,56,57,58,59,60,61,62,146,146,146,146,146,146,146,146,146,146,146,146,146,146,146,146,146,146,146,117]
  | 7 => [63,64,65,66,67,68,69,70,71,147,147,147,147,147,147,147,147,147,147,147,147,147,147,147,147,147,147,147,118]
  | 8 => [72,73,74,75,76,77,78,79,80,148,148,148,148,148,148,148,148,148,148,148,148,148,148,148,148,148,148,148,119]
  | 9 => [81,82,83,84,85,86,87,88,89,149,149,149,149,149,149,149,149,149,149,149,149,149,149,149,149,149,149,149,120]
  | 10 => [90,91,92,281,282,283,284,285,286,150,150,150,150,150,150,150,150,150,150,150,150,150,150,150,150,150,150,150,121]
  | 11 => [287,288,289,290,291,292,293,294,295,151,151,151,151,151,151,151,151,151,151,151,151,151,151,151,151,151,151,151,122]
  | 12 => [296,297,298,299,300,301,302,303,304,152,152,152,152,152,152,152,152,152,152,152,152,152,152,152,152,152,152,152,123]
  | 13 => [305,306,307,308,309,310,311,312,313,153,153,153,153,153,153,153,153,153,153,153,153,153,153,153,153,153,153,153,124]
  | 14 => [314,315,316,317,318,319,320,321,322,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,125]
  | 15 => [323,324,325,326,327,328,329,330,331,155,155,155,155,155,155,155,155,155,155,155,155,155,155,155,155,155,155,155,126]
  | 16 => [332,333,334,335,336,337,338,339,340,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,127]
  | 17 => [341,342,343,344,345,346,347,348,349,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,128]
  | 18 => [350,351,352,353,354,355,356,357,358,170,170,170,170,170,170,170,170,170,170,170,170,170,170,170,170,170,170,170,129]
  | 19 => [359,360,361,362,363,364,365,366,367,171,171,171,171,171,171,171,171,171,171,171,171,171,171,171,171,171,171,171,130]
  | 20 => [368,369,370,371,372,373,374,375,376,172,172,172,172,172,172,172,172,172,172,172,172,172,172,172,172,172,172,172,131]
  | 21 => [377,378,379,380,381,382,383,384,385,173,173,173,173,173,173,173,173,173,173,173,173,173,173,173,173,173,173,173,132]
  | 22 => [386,387,388,389,390,391,392,393,394,174,174,174,174,174,174,174,174,174,174,174,174,174,174,174,174,174,174,174,133]
  | 23 => [395,396,397,398,399,400,401,402,403,404,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175]
  | 24 => [405,406,407,408,409,410,411,412,413,414,176,176,176,176,176,176,176,176,176,176,176,176,176,176,176,176,176,176,176]
  | 25 => [415,416,417,418,419,420,421,422,423,424,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177]
  | 26 => [425,426,427,428,429,430,431,432,433,434,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178]
  | 27 => [435,436,437,438,439,440,441,442,443,444,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179]
  | 28 => [445,446,447,448,449,450,451,452,453,454,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180]
  | 29 => [455,456,457,458,459,460,461,462,463,464,157,157,157,157,157,157,157,157,157,157,157,157,157,157,157,157,157,157,98]
  | 30 => [465,466,467,468,469,470,471,472,473,474,158,158,158,158,158,158,158,158,158,158,158,158,158,158,158,158,158,158,99]
  | 31 => [475,476,477,478,479,480,481,482,483,484,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,100]
  | 32 => [485,486,487,488,489,490,491,492,493,494,160,160,160,160,160,160,160,160,160,160,160,160,160,160,160,160,160,160,101]
  | 33 => [495,496,497,498,499,500,501,502,503,504,161,161,161,161,161,161,161,161,161,161,161,161,161,161,161,161,161,161,102]
  | 34 => [505,506,507,508,509,510,511,512,513,514,162,162,162,162,162,162,162,162,162,162,162,162,162,162,162,162,162,162,103]
  | 35 => [515,516,517,518,519,520,521,522,523,524,163,163,163,163,163,163,163,163,163,163,163,163,163,163,163,163,163,163,104]
  | 36 => [525,526,527,528,529,530,531,532,533,534,164,164,164,164,164,164,164,164,164,164,164,164,164,164,164,164,164,164,105]
  | 37 => [535,536,537,538,539,540,541,542,543,544,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,106]
  | 38 => [545,546,547,548,549,550,551,552,553,554,166,166,166,166,166,166,166,166,166,166,166,166,166,166,166,166,166,166,107]
  | 39 => [555,556,557,558,559,560,561,562,563,564,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,108]
  | 40 => [565,566,567,568,569,570,571,572,573,574,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,109]
  | 41 => [575,576,577,578,579,580,581,582,583,584,182,182,182,182,182,182,182,182,182,182,182,182,182,182,182,182,182,182,110]
  | 42 => [585,586,587,588,589,590,591,592,593,594,595,596,597,598,183,183,183,183,183,183,183,183,183,183,183,183,183,183,94]
  | 43 => [599,600,601,602,603,604,605,606,607,608,609,610,611,612,184,184,184,184,184,184,184,184,184,184,184,184,184,184,95]
  | 44 => [613,614,615,616,617,618,619,620,621,622,623,624,625,626,185,185,185,185,185,185,185,185,185,185,185,185,185,185,96]
  | 45 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,186,186,186,186,186,186,186,186,186,186,186,186,186,186,97]
  | 46 => [641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,181,181,181,181,181,181,181,181,181,181,181,181,181,93]
  | 47 => [656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,134,134,134,134,134,134,134]
  | 48 => [678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,136,136,136,136,136,136]
  | 49 => [701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,137,137,137,137,137,137]
  | 50 => [724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,138,138,138,138,138,138]
  | 51 => [747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,139,139,139,139,139]
  | 52 => [771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,135,135]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,54057770460206460624563376712,805331615377891627560983404,20101476354715088928369553537,3752811797217027160733201553,38965267004500901944490746180,28904605522973544622322493536,52686392251044963928,0,0,0,0,0,13813838851070510940777611264,15091078574145583645199217355,17606258336484885790555689804,20121438023902586009953297294,22636310832438797501840032784,23894207742397181109195056274,26409387504754493255014499604,28924567265941155370740835669,31420097187576556500994061783,32697336910648488302121162329,35212511875681691253364074138,36470106554185171203408381724,38985286315371547446111496093,41480816237006948576364722143,42758055960078880377491822689,45273230925112083328734734498,46530825603615563278779042084,49046005364801939521482156453,51541535286437340651735382503,52818775009509272452862483049,54076364890688357335307037354,55333954771867156414521588459,56591544653045955423959960364,57849134534224754433381297069,59106724415403553442802629615,60364314296582352451133176815,61621899380436470451212061744,61621904177761151461645294705,62879494058939950471066360945,64137083938947527634538146994,64137083940118749480487959795,65394673821297548489909288179,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (5 : Fin 17) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 53) : thirdData.check start 798 29 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 53) (j : Fin 29) : Fin 798 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 53) (j : Fin 29) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 53) : (thirdLabels i).length=29 := (thirdChecks i).1

theorem third (T : Fin 94 ⊕ Fin 53 ≃ Fin 147) :
    ∃ q : RawVar 798 147 → ℂ,
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 5)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 5))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R5


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R5
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (5 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (5 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (5 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (5 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R5


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R5

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨140,187,234,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[341,342,343,344,345,346,347,348,349,128],[]⟩
  | 1 => ⟨140,187,234,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[350,351,352,353,354,355,356,357,358,129],[]⟩
  | 2 => ⟨140,187,234,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[359,360,361,362,363,364,365,366,367,130],[]⟩
  | 3 => ⟨140,187,234,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[368,369,370,371,372,373,374,375,376,131],[]⟩
  | 4 => ⟨140,187,234,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[377,378,379,380,381,382,383,384,385,132],[]⟩
  | 5 => ⟨140,187,234,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[386,387,388,389,390,391,392,393,394,133],[]⟩
  | 6 => ⟨140,187,234,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[395,396,397,398,399,400,401,402,403,404],[]⟩
  | 7 => ⟨140,187,234,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[405,406,407,408,409,410,411,412,413,414],[]⟩
  | 8 => ⟨140,187,234,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[415,416,417,418,419,420,421,422,423,424],[]⟩
  | 9 => ⟨140,187,234,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16,17],[425,426,427,428,429,430,431,432,433,434],[]⟩
  | 10 => ⟨140,187,234,29,[39,29,30,31,32,33,34,35,36,37,38],[10,11,12,13,14,15,16,17],[435,436,437,438,439,440,441,442,443,444],[]⟩
  | 11 => ⟨140,187,234,29,[40,29,30,31,32,33,34,35,36,37,38,39],[11,12,13,14,15,16,17],[445,446,447,448,449,450,451,452,453,454],[]⟩
  | 12 => ⟨140,187,234,29,[42,29,30,31,32,33,34,35,36,37,38,39,40],[13,14,15,16,17],[575,576,577,578,579,580,581,582,583,584,110],[]⟩
  | 13 => ⟨93,140,234,29,[41],[12,13,14,15,16,17],[656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677],[]⟩
  | 14 => ⟨93,140,234,29,[43,41],[14,15,16,17],[678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700],[]⟩
  | 15 => ⟨93,140,234,29,[44,41,43],[15,16,17],[701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723],[]⟩
  | 16 => ⟨93,140,234,29,[45,41,43,44],[16,17],[724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746],[]⟩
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
  | 13 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 14 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 15 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 16 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R5.rawLabels i

def donorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[3,3,3,3,3,3,3,3,3,3,3,3,3,2,2,2,2] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,13,12,14,15,16] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[17,18,19,20,21,22,23,24,25,26,27,28,41,47,48,49,50] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R5



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R5
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R5
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,29,30,31,32,33,34,35,36,37,38,39,40,42,43,44,45,46,51,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R5.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,13,12,14,15,16] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 12,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inl 34,.inl 35] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,111]
  | 1 => [9,10,11,12,13,14,15,16,17,141,140,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,112]
  | 2 => [18,19,20,21,22,23,24,25,26,142,140,141,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,113]
  | 3 => [27,28,29,30,31,32,33,34,35,143,140,141,142,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,114]
  | 4 => [36,37,38,39,40,41,42,43,44,144,140,141,142,143,145,146,147,148,149,150,151,152,153,154,155,156,157,158,115]
  | 5 => [45,46,47,48,49,50,51,52,53,145,140,141,142,143,144,146,147,148,149,150,151,152,153,154,155,156,157,158,116]
  | 6 => [54,55,56,57,58,59,60,61,62,146,140,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,117]
  | 7 => [63,64,65,66,67,68,69,70,71,147,140,141,142,143,144,145,146,148,149,150,151,152,153,154,155,156,157,158,118]
  | 8 => [72,73,74,75,76,77,78,79,80,148,140,141,142,143,144,145,146,147,149,150,151,152,153,154,155,156,157,158,119]
  | 9 => [81,82,83,84,85,86,87,88,89,149,140,141,142,143,144,145,146,147,148,150,151,152,153,154,155,156,157,158,120]
  | 10 => [90,91,92,281,282,283,284,285,286,150,140,141,142,143,144,145,146,147,148,149,151,152,153,154,155,156,157,158,121]
  | 11 => [287,288,289,290,291,292,293,294,295,151,140,141,142,143,144,145,146,147,148,149,150,152,153,154,155,156,157,158,122]
  | 12 => [296,297,298,299,300,301,302,303,304,152,140,141,142,143,144,145,146,147,148,149,150,151,153,154,155,156,157,158,123]
  | 13 => [305,306,307,308,309,310,311,312,313,153,140,141,142,143,144,145,146,147,148,149,150,151,152,154,155,156,157,158,124]
  | 14 => [314,315,316,317,318,319,320,321,322,154,140,141,142,143,144,145,146,147,148,149,150,151,152,153,155,156,157,158,125]
  | 15 => [323,324,325,326,327,328,329,330,331,155,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,156,157,158,126]
  | 16 => [332,333,334,335,336,337,338,339,340,156,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,157,158,127]
  | 17 => [455,456,457,458,459,460,461,462,463,464,157,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,98]
  | 18 => [465,466,467,468,469,470,471,472,473,474,158,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,99]
  | 19 => [475,476,477,478,479,480,481,482,483,484,159,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,100]
  | 20 => [485,486,487,488,489,490,491,492,493,494,160,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,101]
  | 21 => [495,496,497,498,499,500,501,502,503,504,161,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,102]
  | 22 => [505,506,507,508,509,510,511,512,513,514,162,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,103]
  | 23 => [515,516,517,518,519,520,521,522,523,524,163,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,104]
  | 24 => [525,526,527,528,529,530,531,532,533,534,164,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,105]
  | 25 => [535,536,537,538,539,540,541,542,543,544,165,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,106]
  | 26 => [545,546,547,548,549,550,551,552,553,554,166,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,107]
  | 27 => [555,556,557,558,559,560,561,562,563,564,167,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,108]
  | 28 => [565,566,567,568,569,570,571,572,573,574,168,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,109]
  | 29 => [585,586,587,588,589,590,591,592,593,594,595,596,597,598,183,169,170,171,172,173,174,175,176,177,178,179,180,182,94]
  | 30 => [599,600,601,602,603,604,605,606,607,608,609,610,611,612,184,169,170,171,172,173,174,175,176,177,178,179,180,182,95]
  | 31 => [613,614,615,616,617,618,619,620,621,622,623,624,625,626,185,169,170,171,172,173,174,175,176,177,178,179,180,182,96]
  | 32 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,186,169,170,171,172,173,174,175,176,177,178,179,180,182,97]
  | 33 => [641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,181,169,170,171,172,173,174,175,176,177,178,179,180,93]
  | 34 => [747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,139,134,136,137,138]
  | 35 => [771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,135,134]
  | _ => []


abbrev frameR5 : MidFrames 76 mass := catalogFrames massFits massOverlap (5 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 5) (mass 5) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR5 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (5 : Fin 17)) :=
  listedUnitBlock (lab roster 5) (label_readback 5) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (5 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 5 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 5 := by
  fin_cases i <;> decide +kernel

def catalogBankR5 (i : Fin 17) : CatalogBank roster next frameR5 (5 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 5) (label_readback 5) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR5 : CatalogMiddle roster next frameR5 (5 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR5
  bank := catalogBankR5
  decode := middleDecode

private theorem bankCutoff (i : Fin 17) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 17) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 17) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 17) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 17) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 5 := by
  fin_cases i <;> decide +kernel

def maskR5 (i : Fin 17) : CatalogMaskTrace (middleR5.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR5.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR5.decode s = .inr i)
    (k : Fin (middleR5.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR5.bank i).order (.inl (.inr k))).val]! =
      start (middleR5.bank i).donor + coreWidth (middleR5.bank i).donor
        + (maskR5 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR5.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR5.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR5
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R5


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R5
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R5
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 36) (j : Fin 29) :
    some (unitBlockR5.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 17) (j : Fin 29) :
    ((catalogBankR5 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR5 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R5.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
    (middleR5.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR5,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR5,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR5 (s : Fin 53) (j : Fin 29) : R5.rawTag s j = middleR5.tag s j :=
  rawBands.tag_eq_of_readback 5 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR5.tag middleTagValue s j

#print axioms tagAgreeR5
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R5


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R5
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver5 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (5 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR5 tagAgreeR5 maskR5 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver5
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R5
