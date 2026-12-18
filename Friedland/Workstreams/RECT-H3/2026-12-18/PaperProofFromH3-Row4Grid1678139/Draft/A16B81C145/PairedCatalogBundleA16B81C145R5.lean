import PairedInputA16B81C145
import PairedInputA16B81C145Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R5
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 47) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 120]
  | 1 => [some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 147,some 146,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 121]
  | 2 => [some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 148,some 146,some 147,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 122]
  | 3 => [some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 149,some 146,some 147,some 148,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 123]
  | 4 => [some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 150,some 146,some 147,some 148,some 149,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 124]
  | 5 => [some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 151,some 146,some 147,some 148,some 149,some 150,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163]
  | 6 => [some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 152,some 146,some 147,some 148,some 149,some 150,some 151,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163]
  | 7 => [some 93,some 94,some 95,some 96,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 153,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163]
  | 8 => [some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 293,some 294,some 295,some 296,some 297,some 298,some 154,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163]
  | 9 => [some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 155,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163]
  | 10 => [some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 156,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 157,some 158,some 159,some 160,some 161,some 162,some 163]
  | 11 => [some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 157,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 158,some 159,some 160,some 161,some 162,some 163]
  | 12 => [some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 164,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 165,some 164,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 166,some 164,some 165,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 167,some 164,some 165,some 166,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 168,some 164,some 165,some 166,some 167,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 169,some 164,some 165,some 166,some 167,some 168,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 170,some 164,some 165,some 166,some 167,some 168,some 169,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 171,some 164,some 165,some 166,some 167,some 168,some 169,some 170,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 172,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,none,none,none,none,none,none,none,none,none]
  | 21 => [some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 176,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,none,none,none,none,none,some 119]
  | 22 => [some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 158,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 107]
  | 23 => [some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 159,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 108]
  | 24 => [some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 160,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 115]
  | 25 => [some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 161,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 116]
  | 26 => [some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 162,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 117]
  | 27 => [some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 163,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 118]
  | 28 => [some 591,some 592,some 593,some 173,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 104,some 193,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 194]
  | 29 => [some 594,some 595,some 596,some 174,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 105,some 194,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193]
  | 30 => [some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 175,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 106]
  | 31 => [some 618,some 619,some 620,some 621,some 622,some 623,some 125,none,none,none,none,none,none,none,some 190,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 191,some 192,some 193,some 194]
  | 32 => [some 624,some 625,some 626,some 627,some 628,some 629,some 126,some 125,none,none,none,none,none,none,some 191,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 192,some 193,some 194]
  | 33 => [some 630,some 631,some 632,some 633,some 634,some 635,some 127,some 125,some 126,none,none,none,none,none,some 192,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 193,some 194]
  | 34 => [some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 109,some 110,some 111,some 112,some 113,some 114,some 189,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 190,some 191,some 192,some 193,some 194]
  | 35 => [some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 111,some 109,some 112,some 113,some 114,some 185,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 36 => [some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 112,some 109,some 111,some 113,some 114,some 186,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 37 => [some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 113,some 109,some 111,some 112,some 114,some 187,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 38 => [some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 114,some 109,some 111,some 112,some 113,some 188,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 189,some 190,some 191,some 192,some 193,some 194]
  | 39 => [some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 110,some 109,some 184,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 40 => [some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 97,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 41 => [some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 98,some 178,some 177,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 42 => [some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 99,some 179,some 177,some 178,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 43 => [some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 100,some 180,some 177,some 178,some 179,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 44 => [some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 101,some 181,some 177,some 178,some 179,some 180,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 45 => [some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 102,some 182,some 177,some 178,some 179,some 180,some 181,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | 46 => [some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 103,some 183,some 177,some 178,some 179,some 180,some 181,some 182,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194]
  | _ => []

def thirdLabels (i : Fin 47) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,146,146,146,146,146,146,146,146,146,146,146,146,146,146,146,146,146,146,120]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,147,147,147,147,147,147,147,147,147,147,147,147,147,147,147,147,147,147,121]
  | 2 => [26,27,28,29,30,31,32,33,34,35,36,37,38,148,148,148,148,148,148,148,148,148,148,148,148,148,148,148,148,148,148,122]
  | 3 => [39,40,41,42,43,44,45,46,47,48,49,50,51,149,149,149,149,149,149,149,149,149,149,149,149,149,149,149,149,149,149,123]
  | 4 => [52,53,54,55,56,57,58,59,60,61,62,63,64,150,150,150,150,150,150,150,150,150,150,150,150,150,150,150,150,150,150,124]
  | 5 => [65,66,67,68,69,70,71,72,73,74,75,76,77,78,151,151,151,151,151,151,151,151,151,151,151,151,151,151,151,151,151,151]
  | 6 => [79,80,81,82,83,84,85,86,87,88,89,90,91,92,152,152,152,152,152,152,152,152,152,152,152,152,152,152,152,152,152,152]
  | 7 => [93,94,95,96,128,129,130,131,132,133,134,135,136,137,153,153,153,153,153,153,153,153,153,153,153,153,153,153,153,153,153,153]
  | 8 => [138,139,140,141,142,143,144,145,293,294,295,296,297,298,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154]
  | 9 => [299,300,301,302,303,304,305,306,307,308,309,310,311,312,155,155,155,155,155,155,155,155,155,155,155,155,155,155,155,155,155,155]
  | 10 => [313,314,315,316,317,318,319,320,321,322,323,324,325,326,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156]
  | 11 => [327,328,329,330,331,332,333,334,335,336,337,338,339,340,157,157,157,157,157,157,157,157,157,157,157,157,157,157,157,157,157,157]
  | 12 => [341,342,343,344,345,346,347,348,349,350,351,352,353,354,164,164,164,164,164,164,164,164,164,164,164,164,164,164,164,164,164,164]
  | 13 => [355,356,357,358,359,360,361,362,363,364,365,366,367,368,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165]
  | 14 => [369,370,371,372,373,374,375,376,377,378,379,380,381,382,166,166,166,166,166,166,166,166,166,166,166,166,166,166,166,166,166,166]
  | 15 => [383,384,385,386,387,388,389,390,391,392,393,394,395,396,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167]
  | 16 => [397,398,399,400,401,402,403,404,405,406,407,408,409,410,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168]
  | 17 => [411,412,413,414,415,416,417,418,419,420,421,422,423,424,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169]
  | 18 => [425,426,427,428,429,430,431,432,433,434,435,436,437,438,170,170,170,170,170,170,170,170,170,170,170,170,170,170,170,170,170,170]
  | 19 => [439,440,441,442,443,444,445,446,447,448,449,450,451,452,171,171,171,171,171,171,171,171,171,171,171,171,171,171,171,171,171,171]
  | 20 => [453,454,455,456,457,458,459,460,461,462,463,464,465,466,172,172,172,172,172,172,172,172,172,172,172,172,172,172,172,172,172,172]
  | 21 => [467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,176,176,176,176,176,176,176,176,176,176,176,176,176,176,176,119]
  | 22 => [483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,158,158,158,158,158,158,158,158,158,158,158,158,158,107]
  | 23 => [501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,159,159,159,159,159,159,159,159,159,159,159,159,159,108]
  | 24 => [519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,160,160,160,160,160,160,160,160,160,160,160,160,160,115]
  | 25 => [537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,161,161,161,161,161,161,161,161,161,161,161,161,161,116]
  | 26 => [555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,162,162,162,162,162,162,162,162,162,162,162,162,162,117]
  | 27 => [573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,163,163,163,163,163,163,163,163,163,163,163,163,163,118]
  | 28 => [591,592,593,173,173,173,173,173,173,173,173,173,173,104,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193]
  | 29 => [594,595,596,174,174,174,174,174,174,174,174,174,174,105,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194]
  | 30 => [597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,175,175,175,175,175,175,175,175,175,175,106]
  | 31 => [618,619,620,621,622,623,125,125,125,125,125,125,125,125,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190]
  | 32 => [624,625,626,627,628,629,126,126,126,126,126,126,126,126,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191]
  | 33 => [630,631,632,633,634,635,127,127,127,127,127,127,127,127,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192]
  | 34 => [636,637,638,639,640,641,642,643,109,109,109,109,109,109,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189]
  | 35 => [644,645,646,647,648,649,650,651,652,111,111,111,111,111,185,185,185,185,185,185,185,185,185,185,185,185,185,185,185,185,185,185]
  | 36 => [653,654,655,656,657,658,659,660,661,112,112,112,112,112,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186]
  | 37 => [662,663,664,665,666,667,668,669,670,113,113,113,113,113,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187]
  | 38 => [671,672,673,674,675,676,677,678,679,114,114,114,114,114,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188]
  | 39 => [680,681,682,683,684,685,686,687,688,689,690,691,110,110,184,184,184,184,184,184,184,184,184,184,184,184,184,184,184,184,184,184]
  | 40 => [692,693,694,695,696,697,698,699,700,701,702,703,704,97,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177]
  | 41 => [705,706,707,708,709,710,711,712,713,714,715,716,717,98,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178]
  | 42 => [718,719,720,721,722,723,724,725,726,727,728,729,730,99,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179]
  | 43 => [731,732,733,734,735,736,737,738,739,740,741,742,743,100,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180]
  | 44 => [744,745,746,747,748,749,750,751,752,753,754,755,756,101,181,181,181,181,181,181,181,181,181,181,181,181,181,181,181,181,181,181]
  | 45 => [757,758,759,760,761,762,763,764,765,766,767,768,769,102,182,182,182,182,182,182,182,182,182,182,182,182,182,182,182,182,182,182]
  | 46 => [770,771,772,773,774,775,776,777,778,779,780,781,782,103,183,183,183,183,183,183,183,183,183,183,183,183,183,183,183,183,183,183]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257585083854117998988099584,2515179762339297677499699265,3772769643536396958453735554,5030359524715196037685063875,7525889445179375322005786948,8803124370926912055516094854,44092657228755296507572951559,41480379604313064598789056868,10060719049412091734027694535,28901535235170835317049786888,37707701109945507987239839320,40224166555319082259206281749,120609,0,0,0,0,0,11318308929437969238705831936,12575898811787704151379841609,13833488692966789033824395914,15091078574145588113038947019,16348668455324387122477318924,18844198375788566406797779853,20121433301536103140308087759,21379027978868361314212840464,22636617861218096226750501969,23894207742397181109195056274,25151797623575980188409607379,26409387504754779197847979284,27666977385933578207269311829,28924567267112377216673605014,30182157148291176156301718999,31439747029469689292699829784,32697336909477552399004833369,33954921994502892243942745754,35192866831112953529275102939,37727696435363970282622932764,38985286316524468950718343070,42758055885120968178446501920,45273230925112083328734472354,47768765642900943622397643044,49046005365973156899575196070,50303595247151960376853035495,52818467980729973727969057384,54076364889517135559167486634,55333954771867151946681858795,56591544653045955423942921004,903892727097261788021582701] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 145 mass next (5 : Fin 16) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 47) : thirdData.check start 783 32 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 47) (j : Fin 32) : Fin 783 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 47) (j : Fin 32) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 47) : (thirdLabels i).length=32 := (thirdChecks i).1

theorem third (T : Fin 98 ⊕ Fin 47 ≃ Fin 145) :
    ∃ q : RawVar 783 145 → ℂ,
      (pivotBlock T ((markRows (b:=145) (thirdHead roster next noFixed 5)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 5))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R5


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R5
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 47) : (rawLabels s).length=32 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (5 : Fin 16) 783)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 47) (j : Fin 32) : Option (Fin 783) :=
  rawBands.tag (5 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 81 mass)
    (x : RawVar 783 81 → ℂ) (z : ListOf 783 145) (hx : ChartsAt roster next F x)
    (s : Fin 47) (j : Fin 32) {m : Fin 783} (hm : rawTag s j=some m) :
    box (axis (5 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (5 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R5


namespace RectangularH3.SmallWide.Split186.Pilot16_81_145_R5

def spec (i : Fin 13) : BankSpec :=
  match i.val with
  | 0 => ⟨146,195,244,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[341,342,343,344,345,346,347,348,349,350,351,352,353,354],[]⟩
  | 1 => ⟨146,195,244,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[355,356,357,358,359,360,361,362,363,364,365,366,367,368],[]⟩
  | 2 => ⟨146,195,244,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[369,370,371,372,373,374,375,376,377,378,379,380,381,382],[]⟩
  | 3 => ⟨146,195,244,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[383,384,385,386,387,388,389,390,391,392,393,394,395,396],[]⟩
  | 4 => ⟨146,195,244,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15,16],[397,398,399,400,401,402,403,404,405,406,407,408,409,410],[]⟩
  | 5 => ⟨146,195,244,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15,16],[411,412,413,414,415,416,417,418,419,420,421,422,423,424],[]⟩
  | 6 => ⟨146,195,244,18,[24,18,19,20,21,22,23],[6,7,8,9,10,11,12,13,14,15,16],[425,426,427,428,429,430,431,432,433,434,435,436,437,438],[]⟩
  | 7 => ⟨146,195,244,18,[25,18,19,20,21,22,23,24],[7,8,9,10,11,12,13,14,15,16],[439,440,441,442,443,444,445,446,447,448,449,450,451,452],[]⟩
  | 8 => ⟨146,195,244,18,[26,18,19,20,21,22,23,24,25],[8,9,10,11,12,13,14,15,16],[453,454,455,456,457,458,459,460,461,462,463,464,465,466],[]⟩
  | 9 => ⟨146,195,244,18,[30,18,19,20,21,22,23,24,25,26],[12,13,14,15,16],[467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,119],[]⟩
  | 10 => ⟨97,146,244,18,[28],[10,11,12,13,14,15,16],[618,619,620,621,622,623],[44,31,32,33,34,35,36,37,38,39,40,41,42,43,45,46,47,48]⟩
  | 11 => ⟨97,146,244,18,[29,28],[11,12,13,14,15,16],[624,625,626,627,628,629],[45,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47,48]⟩
  | 12 => ⟨97,146,244,18,[30,28,29],[12,13,14,15,16],[630,631,632,633,634,635],[46,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,47,48]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 13) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 6 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 7 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 8 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 9 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,31]
  | 10 => [6,7,8,9,10,11,12,13,0,1,2,3,4,5,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 11 => [6,7,8,9,10,11,12,13,0,1,2,3,4,5,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 12 => [6,7,8,9,10,11,12,13,0,1,2,3,4,5,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | _ => []

def rawRow (i : Fin 47) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B81C145.R5.rawLabels i

def donorMass (i : Fin 13) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def successorMass (i : Fin 13) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def owner (i : Fin 13) : ℕ := (#[3,3,3,3,3,3,3,3,3,3,2,2,2] : Array ℕ)[i.val]!
def offset (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,6,7,8,12,10,11,12] : Array ℕ)[i.val]!
def seat (i : Fin 13) : ℕ := (#[12,13,14,15,16,17,18,19,20,21,31,32,33] : Array ℕ)[i.val]!

def rawTag (i : Fin 13) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 13) : BankOK 783 81 (donorMass i) (successorMass i) 49
    (donorMass i-(81-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 13) : (receipt i).length=32 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 13) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 13) : (receipt i).all (fun j => j<32)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 13) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_81_145_R5



namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R5
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R5
noncomputable section

def unitSeat (i : Fin 34) : Fin 47 := (#[0,1,2,3,4,5,6,7,8,9,10,11,22,23,24,25,26,27,28,29,30,34,35,36,37,38,39,40,41,42,43,44,45,46] : Array (Fin 47))[i.val]!
def bankSeat (i : Fin 13) : Fin 47 := ⟨RectangularH3.SmallWide.Split186.Pilot16_81_145_R5.seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩
def maskedTailNat (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,6,7,8,12,10,11,12] : Array ℕ)[i.val]!
def middleDecode (s : Fin 47) : Fin 34 ⊕ Fin 13 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inr 10,.inr 11,.inr 12,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33] : Array (Fin 34 ⊕ Fin 13))[s.val]!

theorem seat_readback (s : Fin 47) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,120]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,147,146,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,121]
  | 2 => [26,27,28,29,30,31,32,33,34,35,36,37,38,148,146,147,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,122]
  | 3 => [39,40,41,42,43,44,45,46,47,48,49,50,51,149,146,147,148,150,151,152,153,154,155,156,157,158,159,160,161,162,163,123]
  | 4 => [52,53,54,55,56,57,58,59,60,61,62,63,64,150,146,147,148,149,151,152,153,154,155,156,157,158,159,160,161,162,163,124]
  | 5 => [65,66,67,68,69,70,71,72,73,74,75,76,77,78,151,146,147,148,149,150,152,153,154,155,156,157,158,159,160,161,162,163]
  | 6 => [79,80,81,82,83,84,85,86,87,88,89,90,91,92,152,146,147,148,149,150,151,153,154,155,156,157,158,159,160,161,162,163]
  | 7 => [93,94,95,96,128,129,130,131,132,133,134,135,136,137,153,146,147,148,149,150,151,152,154,155,156,157,158,159,160,161,162,163]
  | 8 => [138,139,140,141,142,143,144,145,293,294,295,296,297,298,154,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,163]
  | 9 => [299,300,301,302,303,304,305,306,307,308,309,310,311,312,155,146,147,148,149,150,151,152,153,154,156,157,158,159,160,161,162,163]
  | 10 => [313,314,315,316,317,318,319,320,321,322,323,324,325,326,156,146,147,148,149,150,151,152,153,154,155,157,158,159,160,161,162,163]
  | 11 => [327,328,329,330,331,332,333,334,335,336,337,338,339,340,157,146,147,148,149,150,151,152,153,154,155,156,158,159,160,161,162,163]
  | 12 => [483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,158,146,147,148,149,150,151,152,153,154,155,156,157,107]
  | 13 => [501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,159,146,147,148,149,150,151,152,153,154,155,156,157,108]
  | 14 => [519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,160,146,147,148,149,150,151,152,153,154,155,156,157,115]
  | 15 => [537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,161,146,147,148,149,150,151,152,153,154,155,156,157,116]
  | 16 => [555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,162,146,147,148,149,150,151,152,153,154,155,156,157,117]
  | 17 => [573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,163,146,147,148,149,150,151,152,153,154,155,156,157,118]
  | 18 => [591,592,593,173,164,165,166,167,168,169,170,171,172,104,193,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,194]
  | 19 => [594,595,596,174,164,165,166,167,168,169,170,171,172,105,194,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193]
  | 20 => [597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,175,164,165,166,167,168,169,170,171,172,106]
  | 21 => [636,637,638,639,640,641,642,643,109,110,111,112,113,114,189,177,178,179,180,181,182,183,184,185,186,187,188,190,191,192,193,194]
  | 22 => [644,645,646,647,648,649,650,651,652,111,109,112,113,114,185,177,178,179,180,181,182,183,184,186,187,188,189,190,191,192,193,194]
  | 23 => [653,654,655,656,657,658,659,660,661,112,109,111,113,114,186,177,178,179,180,181,182,183,184,185,187,188,189,190,191,192,193,194]
  | 24 => [662,663,664,665,666,667,668,669,670,113,109,111,112,114,187,177,178,179,180,181,182,183,184,185,186,188,189,190,191,192,193,194]
  | 25 => [671,672,673,674,675,676,677,678,679,114,109,111,112,113,188,177,178,179,180,181,182,183,184,185,186,187,189,190,191,192,193,194]
  | 26 => [680,681,682,683,684,685,686,687,688,689,690,691,110,109,184,177,178,179,180,181,182,183,185,186,187,188,189,190,191,192,193,194]
  | 27 => [692,693,694,695,696,697,698,699,700,701,702,703,704,97,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194]
  | 28 => [705,706,707,708,709,710,711,712,713,714,715,716,717,98,178,177,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194]
  | 29 => [718,719,720,721,722,723,724,725,726,727,728,729,730,99,179,177,178,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194]
  | 30 => [731,732,733,734,735,736,737,738,739,740,741,742,743,100,180,177,178,179,181,182,183,184,185,186,187,188,189,190,191,192,193,194]
  | 31 => [744,745,746,747,748,749,750,751,752,753,754,755,756,101,181,177,178,179,180,182,183,184,185,186,187,188,189,190,191,192,193,194]
  | 32 => [757,758,759,760,761,762,763,764,765,766,767,768,769,102,182,177,178,179,180,181,183,184,185,186,187,188,189,190,191,192,193,194]
  | 33 => [770,771,772,773,774,775,776,777,778,779,780,781,782,103,183,177,178,179,180,181,182,184,185,186,187,188,189,190,191,192,193,194]
  | _ => []


abbrev frameR5 : MidFrames 81 mass := catalogFrames massFits massOverlap (5 : Fin 16)

private theorem unitOK (i : Fin 34) : UnitListOK 783 (start 5) (mass 5) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR5 : UnitBlock (I:=Fin 34) (b:=81) (lab roster (5 : Fin 16)) :=
  listedUnitBlock (lab roster 5) (label_readback 5) unitLabel unitOK

def donor (i : Fin 13) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 13) :
    CatalogBankOK (r:=783) (b:=81) (M:=mass) (next:=next) (donor i) (5 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 783 81 (mass (donor i)) (mass (next (donor i))) 49
    (mass (donor i)-(81-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 13) : (spec i).receiverStart = start 5 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 13) : next (donor i) ≠ 5 := by
  fin_cases i <;> decide +kernel

def catalogBankR5 (i : Fin 13) : CatalogBank roster next frameR5 (5 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 5) (label_readback 5) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR5 : CatalogMiddle roster next frameR5 (5 : Fin 16) (Fin 34) (Fin 13) (Fin 47) where
  unit := unitBlockR5
  bank := catalogBankR5
  decode := middleDecode

private theorem bankCutoff (i : Fin 13) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 13) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 13) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 13) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 13) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 13) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 5 := by
  fin_cases i <;> decide +kernel

def maskR5 (i : Fin 13) : CatalogMaskTrace (middleR5.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 13) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 47) (i : Fin 13) (h : middleR5.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R5


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R5
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R5
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 32) :
    some (unitBlockR5.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 13) (j : Fin 32) :
    ((catalogBankR5 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR5 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_81_145_R5.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 47) (j : Fin 32) :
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

theorem tagAgreeR5 (s : Fin 47) (j : Fin 32) : R5.rawTag s j = middleR5.tag s j :=
  rawBands.tag_eq_of_readback 5 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR5.tag middleTagValue s j

#print axioms tagAgreeR5
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R5


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R5
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1681145_receiver5 :
    Nonempty (PairedReceiptCertificate (b:=81) (c:=145) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (5 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR5 tagAgreeR5 maskR5 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1681145_receiver5
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R5
