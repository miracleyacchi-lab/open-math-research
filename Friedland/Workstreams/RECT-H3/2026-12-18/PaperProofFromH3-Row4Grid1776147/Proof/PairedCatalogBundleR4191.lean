import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R4
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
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

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,54]
  | 1 => [9,10,11,12,13,14,15,16,17,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,55]
  | 2 => [18,19,20,21,22,23,24,25,26,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,56]
  | 3 => [27,28,29,30,31,32,33,34,35,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,57]
  | 4 => [36,37,38,39,40,41,42,43,44,97,97,97,97,97,97,97,97,97,97,97,97,97,97,97,97,97,97,97,58]
  | 5 => [45,234,235,236,237,238,239,240,241,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,59]
  | 6 => [242,243,244,245,246,247,248,249,250,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,60]
  | 7 => [251,252,253,254,255,256,257,258,259,100,100,100,100,100,100,100,100,100,100,100,100,100,100,100,100,100,100,100,61]
  | 8 => [260,261,262,263,264,265,266,267,268,101,101,101,101,101,101,101,101,101,101,101,101,101,101,101,101,101,101,101,62]
  | 9 => [269,270,271,272,273,274,275,276,277,102,102,102,102,102,102,102,102,102,102,102,102,102,102,102,102,102,102,102,63]
  | 10 => [278,279,280,281,282,283,284,285,286,103,103,103,103,103,103,103,103,103,103,103,103,103,103,103,103,103,103,103,64]
  | 11 => [287,288,289,290,291,292,293,294,295,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,65]
  | 12 => [296,297,298,299,300,301,302,303,304,105,105,105,105,105,105,105,105,105,105,105,105,105,105,105,105,105,105,105,66]
  | 13 => [305,306,307,308,309,310,311,312,313,106,106,106,106,106,106,106,106,106,106,106,106,106,106,106,106,106,106,106,67]
  | 14 => [314,315,316,317,318,319,320,321,322,107,107,107,107,107,107,107,107,107,107,107,107,107,107,107,107,107,107,107,68]
  | 15 => [323,324,325,326,327,328,329,330,331,108,108,108,108,108,108,108,108,108,108,108,108,108,108,108,108,108,108,108,69]
  | 16 => [332,333,334,335,336,337,338,339,340,109,109,109,109,109,109,109,109,109,109,109,109,109,109,109,109,109,109,109,70]
  | 17 => [341,342,343,344,345,346,347,348,349,110,110,110,110,110,110,110,110,110,110,110,110,110,110,110,110,110,110,110,71]
  | 18 => [350,351,352,353,354,355,356,357,358,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,111,72]
  | 19 => [359,360,361,362,363,364,365,366,367,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,73]
  | 20 => [368,369,370,371,372,373,374,375,376,113,113,113,113,113,113,113,113,113,113,113,113,113,113,113,113,113,113,113,74]
  | 21 => [377,378,379,380,381,382,383,384,385,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,75]
  | 22 => [386,387,388,389,390,391,392,393,394,115,115,115,115,115,115,115,115,115,115,115,115,115,115,115,115,115,115,115,76]
  | 23 => [395,396,397,398,399,400,401,402,403,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,77]
  | 24 => [404,405,406,407,408,409,410,411,412,117,117,117,117,117,117,117,117,117,117,117,117,117,117,117,117,117,117,117,78]
  | 25 => [413,414,415,416,417,418,419,420,421,118,118,118,118,118,118,118,118,118,118,118,118,118,118,118,118,118,118,118,79]
  | 26 => [422,423,424,425,426,427,428,429,430,119,119,119,119,119,119,119,119,119,119,119,119,119,119,119,119,119,119,119,80]
  | 27 => [431,432,433,434,435,436,437,438,439,120,120,120,120,120,120,120,120,120,120,120,120,120,120,120,120,120,120,120,81]
  | 28 => [440,441,442,443,444,445,446,447,448,121,121,121,121,121,121,121,121,121,121,121,121,121,121,121,121,121,121,121,82]
  | 29 => [449,450,451,452,453,454,455,456,457,122,122,122,122,122,122,122,122,122,122,122,122,122,122,122,122,122,122,122,83]
  | 30 => [458,459,460,461,462,463,464,465,466,123,123,123,123,123,123,123,123,123,123,123,123,123,123,123,123,123,123,123,84]
  | 31 => [467,468,469,470,471,472,473,474,475,124,124,124,124,124,124,124,124,124,124,124,124,124,124,124,124,124,124,124,85]
  | 32 => [476,477,478,479,480,481,482,483,484,125,125,125,125,125,125,125,125,125,125,125,125,125,125,125,125,125,125,125,86]
  | 33 => [485,486,487,488,489,490,491,492,493,126,126,126,126,126,126,126,126,126,126,126,126,126,126,126,126,126,126,126,87]
  | 34 => [494,495,496,497,498,499,500,501,502,127,127,127,127,127,127,127,127,127,127,127,127,127,127,127,127,127,127,127,88]
  | 35 => [503,504,505,506,507,508,509,510,511,512,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128]
  | 36 => [513,514,515,516,517,518,519,520,521,522,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129]
  | 37 => [523,524,525,526,527,528,529,530,531,532,130,130,130,130,130,130,130,130,130,130,130,130,130,130,130,130,130,130,130]
  | 38 => [533,534,535,536,537,538,539,540,541,542,131,131,131,131,131,131,131,131,131,131,131,131,131,131,131,131,131,131,131]
  | 39 => [543,544,545,546,547,548,549,550,551,552,132,132,132,132,132,132,132,132,132,132,132,132,132,132,132,132,132,132,132]
  | 40 => [553,554,555,556,557,558,559,560,561,562,133,133,133,133,133,133,133,133,133,133,133,133,133,133,133,133,133,133,133]
  | 41 => [563,564,565,566,567,568,569,570,571,572,135,135,135,135,135,135,135,135,135,135,135,135,135,135,135,135,135,135,53]
  | 42 => [573,574,575,576,577,578,579,580,581,582,583,584,585,139,139,139,139,139,139,139,139,139,139,139,139,139,139,139,52]
  | 43 => [586,587,588,589,590,591,592,593,594,595,596,597,598,599,136,136,136,136,136,136,136,136,136,136,136,136,136,136,49]
  | 44 => [600,601,602,603,604,605,606,607,608,609,610,611,612,613,137,137,137,137,137,137,137,137,137,137,137,137,137,137,50]
  | 45 => [614,615,616,617,618,619,620,621,622,623,624,625,626,627,138,138,138,138,138,138,138,138,138,138,138,138,138,138,51]
  | 46 => [628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,134,134,134,134,134,134,134,134,134,134,134,134,134,48]
  | 47 => [643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,89,89,89,89,89]
  | 48 => [667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,90,90,90,90,90]
  | 49 => [691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,92,92,92,92]
  | 50 => [716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,91,91,91]
  | 51 => [742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,46]
  | 52 => [770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,47]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,65360895858218554029515747523,11298347186463495908268362478,31419785285324280013161546442,2495458033187696439756965594,22616656117072686947212218627,42738094215933471097953539347,3151739392573545535779,0,0,0,0,0,6287949405802493340391833600,8803129167080371219999514949,11318304133284510074358493639,13813838851073370368021664329,15091078574145583645199217355,17606258336484885790555689804,20121438023902586009953297294,22636310832438797501840032784,23894207742397181109195056274,26409387504754493255014499604,28924567265941155370740835669,31439742232145294225099814359,33935276949934154518762985049,35212516673006367795940538075,37727696435345669941297010524,40242876122763370160694618014,42757748931299581652581353504,44015645841257965259936376994,46530825602444341502639491363,49026355524079742632892717413,50303595247151674434019817959,52818770212184877385262729768,54076364890670057063774333610,55333954771867151946681858795,56591544653045955422869179180,57849134534224754433381030765,59106724415403553442802625454,60364314295411130606274149359,60364314296582352452223962160,61621904177761151461645290544,62879493983981752330278607985,62879494058939950471066627250,64137083940118749479397174450,64137083940118749480487959795,65394673821297548489909292275,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (4 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 4)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 4))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R4


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R4
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (4 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (4 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (4 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (4 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R4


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

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R4.rawLabels i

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



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R4
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R4
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,43,44,45,46,50,51,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R4.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,13,17,14,15,17] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inl 29,.inl 30,.inl 31,.inl 32,.inr 14,.inr 15,.inr 16,.inl 33,.inl 34,.inl 35] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,54]
  | 1 => [9,10,11,12,13,14,15,16,17,94,93,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,55]
  | 2 => [18,19,20,21,22,23,24,25,26,95,93,94,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,56]
  | 3 => [27,28,29,30,31,32,33,34,35,96,93,94,95,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,57]
  | 4 => [36,37,38,39,40,41,42,43,44,97,93,94,95,96,98,99,100,101,102,103,104,105,106,107,108,109,110,111,58]
  | 5 => [45,234,235,236,237,238,239,240,241,98,93,94,95,96,97,99,100,101,102,103,104,105,106,107,108,109,110,111,59]
  | 6 => [242,243,244,245,246,247,248,249,250,99,93,94,95,96,97,98,100,101,102,103,104,105,106,107,108,109,110,111,60]
  | 7 => [251,252,253,254,255,256,257,258,259,100,93,94,95,96,97,98,99,101,102,103,104,105,106,107,108,109,110,111,61]
  | 8 => [260,261,262,263,264,265,266,267,268,101,93,94,95,96,97,98,99,100,102,103,104,105,106,107,108,109,110,111,62]
  | 9 => [269,270,271,272,273,274,275,276,277,102,93,94,95,96,97,98,99,100,101,103,104,105,106,107,108,109,110,111,63]
  | 10 => [278,279,280,281,282,283,284,285,286,103,93,94,95,96,97,98,99,100,101,102,104,105,106,107,108,109,110,111,64]
  | 11 => [287,288,289,290,291,292,293,294,295,104,93,94,95,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,65]
  | 12 => [296,297,298,299,300,301,302,303,304,105,93,94,95,96,97,98,99,100,101,102,103,104,106,107,108,109,110,111,66]
  | 13 => [305,306,307,308,309,310,311,312,313,106,93,94,95,96,97,98,99,100,101,102,103,104,105,107,108,109,110,111,67]
  | 14 => [314,315,316,317,318,319,320,321,322,107,93,94,95,96,97,98,99,100,101,102,103,104,105,106,108,109,110,111,68]
  | 15 => [323,324,325,326,327,328,329,330,331,108,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,109,110,111,69]
  | 16 => [332,333,334,335,336,337,338,339,340,109,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,110,111,70]
  | 17 => [341,342,343,344,345,346,347,348,349,110,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,111,71]
  | 18 => [350,351,352,353,354,355,356,357,358,111,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,72]
  | 19 => [359,360,361,362,363,364,365,366,367,112,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,73]
  | 20 => [368,369,370,371,372,373,374,375,376,113,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,74]
  | 21 => [377,378,379,380,381,382,383,384,385,114,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,75]
  | 22 => [386,387,388,389,390,391,392,393,394,115,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,76]
  | 23 => [395,396,397,398,399,400,401,402,403,116,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,77]
  | 24 => [404,405,406,407,408,409,410,411,412,117,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,78]
  | 25 => [413,414,415,416,417,418,419,420,421,118,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,79]
  | 26 => [422,423,424,425,426,427,428,429,430,119,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,80]
  | 27 => [431,432,433,434,435,436,437,438,439,120,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,81]
  | 28 => [440,441,442,443,444,445,446,447,448,121,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,82]
  | 29 => [586,587,588,589,590,591,592,593,594,595,596,597,598,599,136,122,123,124,125,126,127,128,129,130,131,132,133,135,49]
  | 30 => [600,601,602,603,604,605,606,607,608,609,610,611,612,613,137,122,123,124,125,126,127,128,129,130,131,132,133,135,50]
  | 31 => [614,615,616,617,618,619,620,621,622,623,624,625,626,627,138,122,123,124,125,126,127,128,129,130,131,132,133,135,51]
  | 32 => [628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,134,122,123,124,125,126,127,128,129,130,131,132,133,48]
  | 33 => [716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,91,89,90]
  | 34 => [742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,46]
  | 35 => [770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,47]
  | _ => []


abbrev frameR4 : MidFrames 76 mass := catalogFrames massFits massOverlap (4 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 4) (mass 4) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR4 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (4 : Fin 17)) :=
  listedUnitBlock (lab roster 4) (label_readback 4) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (4 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 4 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 4 := by
  fin_cases i <;> decide +kernel

def catalogBankR4 (i : Fin 17) : CatalogBank roster next frameR4 (4 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 4) (label_readback 4) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR4 : CatalogMiddle roster next frameR4 (4 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR4
  bank := catalogBankR4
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 4 := by
  fin_cases i <;> decide +kernel

def maskR4 (i : Fin 17) : CatalogMaskTrace (middleR4.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR4.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR4.decode s = .inr i)
    (k : Fin (middleR4.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR4.bank i).order (.inl (.inr k))).val]! =
      start (middleR4.bank i).donor + coreWidth (middleR4.bank i).donor
        + (maskR4 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR4.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR4.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR4
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R4


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R4
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R4
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 36) (j : Fin 29) :
    some (unitBlockR4.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 17) (j : Fin 29) :
    ((catalogBankR4 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR4 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R4.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
    (middleR4.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR4,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR4,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR4 (s : Fin 53) (j : Fin 29) : R4.rawTag s j = middleR4.tag s j :=
  rawBands.tag_eq_of_readback 4 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR4.tag middleTagValue s j

#print axioms tagAgreeR4
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R4


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R4
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver4 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (4 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR4 tagAgreeR4 maskR4 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver4
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R4
