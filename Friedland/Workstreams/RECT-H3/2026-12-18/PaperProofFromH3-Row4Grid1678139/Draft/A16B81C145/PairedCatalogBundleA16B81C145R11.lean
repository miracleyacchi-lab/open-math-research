import PairedInputA16B81C145
import PairedInputA16B81C145Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R11
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 47) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457]
  | 1 => [some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 441,some 440,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457]
  | 2 => [some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 442,some 440,some 441,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457]
  | 3 => [some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 443,some 440,some 441,some 442,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457]
  | 4 => [some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 444,some 440,some 441,some 442,some 443,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457]
  | 5 => [some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 445,some 440,some 441,some 442,some 443,some 444,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457]
  | 6 => [some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 446,some 440,some 441,some 442,some 443,some 444,some 445,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457]
  | 7 => [some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 447,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457]
  | 8 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 448,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457]
  | 9 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 458,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 10 => [some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 459,some 458,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 460,some 458,some 459,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 461,some 458,some 459,some 460,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 462,some 458,some 459,some 460,some 461,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 463,some 458,some 459,some 460,some 461,some 462,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 453,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 454,some 455,some 456,some 457]
  | 16 => [some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 454,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 453,some 412]
  | 17 => [some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 455,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 453,some 413]
  | 18 => [some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 456,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 453,some 414]
  | 19 => [some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 457,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 453,some 415]
  | 20 => [some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 449,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 399]
  | 21 => [some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 450,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 409]
  | 22 => [some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 451,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 410]
  | 23 => [some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 422,some 452,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 411]
  | 24 => [some 423,some 424,some 425,some 426,some 427,some 428,some 464,some 458,some 459,some 460,some 461,some 462,some 463,some 392,some 473,some 471,some 472,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 25 => [some 429,some 430,some 431,some 432,some 433,some 434,some 465,some 458,some 459,some 460,some 461,some 462,some 463,some 393,some 474,some 471,some 472,some 473,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 26 => [some 435,some 436,some 437,some 438,some 439,some 587,some 466,some 458,some 459,some 460,some 461,some 462,some 463,some 394,some 475,some 471,some 472,some 473,some 474,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 27 => [some 588,some 589,some 590,some 591,some 592,some 593,some 467,some 458,some 459,some 460,some 461,some 462,some 463,some 395,some 476,some 471,some 472,some 473,some 474,some 475,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 28 => [some 594,some 595,some 596,some 597,some 598,some 599,some 468,some 458,some 459,some 460,some 461,some 462,some 463,some 396,some 477,some 471,some 472,some 473,some 474,some 475,some 476,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 29 => [some 600,some 601,some 602,some 603,some 604,some 605,some 469,some 458,some 459,some 460,some 461,some 462,some 463,some 397,some 478,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 30 => [some 606,some 607,some 608,some 609,some 610,some 611,some 470,some 458,some 459,some 460,some 461,some 462,some 463,some 398,some 479,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 31 => [some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 416,none,none,none,none,none,none,none,none,none,none]
  | 32 => [some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 417,some 416,none,none,none,none,none,none,none,none,none]
  | 33 => [some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 418,some 416,some 417,none,none,none,none,none,none,none,none]
  | 34 => [some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 419,some 416,some 417,some 418,none,none,none,none,none,none,none]
  | 35 => [some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 420,some 416,some 417,some 418,some 419,none,none,none,none,none,none]
  | 36 => [some 717,some 718,some 719,some 720,some 721,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 480,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 37 => [some 722,some 723,some 724,some 725,some 726,some 401,some 400,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 481,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 38 => [some 727,some 728,some 729,some 730,some 731,some 402,some 400,some 401,some 403,some 404,some 405,some 406,some 407,some 408,some 482,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 483,some 484,some 485,some 486,some 487,some 488]
  | 39 => [some 732,some 733,some 734,some 735,some 736,some 403,some 400,some 401,some 402,some 404,some 405,some 406,some 407,some 408,some 483,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 484,some 485,some 486,some 487,some 488]
  | 40 => [some 737,some 738,some 739,some 740,some 741,some 404,some 400,some 401,some 402,some 403,some 405,some 406,some 407,some 408,some 484,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 485,some 486,some 487,some 488]
  | 41 => [some 742,some 743,some 744,some 745,some 746,some 405,some 400,some 401,some 402,some 403,some 404,some 406,some 407,some 408,some 485,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 486,some 487,some 488]
  | 42 => [some 747,some 748,some 749,some 750,some 751,some 406,some 400,some 401,some 402,some 403,some 404,some 405,some 407,some 408,some 486,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 487,some 488]
  | 43 => [some 752,some 753,some 754,some 755,some 756,some 407,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 408,some 487,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 488]
  | 44 => [some 757,some 758,some 759,some 760,some 761,some 408,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 488,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487]
  | 45 => [some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 421,some 416,some 417,some 418,some 419,some 420,some 472,some 471,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | 46 => [some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 391,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488]
  | _ => []

def thirdLabels (i : Fin 47) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447]
  | 8 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448]
  | 9 => [126,127,128,129,130,131,132,133,134,135,136,137,138,139,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458]
  | 10 => [140,141,142,143,144,145,146,147,148,149,150,151,152,153,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459]
  | 11 => [154,155,156,157,158,159,160,161,162,163,164,165,166,167,460,460,460,460,460,460,460,460,460,460,460,460,460,460,460,460,460,460]
  | 12 => [168,169,170,171,172,173,174,175,176,177,178,179,180,181,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461]
  | 13 => [182,183,184,185,186,187,188,189,190,191,192,193,194,195,462,462,462,462,462,462,462,462,462,462,462,462,462,462,462,462,462,462]
  | 14 => [196,197,198,199,200,201,202,203,204,205,206,207,208,209,463,463,463,463,463,463,463,463,463,463,463,463,463,463,463,463,463,463]
  | 15 => [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,453,453,453,453,453,453,453,453,453,453,453,453,453,453]
  | 16 => [228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,454,454,454,454,454,454,454,454,454,454,454,412]
  | 17 => [248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,455,455,455,455,455,455,455,455,455,455,455,413]
  | 18 => [268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,456,456,456,456,456,456,456,456,456,456,456,414]
  | 19 => [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,457,457,457,457,457,457,457,457,457,457,457,415]
  | 20 => [308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,449,449,449,449,449,449,449,449,449,449,399]
  | 21 => [329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,450,450,450,450,450,450,450,450,450,450,409]
  | 22 => [350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,451,451,451,451,451,451,451,451,451,451,410]
  | 23 => [371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,422,452,452,452,452,452,452,452,452,452,452,411]
  | 24 => [423,424,425,426,427,428,464,464,464,464,464,464,464,392,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473]
  | 25 => [429,430,431,432,433,434,465,465,465,465,465,465,465,393,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474]
  | 26 => [435,436,437,438,439,587,466,466,466,466,466,466,466,394,475,475,475,475,475,475,475,475,475,475,475,475,475,475,475,475,475,475]
  | 27 => [588,589,590,591,592,593,467,467,467,467,467,467,467,395,476,476,476,476,476,476,476,476,476,476,476,476,476,476,476,476,476,476]
  | 28 => [594,595,596,597,598,599,468,468,468,468,468,468,468,396,477,477,477,477,477,477,477,477,477,477,477,477,477,477,477,477,477,477]
  | 29 => [600,601,602,603,604,605,469,469,469,469,469,469,469,397,478,478,478,478,478,478,478,478,478,478,478,478,478,478,478,478,478,478]
  | 30 => [606,607,608,609,610,611,470,470,470,470,470,470,470,398,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479]
  | 31 => [612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,416,416,416,416,416,416,416,416,416,416,416]
  | 32 => [633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,417,417,417,417,417,417,417,417,417,417,417]
  | 33 => [654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,418,418,418,418,418,418,418,418,418,418,418]
  | 34 => [675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,419,419,419,419,419,419,419,419,419,419,419]
  | 35 => [696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,420,420,420,420,420,420,420,420,420,420,420]
  | 36 => [717,718,719,720,721,400,400,400,400,400,400,400,400,400,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480]
  | 37 => [722,723,724,725,726,401,401,401,401,401,401,401,401,401,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481]
  | 38 => [727,728,729,730,731,402,402,402,402,402,402,402,402,402,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482]
  | 39 => [732,733,734,735,736,403,403,403,403,403,403,403,403,403,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483]
  | 40 => [737,738,739,740,741,404,404,404,404,404,404,404,404,404,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484]
  | 41 => [742,743,744,745,746,405,405,405,405,405,405,405,405,405,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485]
  | 42 => [747,748,749,750,751,406,406,406,406,406,406,406,406,406,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486]
  | 43 => [752,753,754,755,756,407,407,407,407,407,407,407,407,407,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487]
  | 44 => [757,758,759,760,761,408,408,408,408,408,408,408,408,408,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488]
  | 45 => [762,763,764,765,766,767,768,769,421,421,421,421,421,421,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472]
  | 46 => [770,771,772,773,774,775,776,777,778,779,780,781,782,391,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257282852399214341694423040,2515179687399399878054645825,3772769643518096686921031810,5030359524715191569828556995,6287949405893995046015877380,7545539287072794056527728965,8803129168251593065949327750,11318001901829606417065083400,12575898736829791953425306185,13833488692948488762291692170,15091078574145583645199217355,16348668455324387121386537740,17606258336503186131898389325,18863848217681985141319988110,20121438098860784150741054415,21379027980039578692305880080,22636617786260184028795966545,22636617861218382169583985810,23894207742397181179005318355,25151797623575980188426384595,26409387504754493255014499604,27666670357153993539542406485,27666977385933578207269315990,28924567267112377216690644374,25347984140257992271787292119,23874246597923933710941317476,31439742232145294179116390431,8783167424106018546628793945,17586296592558794664452904200,37707734691224573691164468824,12576945898154340,0,0,0,0,0,33954926686417607118892826624,37727389406584381147056293595,38985286316542769292061042590,40242876197721282358649157599,41500159050120782643177064480,41500466078900367310903973985,42758055960079166320325302369,44015645841257960861889865890,45273230925112083328734738659,49046005291014963156833687844,52818775008338336548655368743,56591544653027655082599955179,903892727097261788021582701] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 145 mass next (11 : Fin 16) :=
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
      (pivotBlock T ((markRows (b:=145) (thirdHead roster next noFixed 11)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 11))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R11


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R11
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 47) : (rawLabels s).length=32 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (11 : Fin 16) 783)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 47) (j : Fin 32) : Option (Fin 783) :=
  rawBands.tag (11 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 81 mass)
    (x : RawVar 783 81 → ℂ) (z : ListOf 783 145) (hx : ChartsAt roster next F x)
    (s : Fin 47) (j : Fin 32) {m : Fin 783} (hm : rawTag s j=some m) :
    box (axis (11 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (11 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R11


namespace RectangularH3.SmallWide.Split186.Pilot16_81_145_R11

def spec (i : Fin 11) : BankSpec :=
  match i.val with
  | 0 => ⟨440,489,538,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[126,127,128,129,130,131,132,133,134,135,136,137,138,139],[]⟩
  | 1 => ⟨440,489,538,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[140,141,142,143,144,145,146,147,148,149,150,151,152,153],[]⟩
  | 2 => ⟨440,489,538,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[154,155,156,157,158,159,160,161,162,163,164,165,166,167],[]⟩
  | 3 => ⟨440,489,538,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[168,169,170,171,172,173,174,175,176,177,178,179,180,181],[]⟩
  | 4 => ⟨440,489,538,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15,16],[182,183,184,185,186,187,188,189,190,191,192,193,194,195],[]⟩
  | 5 => ⟨440,489,538,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15,16],[196,197,198,199,200,201,202,203,204,205,206,207,208,209],[]⟩
  | 6 => ⟨391,440,538,18,[25],[7,8,9,10,11,12,13,14,15,16],[612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632],[]⟩
  | 7 => ⟨391,440,538,18,[26,25],[8,9,10,11,12,13,14,15,16],[633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653],[]⟩
  | 8 => ⟨391,440,538,18,[27,25,26],[9,10,11,12,13,14,15,16],[654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674],[]⟩
  | 9 => ⟨391,440,538,18,[28,25,26,27],[10,11,12,13,14,15,16],[675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695],[]⟩
  | 10 => ⟨391,440,538,18,[29,25,26,27,28],[11,12,13,14,15,16],[696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 11) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 6 => [21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 7 => [21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 8 => [21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 9 => [21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 10 => [21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | _ => []

def rawRow (i : Fin 47) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B81C145.R11.rawLabels i

def donorMass (i : Fin 11) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def successorMass (i : Fin 11) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def owner (i : Fin 11) : ℕ := (#[9,9,9,9,9,9,8,8,8,8,8] : Array ℕ)[i.val]!
def offset (i : Fin 11) : ℕ := (#[0,1,2,3,4,5,7,8,9,10,11] : Array ℕ)[i.val]!
def seat (i : Fin 11) : ℕ := (#[9,10,11,12,13,14,31,32,33,34,35] : Array ℕ)[i.val]!

def rawTag (i : Fin 11) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 11) : BankOK 783 81 (donorMass i) (successorMass i) 49
    (donorMass i-(81-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 11) : (receipt i).length=32 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 11) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 11) : (receipt i).all (fun j => j<32)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 11) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_81_145_R11



namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R11
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R11
noncomputable section

def unitSeat (i : Fin 36) : Fin 47 := (#[0,1,2,3,4,5,6,7,8,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,36,37,38,39,40,41,42,43,44,45,46] : Array (Fin 47))[i.val]!
def bankSeat (i : Fin 11) : Fin 47 := ⟨RectangularH3.SmallWide.Split186.Pilot16_81_145_R11.seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩
def maskedTailNat (i : Fin 11) : ℕ := (#[0,1,2,3,4,5,7,8,9,10,11] : Array ℕ)[i.val]!
def middleDecode (s : Fin 47) : Fin 36 ⊕ Fin 11 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35] : Array (Fin 36 ⊕ Fin 11))[s.val]!

theorem seat_readback (s : Fin 47) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,441,440,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,442,440,441,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,443,440,441,442,444,445,446,447,448,449,450,451,452,453,454,455,456,457]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,444,440,441,442,443,445,446,447,448,449,450,451,452,453,454,455,456,457]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,445,440,441,442,443,444,446,447,448,449,450,451,452,453,454,455,456,457]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,446,440,441,442,443,444,445,447,448,449,450,451,452,453,454,455,456,457]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,447,440,441,442,443,444,445,446,448,449,450,451,452,453,454,455,456,457]
  | 8 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,448,440,441,442,443,444,445,446,447,449,450,451,452,453,454,455,456,457]
  | 9 => [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,453,440,441,442,443,444,445,446,447,448,454,455,456,457]
  | 10 => [228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,454,440,441,442,443,444,445,446,447,448,453,412]
  | 11 => [248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,455,440,441,442,443,444,445,446,447,448,453,413]
  | 12 => [268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,456,440,441,442,443,444,445,446,447,448,453,414]
  | 13 => [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,457,440,441,442,443,444,445,446,447,448,453,415]
  | 14 => [308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,449,440,441,442,443,444,445,446,447,448,399]
  | 15 => [329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,450,440,441,442,443,444,445,446,447,448,409]
  | 16 => [350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,451,440,441,442,443,444,445,446,447,448,410]
  | 17 => [371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,422,452,440,441,442,443,444,445,446,447,448,411]
  | 18 => [423,424,425,426,427,428,464,458,459,460,461,462,463,392,473,471,472,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488]
  | 19 => [429,430,431,432,433,434,465,458,459,460,461,462,463,393,474,471,472,473,475,476,477,478,479,480,481,482,483,484,485,486,487,488]
  | 20 => [435,436,437,438,439,587,466,458,459,460,461,462,463,394,475,471,472,473,474,476,477,478,479,480,481,482,483,484,485,486,487,488]
  | 21 => [588,589,590,591,592,593,467,458,459,460,461,462,463,395,476,471,472,473,474,475,477,478,479,480,481,482,483,484,485,486,487,488]
  | 22 => [594,595,596,597,598,599,468,458,459,460,461,462,463,396,477,471,472,473,474,475,476,478,479,480,481,482,483,484,485,486,487,488]
  | 23 => [600,601,602,603,604,605,469,458,459,460,461,462,463,397,478,471,472,473,474,475,476,477,479,480,481,482,483,484,485,486,487,488]
  | 24 => [606,607,608,609,610,611,470,458,459,460,461,462,463,398,479,471,472,473,474,475,476,477,478,480,481,482,483,484,485,486,487,488]
  | 25 => [717,718,719,720,721,400,401,402,403,404,405,406,407,408,480,471,472,473,474,475,476,477,478,479,481,482,483,484,485,486,487,488]
  | 26 => [722,723,724,725,726,401,400,402,403,404,405,406,407,408,481,471,472,473,474,475,476,477,478,479,480,482,483,484,485,486,487,488]
  | 27 => [727,728,729,730,731,402,400,401,403,404,405,406,407,408,482,471,472,473,474,475,476,477,478,479,480,481,483,484,485,486,487,488]
  | 28 => [732,733,734,735,736,403,400,401,402,404,405,406,407,408,483,471,472,473,474,475,476,477,478,479,480,481,482,484,485,486,487,488]
  | 29 => [737,738,739,740,741,404,400,401,402,403,405,406,407,408,484,471,472,473,474,475,476,477,478,479,480,481,482,483,485,486,487,488]
  | 30 => [742,743,744,745,746,405,400,401,402,403,404,406,407,408,485,471,472,473,474,475,476,477,478,479,480,481,482,483,484,486,487,488]
  | 31 => [747,748,749,750,751,406,400,401,402,403,404,405,407,408,486,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,487,488]
  | 32 => [752,753,754,755,756,407,400,401,402,403,404,405,406,408,487,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,488]
  | 33 => [757,758,759,760,761,408,400,401,402,403,404,405,406,407,488,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487]
  | 34 => [762,763,764,765,766,767,768,769,421,416,417,418,419,420,472,471,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488]
  | 35 => [770,771,772,773,774,775,776,777,778,779,780,781,782,391,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488]
  | _ => []


abbrev frameR11 : MidFrames 81 mass := catalogFrames massFits massOverlap (11 : Fin 16)

private theorem unitOK (i : Fin 36) : UnitListOK 783 (start 11) (mass 11) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR11 : UnitBlock (I:=Fin 36) (b:=81) (lab roster (11 : Fin 16)) :=
  listedUnitBlock (lab roster 11) (label_readback 11) unitLabel unitOK

def donor (i : Fin 11) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 11) :
    CatalogBankOK (r:=783) (b:=81) (M:=mass) (next:=next) (donor i) (11 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 783 81 (mass (donor i)) (mass (next (donor i))) 49
    (mass (donor i)-(81-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 11) : (spec i).receiverStart = start 11 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 11) : next (donor i) ≠ 11 := by
  fin_cases i <;> decide +kernel

def catalogBankR11 (i : Fin 11) : CatalogBank roster next frameR11 (11 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 11) (label_readback 11) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR11 : CatalogMiddle roster next frameR11 (11 : Fin 16) (Fin 36) (Fin 11) (Fin 47) where
  unit := unitBlockR11
  bank := catalogBankR11
  decode := middleDecode

private theorem bankCutoff (i : Fin 11) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 11) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 11) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 11) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 11) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 11) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 11 := by
  fin_cases i <;> decide +kernel

def maskR11 (i : Fin 11) : CatalogMaskTrace (middleR11.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR11.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 11) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 47) (i : Fin 11) (h : middleR11.decode s = .inr i)
    (k : Fin (middleR11.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR11.bank i).order (.inl (.inr k))).val]! =
      start (middleR11.bank i).donor + coreWidth (middleR11.bank i).donor
        + (maskR11 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR11.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR11.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR11
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R11


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R11
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R11
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 36) (j : Fin 32) :
    some (unitBlockR11.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 11) (j : Fin 32) :
    ((catalogBankR11 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR11 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_81_145_R11.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 47) (j : Fin 32) :
    (middleR11.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR11,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR11,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR11 (s : Fin 47) (j : Fin 32) : R11.rawTag s j = middleR11.tag s j :=
  rawBands.tag_eq_of_readback 11 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR11.tag middleTagValue s j

#print axioms tagAgreeR11
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R11


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R11
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1681145_receiver11 :
    Nonempty (PairedReceiptCertificate (b:=81) (c:=145) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (11 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR11 tagAgreeR11 maskR11 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1681145_receiver11
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R11
