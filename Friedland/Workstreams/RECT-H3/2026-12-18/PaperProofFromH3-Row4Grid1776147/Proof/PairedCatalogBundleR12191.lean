import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R12
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 429]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 470,some 469,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 430]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 471,some 469,some 470,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 431]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 472,some 469,some 470,some 471,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 432]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 473,some 469,some 470,some 471,some 472,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 433]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 474,some 469,some 470,some 471,some 472,some 473,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 434]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 475,some 469,some 470,some 471,some 472,some 473,some 474,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 435]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 476,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 436]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 477,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 451]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 478,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 452]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 479,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 453]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 480,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 454]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 481,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 482,some 483,some 484,some 485,some 486,some 487,some 455]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 482,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 483,some 484,some 485,some 486,some 487,some 456]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 498,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 457]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 499,some 498,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 458]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 500,some 498,some 499,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 459]
  | 17 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 501,some 498,some 499,some 500,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 502,some 498,some 499,some 500,some 501,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 503,some 498,some 499,some 500,some 501,some 502,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 504,some 498,some 499,some 500,some 501,some 502,some 503,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 505,some 498,some 499,some 500,some 501,some 502,some 503,some 504,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 506,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 510,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,none,none,none,none,none,none,some 428]
  | 24 => [some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 483,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 442,some 437,some 438,some 439]
  | 25 => [some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 484,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 443,some 437,some 438,some 439]
  | 26 => [some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 485,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 444,some 437,some 438,some 439]
  | 27 => [some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 486,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 445,some 437,some 438,some 439]
  | 28 => [some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 487,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 446,some 437,some 438,some 439]
  | 29 => [some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 488,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 447,some 437,some 438,some 439]
  | 30 => [some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 489,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 448,some 437,some 438,some 439]
  | 31 => [some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 490,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 449,some 437,some 438,some 439]
  | 32 => [some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 491,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 450,some 437,some 438,some 439]
  | 33 => [some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 492,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 422]
  | 34 => [some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 493,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 423]
  | 35 => [some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 494,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 424]
  | 36 => [some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 495,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 425]
  | 37 => [some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 496,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 426]
  | 38 => [some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 497,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 427]
  | 39 => [some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 511,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 510,some 437,some 438,some 439,some 440]
  | 40 => [some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 512,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 510,some 438,some 437,some 439,some 440]
  | 41 => [some 421,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 513,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 510,some 439,some 437,some 438,some 440]
  | 42 => [some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 514,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 510,some 440,some 437,some 438,some 439]
  | 43 => [some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 515,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 510,some 441,some 437,some 438,some 439]
  | 44 => [some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 507,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 467,some 460,some 461,some 462,some 463,some 464,some 465,none,none]
  | 45 => [some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 508,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 468,some 460,some 461,some 462,some 463,some 464,some 465,some 467]
  | 46 => [some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 509,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 466,some 460,some 461,some 462,some 463,some 464,some 465]
  | 47 => [some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 460,none,none,none,none,none,none,none,none,none]
  | 48 => [some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 461,some 460,none,none,none,none,none,none,none,none]
  | 49 => [some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 462,some 460,some 461,none,none,none,none,none,none,none]
  | 50 => [some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 463,some 460,some 461,some 462,none,none,none,none,none,none]
  | 51 => [some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 464,some 460,some 461,some 462,some 463,none,none,none,none,none]
  | 52 => [some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 465,some 460,some 461,some 462,some 463,some 464,none,none,none,none]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,429]
  | 1 => [9,10,11,12,13,14,15,16,17,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,430]
  | 2 => [18,19,20,21,22,23,24,25,26,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,431]
  | 3 => [27,28,29,30,31,32,33,34,35,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,432]
  | 4 => [36,37,38,39,40,41,42,43,44,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,433]
  | 5 => [45,46,47,48,49,50,51,52,53,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,434]
  | 6 => [54,55,56,57,58,59,60,61,62,475,475,475,475,475,475,475,475,475,475,475,475,475,475,475,475,475,475,475,435]
  | 7 => [63,64,65,66,67,68,69,70,71,476,476,476,476,476,476,476,476,476,476,476,476,476,476,476,476,476,476,476,436]
  | 8 => [72,73,74,75,76,77,78,79,80,477,477,477,477,477,477,477,477,477,477,477,477,477,477,477,477,477,477,477,451]
  | 9 => [81,82,83,84,85,86,87,88,89,478,478,478,478,478,478,478,478,478,478,478,478,478,478,478,478,478,478,478,452]
  | 10 => [90,91,92,93,94,95,96,97,98,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,453]
  | 11 => [99,100,101,102,103,104,105,106,107,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,454]
  | 12 => [108,109,110,111,112,113,114,115,116,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,455]
  | 13 => [117,118,119,120,121,122,123,124,125,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,456]
  | 14 => [126,127,128,129,130,131,132,133,134,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,457]
  | 15 => [135,136,137,138,139,140,141,142,143,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,458]
  | 16 => [144,145,146,147,148,149,150,151,152,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,459]
  | 17 => [153,154,155,156,157,158,159,160,161,162,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501]
  | 18 => [163,164,165,166,167,168,169,170,171,172,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502]
  | 19 => [173,174,175,176,177,178,179,180,181,182,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503]
  | 20 => [183,184,185,186,187,188,189,190,191,192,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504]
  | 21 => [193,194,195,196,197,198,199,200,201,202,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505]
  | 22 => [203,204,205,206,207,208,209,210,211,212,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506]
  | 23 => [213,214,215,216,217,218,219,220,221,222,223,224,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,428]
  | 24 => [225,226,227,228,229,230,231,232,233,234,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,442,442,442,442]
  | 25 => [235,236,237,238,239,240,241,242,243,244,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,443,443,443,443]
  | 26 => [245,246,247,248,249,250,251,252,253,254,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,444,444,444,444]
  | 27 => [255,256,257,258,259,260,261,262,263,264,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,445,445,445,445]
  | 28 => [265,266,267,268,269,270,271,272,273,274,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,446,446,446,446]
  | 29 => [275,276,277,278,279,280,281,282,283,284,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,447,447,447,447]
  | 30 => [285,286,287,288,289,290,291,292,293,294,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,448,448,448,448]
  | 31 => [295,296,297,298,299,300,301,302,303,304,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,449,449,449,449]
  | 32 => [305,306,307,308,309,310,311,312,313,314,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,450,450,450,450]
  | 33 => [315,316,317,318,319,320,321,322,323,324,325,326,327,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,422]
  | 34 => [328,329,330,331,332,333,334,335,336,337,338,339,340,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,423]
  | 35 => [341,342,343,344,345,346,347,348,349,350,351,352,353,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,424]
  | 36 => [354,355,356,357,358,359,360,361,362,363,364,365,366,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,425]
  | 37 => [367,368,369,370,371,372,373,374,375,376,377,378,379,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,426]
  | 38 => [380,381,382,383,384,385,386,387,388,389,390,391,392,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,427]
  | 39 => [393,394,395,396,397,398,399,400,401,402,403,404,405,406,511,511,511,511,511,511,511,511,511,511,511,437,437,437,437]
  | 40 => [407,408,409,410,411,412,413,414,415,416,417,418,419,420,512,512,512,512,512,512,512,512,512,512,512,438,438,438,438]
  | 41 => [421,610,611,612,613,614,615,616,617,618,619,620,621,622,513,513,513,513,513,513,513,513,513,513,513,439,439,439,439]
  | 42 => [623,624,625,626,627,628,629,630,631,632,633,634,635,636,514,514,514,514,514,514,514,514,514,514,514,440,440,440,440]
  | 43 => [637,638,639,640,641,642,643,644,645,646,647,648,649,650,515,515,515,515,515,515,515,515,515,515,515,441,441,441,441]
  | 44 => [651,652,653,654,655,656,657,658,659,660,507,507,507,507,507,507,507,507,507,507,467,467,467,467,467,467,467,467,467]
  | 45 => [661,662,663,664,665,666,667,668,669,670,671,508,508,508,508,508,508,508,508,508,508,468,468,468,468,468,468,468,468]
  | 46 => [672,673,674,675,676,677,678,679,680,681,682,683,509,509,509,509,509,509,509,509,509,509,466,466,466,466,466,466,466]
  | 47 => [684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,460,460,460,460,460,460,460,460,460,460]
  | 48 => [703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,461,461,461,461,461,461,461,461,461,461]
  | 49 => [722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,462,462,462,462,462,462,462,462,462,462]
  | 50 => [741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,463,463,463,463,463,463,463,463,463,463]
  | 51 => [760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,464,464,464,464,464,464,464,464,464,464]
  | 52 => [779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,465,465,465,465,465,465,465,465,465,465]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681985071509726094,21379027980039297217329169424,23894202945072500168572081233,25151797623575980118616388819,27666977384762356361319503188,28924567267112377216673605014,31439747028298753389583500823,33935276949934154519836726873,35212516673006086320963827419,37727691638039289272206739228,38985286316542769222251046814,41500466077729145464954161183,42758055960079161852468533345,44015645841257965329729595554,46511175761722144614067095779,47788415409836164217222617445,49046005365972875424598485414,50303595247151960307043039719,2495334353335417309294135848,36450144810405482877177843971,62859530066048311025054386142,12555937067642294872625573171,45253273978291069116796162827,48738664659540558387726838181,11446888,0,0,0,0,0,52799125167616139661173755904,54076360093363676394684066474,55333954770695934568588819179,56591544653045955423942921004,59106724340445355302014610350,60344664454688933717701753839,60364314296582352452223962160,61621904177761151461645294640,62879494058939950471049583729,64137083940118745012631186610,65394673820126326643959479539,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (12 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 12)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 12))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R12


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R12
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (12 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (12 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (12 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (12 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R12


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R12

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨469,516,563,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[126,127,128,129,130,131,132,133,134,457],[]⟩
  | 1 => ⟨469,516,563,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[135,136,137,138,139,140,141,142,143,458],[]⟩
  | 2 => ⟨469,516,563,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,459],[]⟩
  | 3 => ⟨469,516,563,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[153,154,155,156,157,158,159,160,161,162],[]⟩
  | 4 => ⟨469,516,563,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[163,164,165,166,167,168,169,170,171,172],[]⟩
  | 5 => ⟨469,516,563,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[173,174,175,176,177,178,179,180,181,182],[]⟩
  | 6 => ⟨469,516,563,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[183,184,185,186,187,188,189,190,191,192],[]⟩
  | 7 => ⟨469,516,563,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[193,194,195,196,197,198,199,200,201,202],[]⟩
  | 8 => ⟨469,516,563,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[203,204,205,206,207,208,209,210,211,212],[]⟩
  | 9 => ⟨469,516,563,29,[41,29,30,31,32,33,34,35,36,37],[12,13,14,15,16,17],[213,214,215,216,217,218,219,220,221,222,223,224,428],[]⟩
  | 10 => ⟨422,469,563,29,[45,38,39,40,41,42,43],[16,17],[651,652,653,654,655,656,657,658,659,660],[38,29,30,31,32,33,34,35,36,37]⟩
  | 11 => ⟨422,469,563,29,[38],[9,10,11,12,13,14,15,16,17],[684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702],[]⟩
  | 12 => ⟨422,469,563,29,[39,38],[10,11,12,13,14,15,16,17],[703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721],[]⟩
  | 13 => ⟨422,469,563,29,[40,38,39],[11,12,13,14,15,16,17],[722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740],[]⟩
  | 14 => ⟨422,469,563,29,[41,38,39,40],[12,13,14,15,16,17],[741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759],[]⟩
  | 15 => ⟨422,469,563,29,[42,38,39,40,41],[13,14,15,16,17],[760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778],[]⟩
  | 16 => ⟨422,469,563,29,[43,38,39,40,41,42],[14,15,16,17],[779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 9 => [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,28]
  | 10 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 11 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 13 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 14 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 15 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 16 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R12.rawLabels i

def donorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[10,10,10,10,10,10,10,10,10,10,9,9,9,9,9,9,9] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,12,16,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[14,15,16,17,18,19,20,21,22,23,44,47,48,49,50,51,52] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R12



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R12
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R12
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R12.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,12,16,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 10,.inl 34,.inl 35,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,429]
  | 1 => [9,10,11,12,13,14,15,16,17,470,469,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,430]
  | 2 => [18,19,20,21,22,23,24,25,26,471,469,470,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,431]
  | 3 => [27,28,29,30,31,32,33,34,35,472,469,470,471,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,432]
  | 4 => [36,37,38,39,40,41,42,43,44,473,469,470,471,472,474,475,476,477,478,479,480,481,482,483,484,485,486,487,433]
  | 5 => [45,46,47,48,49,50,51,52,53,474,469,470,471,472,473,475,476,477,478,479,480,481,482,483,484,485,486,487,434]
  | 6 => [54,55,56,57,58,59,60,61,62,475,469,470,471,472,473,474,476,477,478,479,480,481,482,483,484,485,486,487,435]
  | 7 => [63,64,65,66,67,68,69,70,71,476,469,470,471,472,473,474,475,477,478,479,480,481,482,483,484,485,486,487,436]
  | 8 => [72,73,74,75,76,77,78,79,80,477,469,470,471,472,473,474,475,476,478,479,480,481,482,483,484,485,486,487,451]
  | 9 => [81,82,83,84,85,86,87,88,89,478,469,470,471,472,473,474,475,476,477,479,480,481,482,483,484,485,486,487,452]
  | 10 => [90,91,92,93,94,95,96,97,98,479,469,470,471,472,473,474,475,476,477,478,480,481,482,483,484,485,486,487,453]
  | 11 => [99,100,101,102,103,104,105,106,107,480,469,470,471,472,473,474,475,476,477,478,479,481,482,483,484,485,486,487,454]
  | 12 => [108,109,110,111,112,113,114,115,116,481,469,470,471,472,473,474,475,476,477,478,479,480,482,483,484,485,486,487,455]
  | 13 => [117,118,119,120,121,122,123,124,125,482,469,470,471,472,473,474,475,476,477,478,479,480,481,483,484,485,486,487,456]
  | 14 => [225,226,227,228,229,230,231,232,233,234,483,469,470,471,472,473,474,475,476,477,478,479,480,481,482,442,437,438,439]
  | 15 => [235,236,237,238,239,240,241,242,243,244,484,469,470,471,472,473,474,475,476,477,478,479,480,481,482,443,437,438,439]
  | 16 => [245,246,247,248,249,250,251,252,253,254,485,469,470,471,472,473,474,475,476,477,478,479,480,481,482,444,437,438,439]
  | 17 => [255,256,257,258,259,260,261,262,263,264,486,469,470,471,472,473,474,475,476,477,478,479,480,481,482,445,437,438,439]
  | 18 => [265,266,267,268,269,270,271,272,273,274,487,469,470,471,472,473,474,475,476,477,478,479,480,481,482,446,437,438,439]
  | 19 => [275,276,277,278,279,280,281,282,283,284,488,469,470,471,472,473,474,475,476,477,478,479,480,481,482,447,437,438,439]
  | 20 => [285,286,287,288,289,290,291,292,293,294,489,469,470,471,472,473,474,475,476,477,478,479,480,481,482,448,437,438,439]
  | 21 => [295,296,297,298,299,300,301,302,303,304,490,469,470,471,472,473,474,475,476,477,478,479,480,481,482,449,437,438,439]
  | 22 => [305,306,307,308,309,310,311,312,313,314,491,469,470,471,472,473,474,475,476,477,478,479,480,481,482,450,437,438,439]
  | 23 => [315,316,317,318,319,320,321,322,323,324,325,326,327,492,469,470,471,472,473,474,475,476,477,478,479,480,481,482,422]
  | 24 => [328,329,330,331,332,333,334,335,336,337,338,339,340,493,469,470,471,472,473,474,475,476,477,478,479,480,481,482,423]
  | 25 => [341,342,343,344,345,346,347,348,349,350,351,352,353,494,469,470,471,472,473,474,475,476,477,478,479,480,481,482,424]
  | 26 => [354,355,356,357,358,359,360,361,362,363,364,365,366,495,469,470,471,472,473,474,475,476,477,478,479,480,481,482,425]
  | 27 => [367,368,369,370,371,372,373,374,375,376,377,378,379,496,469,470,471,472,473,474,475,476,477,478,479,480,481,482,426]
  | 28 => [380,381,382,383,384,385,386,387,388,389,390,391,392,497,469,470,471,472,473,474,475,476,477,478,479,480,481,482,427]
  | 29 => [393,394,395,396,397,398,399,400,401,402,403,404,405,406,511,498,499,500,501,502,503,504,505,506,510,437,438,439,440]
  | 30 => [407,408,409,410,411,412,413,414,415,416,417,418,419,420,512,498,499,500,501,502,503,504,505,506,510,438,437,439,440]
  | 31 => [421,610,611,612,613,614,615,616,617,618,619,620,621,622,513,498,499,500,501,502,503,504,505,506,510,439,437,438,440]
  | 32 => [623,624,625,626,627,628,629,630,631,632,633,634,635,636,514,498,499,500,501,502,503,504,505,506,510,440,437,438,439]
  | 33 => [637,638,639,640,641,642,643,644,645,646,647,648,649,650,515,498,499,500,501,502,503,504,505,506,510,441,437,438,439]
  | 34 => [661,662,663,664,665,666,667,668,669,670,671,508,498,499,500,501,502,503,504,505,506,468,460,461,462,463,464,465,467]
  | 35 => [672,673,674,675,676,677,678,679,680,681,682,683,509,498,499,500,501,502,503,504,505,506,466,460,461,462,463,464,465]
  | _ => []


abbrev frameR12 : MidFrames 76 mass := catalogFrames massFits massOverlap (12 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 12) (mass 12) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR12 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (12 : Fin 17)) :=
  listedUnitBlock (lab roster 12) (label_readback 12) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (12 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 12 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 12 := by
  fin_cases i <;> decide +kernel

def catalogBankR12 (i : Fin 17) : CatalogBank roster next frameR12 (12 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 12) (label_readback 12) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR12 : CatalogMiddle roster next frameR12 (12 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR12
  bank := catalogBankR12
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 12 := by
  fin_cases i <;> decide +kernel

def maskR12 (i : Fin 17) : CatalogMaskTrace (middleR12.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR12.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR12.decode s = .inr i)
    (k : Fin (middleR12.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR12.bank i).order (.inl (.inr k))).val]! =
      start (middleR12.bank i).donor + coreWidth (middleR12.bank i).donor
        + (maskR12 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR12.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR12.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR12
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R12


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R12
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R12
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 36) (j : Fin 29) :
    some (unitBlockR12.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 17) (j : Fin 29) :
    ((catalogBankR12 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR12 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R12.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
    (middleR12.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR12,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR12,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR12 (s : Fin 53) (j : Fin 29) : R12.rawTag s j = middleR12.tag s j :=
  rawBands.tag_eq_of_readback 12 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR12.tag middleTagValue s j

#print axioms tagAgreeR12
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R12


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R12
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver12 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (12 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR12 tagAgreeR12 maskR12 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver12
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R12
