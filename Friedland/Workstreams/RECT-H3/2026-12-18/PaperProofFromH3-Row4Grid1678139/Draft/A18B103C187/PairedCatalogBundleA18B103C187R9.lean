import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R9
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 409]
  | 1 => [some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 441,some 440,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 410]
  | 2 => [some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 442,some 440,some 441,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 3 => [some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 443,some 440,some 441,some 442,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 4 => [some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 444,some 440,some 441,some 442,some 443,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 5 => [some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 445,some 440,some 441,some 442,some 443,some 444,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 6 => [some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 446,some 440,some 441,some 442,some 443,some 444,some 445,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 7 => [some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 447,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 8 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 448,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 9 => [some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 449,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 10 => [some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 450,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 11 => [some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 451,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 12 => [some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 452,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 13 => [some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 453,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463]
  | 14 => [some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 464,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 465,some 464,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 466,some 464,some 465,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 467,some 464,some 465,some 466,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 468,some 464,some 465,some 466,some 467,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 469,some 464,some 465,some 466,some 467,some 468,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 470,some 464,some 465,some 466,some 467,some 468,some 469,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 471,some 464,some 465,some 466,some 467,some 468,some 469,some 470,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 472,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 416,some 417,some 418,some 419,some 420,some 473,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 629,some 630,some 631,some 461,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 462,some 463,some 408]
  | 25 => [some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 462,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 461,some 406]
  | 26 => [some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 463,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 461,some 407]
  | 27 => [some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 454,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 390]
  | 28 => [some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 455,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 391]
  | 29 => [some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 456,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 401]
  | 30 => [some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 457,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 402]
  | 31 => [some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 458,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 403]
  | 32 => [some 798,some 799,some 800,some 801,some 802,some 803,some 804,some 805,some 806,some 807,some 808,some 809,some 810,some 811,some 812,some 813,some 814,some 815,some 816,some 817,some 818,some 819,some 820,some 821,some 459,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 404]
  | 33 => [some 822,some 823,some 824,some 825,some 826,some 827,some 828,some 829,some 830,some 831,some 832,some 833,some 834,some 835,some 836,some 837,some 838,some 839,some 840,some 841,some 842,some 843,some 844,some 845,some 460,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 405]
  | 34 => [some 846,some 847,some 848,some 849,some 474,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 385,some 496,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 497,some 498,some 499,some 500,some 501,some 502]
  | 35 => [some 850,some 851,some 852,some 853,some 475,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 386,some 497,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 498,some 499,some 500,some 501,some 502]
  | 36 => [some 854,some 855,some 856,some 857,some 476,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 387,some 498,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 499,some 500,some 501,some 502]
  | 37 => [some 858,some 859,some 860,some 861,some 477,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 388,some 499,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 500,some 501,some 502]
  | 38 => [some 862,some 863,some 864,some 865,some 478,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 389,some 500,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 501,some 502]
  | 39 => [some 866,some 867,some 411,none,none,none,none,none,none,none,none,none,none,none,none,none,some 501,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 502]
  | 40 => [some 868,some 869,some 412,some 411,none,none,none,none,none,none,none,none,none,none,none,none,some 502,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501]
  | 41 => [some 870,some 871,some 872,some 873,some 874,some 875,some 876,some 877,some 878,some 879,some 880,some 881,some 882,some 883,some 884,some 885,some 886,some 887,some 888,some 889,some 890,some 891,some 892,some 893,some 894,some 895,some 413,some 411,some 412,none,none,none,none,none,none,none,none,none,none,none]
  | 42 => [some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 905,some 906,some 907,some 908,some 909,some 910,some 911,some 912,some 913,some 914,some 915,some 916,some 917,some 918,some 919,some 920,some 921,some 414,some 411,some 412,some 413,none,none,none,none,none,none,none,none,none,none]
  | 43 => [some 922,some 923,some 924,some 925,some 926,some 927,some 928,some 929,some 930,some 931,some 932,some 933,some 934,some 935,some 936,some 937,some 938,some 939,some 940,some 941,some 942,some 943,some 944,some 945,some 946,some 947,some 415,some 411,some 412,some 413,some 414,none,none,none,none,none,none,none,none,none]
  | 44 => [some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 489,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 45 => [some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 393,some 392,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 490,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 46 => [some 962,some 963,some 964,some 965,some 966,some 967,some 968,some 394,some 392,some 393,some 395,some 396,some 397,some 398,some 399,some 400,some 491,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 47 => [some 969,some 970,some 971,some 972,some 973,some 974,some 975,some 395,some 392,some 393,some 394,some 396,some 397,some 398,some 399,some 400,some 492,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 48 => [some 976,some 977,some 978,some 979,some 980,some 981,some 982,some 396,some 392,some 393,some 394,some 395,some 397,some 398,some 399,some 400,some 493,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 49 => [some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 397,some 392,some 393,some 394,some 395,some 396,some 398,some 399,some 400,some 494,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 50 => [some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 398,some 392,some 393,some 394,some 395,some 396,some 397,some 399,some 400,some 495,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 51 => [some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 399,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 487,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 52 => [some 1005,some 1006,some 1007,some 1008,some 1009,some 1010,some 1011,some 1012,some 400,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 488,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 53 => [some 1013,some 1014,some 1015,some 1016,some 1017,some 1018,some 1019,some 1020,some 1021,some 1022,some 1023,some 1024,some 1025,some 1026,some 1027,some 377,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 54 => [some 1028,some 1029,some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 1042,some 378,some 480,some 479,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 55 => [some 1043,some 1044,some 1045,some 1046,some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 1054,some 1055,some 1056,some 1057,some 379,some 481,some 479,some 480,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 56 => [some 1058,some 1059,some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 380,some 482,some 479,some 480,some 481,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 57 => [some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 381,some 483,some 479,some 480,some 481,some 482,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 58 => [some 1088,some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 382,some 484,some 479,some 480,some 481,some 482,some 483,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 59 => [some 1103,some 1104,some 1105,some 1106,some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 383,some 485,some 479,some 480,some 481,some 482,some 483,some 484,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | 60 => [some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 384,some 486,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,409]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,410]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442]
  | 3 => [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443]
  | 4 => [62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444]
  | 5 => [78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445]
  | 6 => [94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446]
  | 7 => [110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447]
  | 8 => [126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448]
  | 9 => [142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449]
  | 10 => [158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450]
  | 11 => [174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451]
  | 12 => [190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452]
  | 13 => [206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453]
  | 14 => [222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464]
  | 15 => [238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465]
  | 16 => [254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466]
  | 17 => [270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467]
  | 18 => [286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468]
  | 19 => [302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469,469]
  | 20 => [318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470,470]
  | 21 => [334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471,471]
  | 22 => [350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472,472]
  | 23 => [366,367,368,369,370,371,372,373,374,375,376,416,417,418,419,420,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473,473]
  | 24 => [421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,629,630,631,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461,408]
  | 25 => [632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,462,462,462,462,462,462,462,462,462,462,462,462,462,462,462,462,406]
  | 26 => [655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,463,463,463,463,463,463,463,463,463,463,463,463,463,463,463,463,407]
  | 27 => [678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,454,454,454,454,454,454,454,454,454,454,454,454,454,454,454,390]
  | 28 => [702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,391]
  | 29 => [726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,456,456,456,456,456,456,456,456,456,456,456,456,456,456,456,401]
  | 30 => [750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,457,457,457,457,457,457,457,457,457,457,457,457,457,457,457,402]
  | 31 => [774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,403]
  | 32 => [798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,404]
  | 33 => [822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,460,460,460,460,460,460,460,460,460,460,460,460,460,460,460,405]
  | 34 => [846,847,848,849,474,474,474,474,474,474,474,474,474,474,474,385,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496,496]
  | 35 => [850,851,852,853,475,475,475,475,475,475,475,475,475,475,475,386,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497,497]
  | 36 => [854,855,856,857,476,476,476,476,476,476,476,476,476,476,476,387,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498]
  | 37 => [858,859,860,861,477,477,477,477,477,477,477,477,477,477,477,388,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499,499]
  | 38 => [862,863,864,865,478,478,478,478,478,478,478,478,478,478,478,389,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500]
  | 39 => [866,867,411,411,411,411,411,411,411,411,411,411,411,411,411,411,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501,501]
  | 40 => [868,869,412,412,412,412,412,412,412,412,412,412,412,412,412,412,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502,502]
  | 41 => [870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,413,413,413,413,413,413,413,413,413,413,413,413,413,413]
  | 42 => [896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,414,414,414,414,414,414,414,414,414,414,414,414,414,414]
  | 43 => [922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,415,415,415,415,415,415,415,415,415,415,415,415,415,415]
  | 44 => [948,949,950,951,952,953,954,392,392,392,392,392,392,392,392,392,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489,489]
  | 45 => [955,956,957,958,959,960,961,393,393,393,393,393,393,393,393,393,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490,490]
  | 46 => [962,963,964,965,966,967,968,394,394,394,394,394,394,394,394,394,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491,491]
  | 47 => [969,970,971,972,973,974,975,395,395,395,395,395,395,395,395,395,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492,492]
  | 48 => [976,977,978,979,980,981,982,396,396,396,396,396,396,396,396,396,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493]
  | 49 => [983,984,985,986,987,988,989,397,397,397,397,397,397,397,397,397,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494,494]
  | 50 => [990,991,992,993,994,995,996,398,398,398,398,398,398,398,398,398,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495,495]
  | 51 => [997,998,999,1000,1001,1002,1003,1004,399,399,399,399,399,399,399,399,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487,487]
  | 52 => [1005,1006,1007,1008,1009,1010,1011,1012,400,400,400,400,400,400,400,400,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488,488]
  | 53 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,377,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479,479]
  | 54 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,378,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480,480]
  | 55 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,379,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481,481]
  | 56 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,380,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482,482]
  | 57 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,381,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483,483]
  | 58 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,382,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484,484]
  | 59 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,383,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485]
  | 60 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,384,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486,486]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1237940039285380274899124224,2514872733578013351115755585,3772462614756812360537088130,5030052495935611369958420675,6287642377114410379379753220,7545232258293209388801085765,8802822139472008398222418310,10060412020650807407643750855,11318001901829606417065083400,12575591783008405426486415945,13833181664187204435907748490,15090771545366003445329081035,16348361426544802454750413580,17605951307723601464171746125,18863541188902400473593078670,20121131070081199483014411215,21378720951259998492435743760,22636310832438797501857076305,23893900713617596511278408850,25151490594796395520699741395,26409080475975194530121073940,27666670357153993539542406485,28924260238332792548963739030,74177841245395158530090956247,64117122195972987253354019004,54056403103214615866826942324,30182157148291176226094937559,8783167424106009610915251736,32677423139749889112734999112,66357204171639786580218282958,62859532314796829432298835446,2791302383842,0,0,0,0,0,0,0,31439747029469970767267495936,32677687068755355510432437849,32697336910648774244954646170,33954926791827573253285193370,35212209644226787596070401755,35212516673006372263797311260,36470106554185171272127858460,37727389406584385614913066845,37727696435363970282639976350,38985286316542769290970523550,40242569168941983633755731935,40242876197721568301482641440,41500466078900367309813188640,42757748931299581652598397025,47788108455996477347849975970,51561185128330759385183582630,51561185128330759386274634345,52818775009509558395695966890,54076364890670057063774333610,54076364890688357405117299435,56591544651874733578009885419,59106724415403267499969145709,62879187030160365733529455664,65394669023972867479459015858,66652263702476347499313581364,67909853583655146508751691125,69167443464833945518173285814,70425033346012744527594622455,71682623227191543537015955064,74178153147655722821336411834,75455085841948355897553043195,287839480860625993977660] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (9 : Fin 18) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 61) : thirdData.check start 1133 40 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 61) (j : Fin 40) : Fin 1133 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 61) (j : Fin 40) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 61) : (thirdLabels i).length=40 := (thirdChecks i).1

theorem third (T : Fin 126 ⊕ Fin 61 ≃ Fin 187) :
    ∃ q : RawVar 1133 187 → ℂ,
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 9)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 9))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R9


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R9
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (9 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (9 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (9 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (9 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R9


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R9

def spec (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨440,503,566,24,[24],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237],[]⟩
  | 1 => ⟨440,503,566,24,[25,24],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253],[]⟩
  | 2 => ⟨440,503,566,24,[26,24,25],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269],[]⟩
  | 3 => ⟨440,503,566,24,[27,24,25,26],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285],[]⟩
  | 4 => ⟨440,503,566,24,[28,24,25,26,27],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301],[]⟩
  | 5 => ⟨440,503,566,24,[29,24,25,26,27,28],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317],[]⟩
  | 6 => ⟨440,503,566,24,[30,24,25,26,27,28,29],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333],[]⟩
  | 7 => ⟨440,503,566,24,[31,24,25,26,27,28,29,30],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349],[]⟩
  | 8 => ⟨440,503,566,24,[32,24,25,26,27,28,29,30,31],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365],[]⟩
  | 9 => ⟨440,503,566,24,[33,24,25,26,27,28,29,30,31,32],[9,10,11,12,13,14,15,16,17,18,19,20,21,22],[366,367,368,369,370,371,372,373,374,375,376,416,417,418,419,420],[]⟩
  | 10 => ⟨377,440,566,24,[34],[10,11,12,13,14,15,16,17,18,19,20,21,22],[866,867],[61,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62]⟩
  | 11 => ⟨377,440,566,24,[35,34],[11,12,13,14,15,16,17,18,19,20,21,22],[868,869],[62,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]⟩
  | 12 => ⟨377,440,566,24,[36,34,35],[12,13,14,15,16,17,18,19,20,21,22],[870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895],[]⟩
  | 13 => ⟨377,440,566,24,[37,34,35,36],[13,14,15,16,17,18,19,20,21,22],[896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921],[]⟩
  | 14 => ⟨377,440,566,24,[38,34,35,36,37],[14,15,16,17,18,19,20,21,22],[922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 1 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 2 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 3 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 4 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 5 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 6 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 7 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 8 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 9 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 10 => [2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | 11 => [2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | 12 => [26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
  | 13 => [26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
  | 14 => [26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
  | _ => []

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R9.rawLabels i

def donorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def owner (i : Fin 15) : ℕ := (#[7,7,7,7,7,7,7,7,7,7,6,6,6,6,6] : Array ℕ)[i.val]!
def offset (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 15) : ℕ := (#[14,15,16,17,18,19,20,21,22,23,39,40,41,42,43] : Array ℕ)[i.val]!

def rawTag (i : Fin 15) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 15) : BankOK 1133 103 (donorMass i) (successorMass i) 63
    (donorMass i-(103-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 15) : (receipt i).length=40 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 15) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 15) : (receipt i).all (fun j => j<40)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 15) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R9



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R9
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R9
noncomputable section

def unitSeat (i : Fin 46) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 15) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R9.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 46 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inl 43,.inl 44,.inl 45] : Array (Fin 46 ⊕ Fin 15))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 46) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,409]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,441,440,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,410]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,442,440,441,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 3 => [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,443,440,441,442,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 4 => [62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,444,440,441,442,443,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 5 => [78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,445,440,441,442,443,444,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 6 => [94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,446,440,441,442,443,444,445,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 7 => [110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,447,440,441,442,443,444,445,446,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 8 => [126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,448,440,441,442,443,444,445,446,447,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 9 => [142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,449,440,441,442,443,444,445,446,447,448,450,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 10 => [158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,450,440,441,442,443,444,445,446,447,448,449,451,452,453,454,455,456,457,458,459,460,461,462,463]
  | 11 => [174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,451,440,441,442,443,444,445,446,447,448,449,450,452,453,454,455,456,457,458,459,460,461,462,463]
  | 12 => [190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,452,440,441,442,443,444,445,446,447,448,449,450,451,453,454,455,456,457,458,459,460,461,462,463]
  | 13 => [206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,453,440,441,442,443,444,445,446,447,448,449,450,451,452,454,455,456,457,458,459,460,461,462,463]
  | 14 => [421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,629,630,631,461,440,441,442,443,444,445,446,447,448,449,450,451,452,453,462,463,408]
  | 15 => [632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,462,440,441,442,443,444,445,446,447,448,449,450,451,452,453,461,406]
  | 16 => [655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,463,440,441,442,443,444,445,446,447,448,449,450,451,452,453,461,407]
  | 17 => [678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,454,440,441,442,443,444,445,446,447,448,449,450,451,452,453,390]
  | 18 => [702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,455,440,441,442,443,444,445,446,447,448,449,450,451,452,453,391]
  | 19 => [726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,456,440,441,442,443,444,445,446,447,448,449,450,451,452,453,401]
  | 20 => [750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,457,440,441,442,443,444,445,446,447,448,449,450,451,452,453,402]
  | 21 => [774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,458,440,441,442,443,444,445,446,447,448,449,450,451,452,453,403]
  | 22 => [798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,459,440,441,442,443,444,445,446,447,448,449,450,451,452,453,404]
  | 23 => [822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,460,440,441,442,443,444,445,446,447,448,449,450,451,452,453,405]
  | 24 => [846,847,848,849,474,464,465,466,467,468,469,470,471,472,473,385,496,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,497,498,499,500,501,502]
  | 25 => [850,851,852,853,475,464,465,466,467,468,469,470,471,472,473,386,497,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,498,499,500,501,502]
  | 26 => [854,855,856,857,476,464,465,466,467,468,469,470,471,472,473,387,498,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,499,500,501,502]
  | 27 => [858,859,860,861,477,464,465,466,467,468,469,470,471,472,473,388,499,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,500,501,502]
  | 28 => [862,863,864,865,478,464,465,466,467,468,469,470,471,472,473,389,500,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,501,502]
  | 29 => [948,949,950,951,952,953,954,392,393,394,395,396,397,398,399,400,489,479,480,481,482,483,484,485,486,487,488,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 30 => [955,956,957,958,959,960,961,393,392,394,395,396,397,398,399,400,490,479,480,481,482,483,484,485,486,487,488,489,491,492,493,494,495,496,497,498,499,500,501,502]
  | 31 => [962,963,964,965,966,967,968,394,392,393,395,396,397,398,399,400,491,479,480,481,482,483,484,485,486,487,488,489,490,492,493,494,495,496,497,498,499,500,501,502]
  | 32 => [969,970,971,972,973,974,975,395,392,393,394,396,397,398,399,400,492,479,480,481,482,483,484,485,486,487,488,489,490,491,493,494,495,496,497,498,499,500,501,502]
  | 33 => [976,977,978,979,980,981,982,396,392,393,394,395,397,398,399,400,493,479,480,481,482,483,484,485,486,487,488,489,490,491,492,494,495,496,497,498,499,500,501,502]
  | 34 => [983,984,985,986,987,988,989,397,392,393,394,395,396,398,399,400,494,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,495,496,497,498,499,500,501,502]
  | 35 => [990,991,992,993,994,995,996,398,392,393,394,395,396,397,399,400,495,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,496,497,498,499,500,501,502]
  | 36 => [997,998,999,1000,1001,1002,1003,1004,399,392,393,394,395,396,397,398,487,479,480,481,482,483,484,485,486,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 37 => [1005,1006,1007,1008,1009,1010,1011,1012,400,392,393,394,395,396,397,398,488,479,480,481,482,483,484,485,486,487,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 38 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,377,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 39 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,378,480,479,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 40 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,379,481,479,480,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 41 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,380,482,479,480,481,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 42 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,381,483,479,480,481,482,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 43 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,382,484,479,480,481,482,483,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 44 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,383,485,479,480,481,482,483,484,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | 45 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,384,486,479,480,481,482,483,484,485,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502]
  | _ => []


abbrev frameR9 : MidFrames 103 mass := catalogFrames massFits massOverlap (9 : Fin 18)

private theorem unitOK (i : Fin 46) : UnitListOK 1133 (start 9) (mass 9) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR9 : UnitBlock (I:=Fin 46) (b:=103) (lab roster (9 : Fin 18)) :=
  listedUnitBlock (lab roster 9) (label_readback 9) unitLabel unitOK

def donor (i : Fin 15) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 15) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (9 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 15) : (spec i).receiverStart = start 9 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 15) : next (donor i) ≠ 9 := by
  fin_cases i <;> decide +kernel

def catalogBankR9 (i : Fin 15) : CatalogBank roster next frameR9 (9 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 9) (label_readback 9) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR9 : CatalogMiddle roster next frameR9 (9 : Fin 18) (Fin 46) (Fin 15) (Fin 61) where
  unit := unitBlockR9
  bank := catalogBankR9
  decode := middleDecode

private theorem bankCutoff (i : Fin 15) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 15) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 15) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 15) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 15) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 15) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 9 := by
  fin_cases i <;> decide +kernel

def maskR9 (i : Fin 15) : CatalogMaskTrace (middleR9.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR9.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 15) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 15) (h : middleR9.decode s = .inr i)
    (k : Fin (middleR9.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR9.bank i).order (.inl (.inr k))).val]! =
      start (middleR9.bank i).donor + coreWidth (middleR9.bank i).donor
        + (maskR9 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR9.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR9.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR9
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R9


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R9
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R9
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 46) (j : Fin 40) :
    some (unitBlockR9.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 15) (j : Fin 40) :
    ((catalogBankR9 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR9 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R9.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
    (middleR9.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR9,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR9,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR9 (s : Fin 61) (j : Fin 40) : R9.rawTag s j = middleR9.tag s j :=
  rawBands.tag_eq_of_readback 9 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR9.tag middleTagValue s j

#print axioms tagAgreeR9
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R9


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R9
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver9 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (9 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR9 tagAgreeR9 maskR9 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver9
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R9
