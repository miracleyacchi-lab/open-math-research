import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R10
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 473]
  | 1 => [some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 504,some 503,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 2 => [some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 505,some 503,some 504,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 3 => [some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 506,some 503,some 504,some 505,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 4 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 507,some 503,some 504,some 505,some 506,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 5 => [some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 508,some 503,some 504,some 505,some 506,some 507,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 6 => [some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 509,some 503,some 504,some 505,some 506,some 507,some 508,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 7 => [some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 126,some 510,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 8 => [some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 511,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 9 => [some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 512,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 10 => [some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 513,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 11 => [some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 514,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 12 => [some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 515,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526]
  | 13 => [some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 527,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 528,some 527,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 529,some 527,some 528,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 530,some 527,some 528,some 529,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 531,some 527,some 528,some 529,some 530,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 532,some 527,some 528,some 529,some 530,some 531,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 533,some 527,some 528,some 529,some 530,some 531,some 532,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 534,some 527,some 528,some 529,some 530,some 531,some 532,some 533,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 535,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 536,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 522,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 523,some 524,some 525,some 526,some 472]
  | 24 => [some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 523,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 522,some 468]
  | 25 => [some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 524,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 522,some 469]
  | 26 => [some 436,some 437,some 438,some 439,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 525,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 522,some 470]
  | 27 => [some 499,some 500,some 501,some 502,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 526,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 522,some 471]
  | 28 => [some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 516,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 452]
  | 29 => [some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 517,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 453]
  | 30 => [some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 518,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 464]
  | 31 => [some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 798,some 799,some 800,some 801,some 802,some 803,some 804,some 805,some 806,some 807,some 808,some 809,some 810,some 811,some 519,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 465]
  | 32 => [some 812,some 813,some 814,some 815,some 816,some 817,some 818,some 819,some 820,some 821,some 822,some 823,some 824,some 825,some 826,some 827,some 828,some 829,some 830,some 831,some 832,some 833,some 834,some 835,some 836,some 520,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 466]
  | 33 => [some 837,some 838,some 839,some 840,some 841,some 842,some 843,some 844,some 845,some 846,some 847,some 848,some 849,some 850,some 851,some 852,some 853,some 854,some 855,some 856,some 857,some 858,some 859,some 860,some 861,some 521,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 467]
  | 34 => [some 862,some 863,some 864,some 865,some 537,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 447,some 559,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 560,some 561,some 562,some 563,some 564,some 565]
  | 35 => [some 866,some 867,some 868,some 869,some 538,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 448,some 560,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 561,some 562,some 563,some 564,some 565]
  | 36 => [some 870,some 871,some 872,some 873,some 539,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 449,some 561,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 562,some 563,some 564,some 565]
  | 37 => [some 874,some 875,some 876,some 877,some 540,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 450,some 562,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 563,some 564,some 565]
  | 38 => [some 878,some 879,some 880,some 881,some 541,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 451,some 563,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 564,some 565]
  | 39 => [some 882,some 883,some 474,none,none,none,none,none,none,none,none,none,none,none,none,none,some 564,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 565]
  | 40 => [some 884,some 885,some 475,some 474,none,none,none,none,none,none,none,none,none,none,none,none,some 565,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564]
  | 41 => [some 886,some 887,some 888,some 889,some 890,some 891,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 905,some 906,some 907,some 908,some 909,some 910,some 911,some 476,some 474,some 475,none,none,none,none,none,none,none,none,none,none,none]
  | 42 => [some 912,some 913,some 914,some 915,some 916,some 917,some 918,some 919,some 920,some 921,some 922,some 923,some 924,some 925,some 926,some 927,some 928,some 929,some 930,some 931,some 932,some 933,some 934,some 935,some 936,some 937,some 477,some 474,some 475,some 476,none,none,none,none,none,none,none,none,none,none]
  | 43 => [some 938,some 939,some 940,some 941,some 942,some 943,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 478,some 474,some 475,some 476,some 477,none,none,none,none,none,none,none,none,none]
  | 44 => [some 964,some 965,some 966,some 967,some 968,some 969,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 552,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 45 => [some 970,some 971,some 972,some 973,some 974,some 975,some 455,some 454,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 553,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 46 => [some 976,some 977,some 978,some 979,some 980,some 981,some 456,some 454,some 455,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 554,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 47 => [some 982,some 983,some 984,some 985,some 986,some 987,some 457,some 454,some 455,some 456,some 458,some 459,some 460,some 461,some 462,some 463,some 555,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 48 => [some 988,some 989,some 990,some 991,some 992,some 993,some 458,some 454,some 455,some 456,some 457,some 459,some 460,some 461,some 462,some 463,some 556,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 49 => [some 994,some 995,some 996,some 997,some 998,some 999,some 459,some 454,some 455,some 456,some 457,some 458,some 460,some 461,some 462,some 463,some 557,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 50 => [some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 460,some 454,some 455,some 456,some 457,some 458,some 459,some 461,some 462,some 463,some 558,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 51 => [some 1006,some 1007,some 1008,some 1009,some 1010,some 1011,some 1012,some 462,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 463,some 550,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 52 => [some 1013,some 1014,some 1015,some 1016,some 1017,some 1018,some 1019,some 463,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 462,some 551,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 53 => [some 1020,some 1021,some 1022,some 1023,some 1024,some 1025,some 1026,some 1027,some 461,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 549,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 54 => [some 1028,some 1029,some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 1042,some 440,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 55 => [some 1043,some 1044,some 1045,some 1046,some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 1054,some 1055,some 1056,some 1057,some 441,some 543,some 542,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 56 => [some 1058,some 1059,some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 442,some 544,some 542,some 543,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 57 => [some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 443,some 545,some 542,some 543,some 544,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 58 => [some 1088,some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 444,some 546,some 542,some 543,some 544,some 545,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 59 => [some 1103,some 1104,some 1105,some 1106,some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 445,some 547,some 542,some 543,some 544,some 545,some 546,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | 60 => [some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 446,some 548,some 542,some 543,some 544,some 545,some 546,some 547,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,503,473]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504,504]
  | 2 => [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505,505]
  | 3 => [47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506,506]
  | 4 => [63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507,507]
  | 5 => [79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508,508]
  | 6 => [95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509,509]
  | 7 => [111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510,510]
  | 8 => [127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511,511]
  | 9 => [143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512]
  | 10 => [159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513,513]
  | 11 => [175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514]
  | 12 => [191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515,515]
  | 13 => [207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527]
  | 14 => [223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528]
  | 15 => [239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529]
  | 16 => [255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530]
  | 17 => [271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531]
  | 18 => [287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532]
  | 19 => [303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533]
  | 20 => [319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534]
  | 21 => [335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535]
  | 22 => [351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536]
  | 23 => [367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,522,522,522,522,522,522,522,522,522,522,522,522,522,522,522,522,522,522,472]
  | 24 => [388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,523,523,523,523,523,523,523,523,523,523,523,523,523,523,523,468]
  | 25 => [412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,524,524,524,524,524,524,524,524,524,524,524,524,524,524,524,469]
  | 26 => [436,437,438,439,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,525,525,525,525,525,525,525,525,525,525,525,525,525,525,525,470]
  | 27 => [499,500,501,502,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,526,526,526,526,526,526,526,526,526,526,526,526,526,526,526,471]
  | 28 => [712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,516,516,516,516,516,516,516,516,516,516,516,516,516,516,452]
  | 29 => [737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,517,517,517,517,517,517,517,517,517,517,517,517,517,517,453]
  | 30 => [762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,518,518,518,518,518,518,518,518,518,518,518,518,518,518,464]
  | 31 => [787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,519,519,519,519,519,519,519,519,519,519,519,519,519,519,465]
  | 32 => [812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,520,520,520,520,520,520,520,520,520,520,520,520,520,520,466]
  | 33 => [837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860,861,521,521,521,521,521,521,521,521,521,521,521,521,521,521,467]
  | 34 => [862,863,864,865,537,537,537,537,537,537,537,537,537,537,537,447,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559]
  | 35 => [866,867,868,869,538,538,538,538,538,538,538,538,538,538,538,448,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560]
  | 36 => [870,871,872,873,539,539,539,539,539,539,539,539,539,539,539,449,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561,561]
  | 37 => [874,875,876,877,540,540,540,540,540,540,540,540,540,540,540,450,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562]
  | 38 => [878,879,880,881,541,541,541,541,541,541,541,541,541,541,541,451,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563]
  | 39 => [882,883,474,474,474,474,474,474,474,474,474,474,474,474,474,474,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564]
  | 40 => [884,885,475,475,475,475,475,475,475,475,475,475,475,475,475,475,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565]
  | 41 => [886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,476,476,476,476,476,476,476,476,476,476,476,476,476,476]
  | 42 => [912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,477,477,477,477,477,477,477,477,477,477,477,477,477,477]
  | 43 => [938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,478,478,478,478,478,478,478,478,478,478,478,478,478,478]
  | 44 => [964,965,966,967,968,969,454,454,454,454,454,454,454,454,454,454,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552]
  | 45 => [970,971,972,973,974,975,455,455,455,455,455,455,455,455,455,455,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553,553]
  | 46 => [976,977,978,979,980,981,456,456,456,456,456,456,456,456,456,456,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554]
  | 47 => [982,983,984,985,986,987,457,457,457,457,457,457,457,457,457,457,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555,555]
  | 48 => [988,989,990,991,992,993,458,458,458,458,458,458,458,458,458,458,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556]
  | 49 => [994,995,996,997,998,999,459,459,459,459,459,459,459,459,459,459,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557]
  | 50 => [1000,1001,1002,1003,1004,1005,460,460,460,460,460,460,460,460,460,460,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558]
  | 51 => [1006,1007,1008,1009,1010,1011,1012,462,462,462,462,462,462,462,462,462,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550]
  | 52 => [1013,1014,1015,1016,1017,1018,1019,463,463,463,463,463,463,463,463,463,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551]
  | 53 => [1020,1021,1022,1023,1024,1025,1026,1027,461,461,461,461,461,461,461,461,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549]
  | 54 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,440,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542]
  | 55 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,441,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543]
  | 56 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,442,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544]
  | 57 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,443,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545]
  | 58 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,444,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546]
  | 59 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,445,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547]
  | 60 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,446,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1237940039285380274899124224,2495529920464179284320456769,3753119801642978293741789314,5010709682821777303163121859,6268299564000576312584454404,7525889445179375322005786949,8783479326358174331427119494,10041069207536973340848452039,11298659088715772350269784584,12556248969894571359691117129,13813838851073370369112449674,15071428732252169378533782219,16329018613430968387955114764,17586608494609767397376447309,18844198375788566406797779854,20101788256967365416219112399,21359378138146164425640444944,22616968019324963435061777489,23874557900503762444483110034,25132147781682561453904442579,26389737662861360463325775124,27647327544040159472747107669,28904917425218958482168440214,28924567267112377216690648535,30182157148291176226111714775,31439746954511777094745294360,31439747029469975235533313625,43268639947055656368838383193,65375623568841245234583722275,33031072319896088240240068574,32697336910648774244954646170,10040757305284698808794326682,16623454339781276672707310217,69142876288991334908729557966,43072141528121629798950743672,43614099747,0,0,0,0,0,0,0,33954926791827573254368788480,35212516673006367795940538075,35212516673006372263797311260,36470106554185171273218643804,37727696435345669941297010525,37727696435363970282639976350,38985286316542769292061304734,40242876122763370160694622175,40242876197721568301482641440,41500466078900367310886930464,42757748931299581652598397025,47788108455996477347849975970,51561185128330759385183582630,51561185128330759386274634345,52818775009509558395695966890,54076364890670057063774333610,54076364890688357405117299435,56591544653027655082616732395,60364314221624154310345157550,64136776911339160344904277040,66652263627518149358525562099,67909853583655146508751691125,69167443464833945518173285814,70425033346012744527594622455,71682623227191543537015955064,74178153147655722821336411834,75455085841948355897553043195,287839480860625993977660] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (10 : Fin 18) :=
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
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 10)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 10))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R10


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R10
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (10 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (10 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (10 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (10 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R10


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R10

def spec (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨503,566,629,24,[24],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222],[]⟩
  | 1 => ⟨503,566,629,24,[25,24],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238],[]⟩
  | 2 => ⟨503,566,629,24,[26,24,25],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254],[]⟩
  | 3 => ⟨503,566,629,24,[27,24,25,26],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270],[]⟩
  | 4 => ⟨503,566,629,24,[28,24,25,26,27],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286],[]⟩
  | 5 => ⟨503,566,629,24,[29,24,25,26,27,28],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302],[]⟩
  | 6 => ⟨503,566,629,24,[30,24,25,26,27,28,29],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318],[]⟩
  | 7 => ⟨503,566,629,24,[31,24,25,26,27,28,29,30],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334],[]⟩
  | 8 => ⟨503,566,629,24,[32,24,25,26,27,28,29,30,31],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350],[]⟩
  | 9 => ⟨503,566,629,24,[33,24,25,26,27,28,29,30,31,32],[9,10,11,12,13,14,15,16,17,18,19,20,21,22],[351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366],[]⟩
  | 10 => ⟨440,503,629,24,[34],[10,11,12,13,14,15,16,17,18,19,20,21,22],[882,883],[61,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62]⟩
  | 11 => ⟨440,503,629,24,[35,34],[11,12,13,14,15,16,17,18,19,20,21,22],[884,885],[62,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]⟩
  | 12 => ⟨440,503,629,24,[36,34,35],[12,13,14,15,16,17,18,19,20,21,22],[886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911],[]⟩
  | 13 => ⟨440,503,629,24,[37,34,35,36],[13,14,15,16,17,18,19,20,21,22],[912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937],[]⟩
  | 14 => ⟨440,503,629,24,[38,34,35,36,37],[14,15,16,17,18,19,20,21,22],[938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963],[]⟩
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

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R10.rawLabels i

def donorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def owner (i : Fin 15) : ℕ := (#[8,8,8,8,8,8,8,8,8,8,7,7,7,7,7] : Array ℕ)[i.val]!
def offset (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 15) : ℕ := (#[13,14,15,16,17,18,19,20,21,22,39,40,41,42,43] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R10



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R10
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R10
noncomputable section

def unitSeat (i : Fin 46) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 15) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R10.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 46 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inl 43,.inl 44,.inl 45] : Array (Fin 46 ⊕ Fin 15))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 46) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,473]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,504,503,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 2 => [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,505,503,504,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 3 => [47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,506,503,504,505,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 4 => [63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,507,503,504,505,506,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 5 => [79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,508,503,504,505,506,507,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 6 => [95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,509,503,504,505,506,507,508,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 7 => [111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,510,503,504,505,506,507,508,509,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 8 => [127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,511,503,504,505,506,507,508,509,510,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 9 => [143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,512,503,504,505,506,507,508,509,510,511,513,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 10 => [159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,513,503,504,505,506,507,508,509,510,511,512,514,515,516,517,518,519,520,521,522,523,524,525,526]
  | 11 => [175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,514,503,504,505,506,507,508,509,510,511,512,513,515,516,517,518,519,520,521,522,523,524,525,526]
  | 12 => [191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,515,503,504,505,506,507,508,509,510,511,512,513,514,516,517,518,519,520,521,522,523,524,525,526]
  | 13 => [367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,522,503,504,505,506,507,508,509,510,511,512,513,514,515,523,524,525,526,472]
  | 14 => [388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,523,503,504,505,506,507,508,509,510,511,512,513,514,515,522,468]
  | 15 => [412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,524,503,504,505,506,507,508,509,510,511,512,513,514,515,522,469]
  | 16 => [436,437,438,439,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,525,503,504,505,506,507,508,509,510,511,512,513,514,515,522,470]
  | 17 => [499,500,501,502,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,526,503,504,505,506,507,508,509,510,511,512,513,514,515,522,471]
  | 18 => [712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,516,503,504,505,506,507,508,509,510,511,512,513,514,515,452]
  | 19 => [737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,517,503,504,505,506,507,508,509,510,511,512,513,514,515,453]
  | 20 => [762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,518,503,504,505,506,507,508,509,510,511,512,513,514,515,464]
  | 21 => [787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,519,503,504,505,506,507,508,509,510,511,512,513,514,515,465]
  | 22 => [812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,520,503,504,505,506,507,508,509,510,511,512,513,514,515,466]
  | 23 => [837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860,861,521,503,504,505,506,507,508,509,510,511,512,513,514,515,467]
  | 24 => [862,863,864,865,537,527,528,529,530,531,532,533,534,535,536,447,559,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,560,561,562,563,564,565]
  | 25 => [866,867,868,869,538,527,528,529,530,531,532,533,534,535,536,448,560,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,561,562,563,564,565]
  | 26 => [870,871,872,873,539,527,528,529,530,531,532,533,534,535,536,449,561,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,562,563,564,565]
  | 27 => [874,875,876,877,540,527,528,529,530,531,532,533,534,535,536,450,562,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,563,564,565]
  | 28 => [878,879,880,881,541,527,528,529,530,531,532,533,534,535,536,451,563,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,564,565]
  | 29 => [964,965,966,967,968,969,454,455,456,457,458,459,460,461,462,463,552,542,543,544,545,546,547,548,549,550,551,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 30 => [970,971,972,973,974,975,455,454,456,457,458,459,460,461,462,463,553,542,543,544,545,546,547,548,549,550,551,552,554,555,556,557,558,559,560,561,562,563,564,565]
  | 31 => [976,977,978,979,980,981,456,454,455,457,458,459,460,461,462,463,554,542,543,544,545,546,547,548,549,550,551,552,553,555,556,557,558,559,560,561,562,563,564,565]
  | 32 => [982,983,984,985,986,987,457,454,455,456,458,459,460,461,462,463,555,542,543,544,545,546,547,548,549,550,551,552,553,554,556,557,558,559,560,561,562,563,564,565]
  | 33 => [988,989,990,991,992,993,458,454,455,456,457,459,460,461,462,463,556,542,543,544,545,546,547,548,549,550,551,552,553,554,555,557,558,559,560,561,562,563,564,565]
  | 34 => [994,995,996,997,998,999,459,454,455,456,457,458,460,461,462,463,557,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,558,559,560,561,562,563,564,565]
  | 35 => [1000,1001,1002,1003,1004,1005,460,454,455,456,457,458,459,461,462,463,558,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,559,560,561,562,563,564,565]
  | 36 => [1006,1007,1008,1009,1010,1011,1012,462,454,455,456,457,458,459,460,463,550,542,543,544,545,546,547,548,549,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 37 => [1013,1014,1015,1016,1017,1018,1019,463,454,455,456,457,458,459,460,462,551,542,543,544,545,546,547,548,549,550,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 38 => [1020,1021,1022,1023,1024,1025,1026,1027,461,454,455,456,457,458,459,460,549,542,543,544,545,546,547,548,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 39 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,440,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 40 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,441,543,542,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 41 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,442,544,542,543,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 42 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,443,545,542,543,544,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 43 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,444,546,542,543,544,545,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 44 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,445,547,542,543,544,545,546,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | 45 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,446,548,542,543,544,545,546,547,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565]
  | _ => []


abbrev frameR10 : MidFrames 103 mass := catalogFrames massFits massOverlap (10 : Fin 18)

private theorem unitOK (i : Fin 46) : UnitListOK 1133 (start 10) (mass 10) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR10 : UnitBlock (I:=Fin 46) (b:=103) (lab roster (10 : Fin 18)) :=
  listedUnitBlock (lab roster 10) (label_readback 10) unitLabel unitOK

def donor (i : Fin 15) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 15) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (10 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 15) : (spec i).receiverStart = start 10 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 15) : next (donor i) ≠ 10 := by
  fin_cases i <;> decide +kernel

def catalogBankR10 (i : Fin 15) : CatalogBank roster next frameR10 (10 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 10) (label_readback 10) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR10 : CatalogMiddle roster next frameR10 (10 : Fin 18) (Fin 46) (Fin 15) (Fin 61) where
  unit := unitBlockR10
  bank := catalogBankR10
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

private theorem maskPaint (i : Fin 15) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 10 := by
  fin_cases i <;> decide +kernel

def maskR10 (i : Fin 15) : CatalogMaskTrace (middleR10.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR10.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 15) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 15) (h : middleR10.decode s = .inr i)
    (k : Fin (middleR10.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR10.bank i).order (.inl (.inr k))).val]! =
      start (middleR10.bank i).donor + coreWidth (middleR10.bank i).donor
        + (maskR10 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR10.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR10.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR10
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R10


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R10
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R10
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 46) (j : Fin 40) :
    some (unitBlockR10.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 15) (j : Fin 40) :
    ((catalogBankR10 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR10 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R10.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
    (middleR10.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR10,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR10,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR10 (s : Fin 61) (j : Fin 40) : R10.rawTag s j = middleR10.tag s j :=
  rawBands.tag_eq_of_readback 10 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR10.tag middleTagValue s j

#print axioms tagAgreeR10
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R10


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R10
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver10 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (10 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR10 tagAgreeR10 maskR10 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver10
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R10
