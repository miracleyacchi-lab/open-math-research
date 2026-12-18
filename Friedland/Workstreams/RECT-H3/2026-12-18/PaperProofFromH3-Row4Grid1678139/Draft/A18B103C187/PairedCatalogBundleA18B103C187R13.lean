import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R13
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 1 => [some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 693,some 692,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 2 => [some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 694,some 692,some 693,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 3 => [some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 695,some 692,some 693,some 694,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 4 => [some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 696,some 692,some 693,some 694,some 695,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 5 => [some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 697,some 692,some 693,some 694,some 695,some 696,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 6 => [some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 698,some 692,some 693,some 694,some 695,some 696,some 697,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 7 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 699,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 8 => [some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 700,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 9 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 701,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 10 => [some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 702,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 11 => [some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 703,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 12 => [some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 704,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715]
  | 13 => [some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 716,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 717,some 716,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 718,some 716,some 717,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 719,some 716,some 717,some 718,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 720,some 716,some 717,some 718,some 719,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 721,some 716,some 717,some 718,some 719,some 720,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 722,some 716,some 717,some 718,some 719,some 720,some 721,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 723,some 716,some 717,some 718,some 719,some 720,some 721,some 722,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 336,some 705,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 640,some 754,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753]
  | 22 => [some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 706,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 641]
  | 23 => [some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 707,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 653]
  | 24 => [some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 708,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 654]
  | 25 => [some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 709,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 655]
  | 26 => [some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 710,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 656]
  | 27 => [some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 711,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 657]
  | 28 => [some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 712,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 658]
  | 29 => [some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 713,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 659]
  | 30 => [some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 714,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 660]
  | 31 => [some 562,some 563,some 715,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 753,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 754]
  | 32 => [some 564,some 565,some 566,some 567,some 568,some 569,some 724,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 633,some 736,some 731,some 732,some 733,some 734,some 735,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 33 => [some 570,some 571,some 572,some 573,some 574,some 575,some 725,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 634,some 737,some 731,some 732,some 733,some 734,some 735,some 736,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 34 => [some 576,some 577,some 578,some 579,some 580,some 581,some 726,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 635,some 738,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 35 => [some 582,some 583,some 584,some 585,some 586,some 587,some 727,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 636,some 739,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 36 => [some 588,some 589,some 590,some 591,some 592,some 593,some 728,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 637,some 740,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 37 => [some 594,some 595,some 596,some 597,some 598,some 599,some 729,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 638,some 741,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 38 => [some 600,some 601,some 602,some 603,some 604,some 605,some 730,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 639,some 742,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 39 => [some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 668,some 661,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 40 => [some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 881,some 662,some 661,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 41 => [some 882,some 883,some 884,some 885,some 886,some 887,some 888,some 889,some 890,some 891,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 905,some 663,some 661,some 662,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 42 => [some 906,some 907,some 908,some 909,some 910,some 911,some 912,some 913,some 914,some 915,some 916,some 917,some 918,some 919,some 920,some 921,some 922,some 923,some 924,some 925,some 926,some 927,some 928,some 929,some 664,some 661,some 662,some 663,none,none,none,none,none,none,none,none,none,none,none,none]
  | 43 => [some 930,some 931,some 932,some 933,some 934,some 935,some 936,some 937,some 938,some 939,some 940,some 941,some 942,some 943,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 665,some 661,some 662,some 663,some 664,none,none,none,none,none,none,none,none,none,none,none]
  | 44 => [some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967,some 968,some 969,some 970,some 971,some 972,some 973,some 974,some 975,some 976,some 977,some 666,some 661,some 662,some 663,some 664,some 665,none,none,none,none,none,none,none,none,none,none]
  | 45 => [some 978,some 979,some 980,some 981,some 982,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 667,some 661,some 662,some 663,some 664,some 665,some 666,none,none,none,none,none,none,none,none,none]
  | 46 => [some 1002,some 1003,some 1004,some 1005,some 1006,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 751,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 752,some 753,some 754]
  | 47 => [some 1007,some 1008,some 1009,some 1010,some 1011,some 643,some 642,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 752,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 753,some 754]
  | 48 => [some 1012,some 1013,some 1014,some 1015,some 1016,some 1017,some 645,some 642,some 643,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 743,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 49 => [some 1018,some 1019,some 1020,some 1021,some 1022,some 1023,some 646,some 642,some 643,some 645,some 647,some 648,some 649,some 650,some 651,some 652,some 744,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 50 => [some 1024,some 1025,some 1026,some 1027,some 1028,some 1029,some 647,some 642,some 643,some 645,some 646,some 648,some 649,some 650,some 651,some 652,some 745,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 51 => [some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 648,some 642,some 643,some 645,some 646,some 647,some 649,some 650,some 651,some 652,some 746,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 52 => [some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 649,some 642,some 643,some 645,some 646,some 647,some 648,some 650,some 651,some 652,some 747,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 53 => [some 1042,some 1043,some 1044,some 1045,some 1046,some 1047,some 650,some 642,some 643,some 645,some 646,some 647,some 648,some 649,some 651,some 652,some 748,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 749,some 750,some 751,some 752,some 753,some 754]
  | 54 => [some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 651,some 642,some 643,some 645,some 646,some 647,some 648,some 649,some 650,some 652,some 749,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 750,some 751,some 752,some 753,some 754]
  | 55 => [some 1054,some 1055,some 1056,some 1057,some 1058,some 1059,some 652,some 642,some 643,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 750,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 751,some 752,some 753,some 754]
  | 56 => [some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 644,some 642,some 643,some 735,some 731,some 732,some 733,some 734,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 57 => [some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 629,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 58 => [some 1088,some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 630,some 732,some 731,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 59 => [some 1103,some 1104,some 1105,some 1106,some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 631,some 733,some 731,some 732,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | 60 => [some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 632,some 734,some 731,some 732,some 733,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692]
  | 1 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693]
  | 2 => [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694]
  | 3 => [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695]
  | 4 => [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696]
  | 5 => [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697]
  | 6 => [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698]
  | 7 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699]
  | 8 => [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700]
  | 9 => [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701]
  | 10 => [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702]
  | 11 => [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703]
  | 12 => [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704]
  | 13 => [208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716]
  | 14 => [224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717]
  | 15 => [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718]
  | 16 => [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719]
  | 17 => [272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720]
  | 18 => [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721]
  | 19 => [304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722]
  | 20 => [320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723]
  | 21 => [336,705,705,705,705,705,705,705,705,705,705,705,705,705,705,640,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754]
  | 22 => [337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,706,706,706,706,706,706,706,706,706,706,706,706,706,706,641]
  | 23 => [362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,707,707,707,707,707,707,707,707,707,707,707,707,707,707,653]
  | 24 => [387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,708,708,708,708,708,708,708,708,708,708,708,708,708,708,654]
  | 25 => [412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,709,709,709,709,709,709,709,709,709,709,709,709,709,709,655]
  | 26 => [437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,710,710,710,710,710,710,710,710,710,710,710,710,710,710,656]
  | 27 => [462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,711,711,711,711,711,711,711,711,711,711,711,711,711,711,657]
  | 28 => [487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,712,712,712,712,712,712,712,712,712,712,712,712,712,712,658]
  | 29 => [512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,713,713,713,713,713,713,713,713,713,713,713,713,713,713,659]
  | 30 => [537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,714,714,714,714,714,714,714,714,714,714,714,714,714,714,660]
  | 31 => [562,563,715,715,715,715,715,715,715,715,715,715,715,715,715,715,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753]
  | 32 => [564,565,566,567,568,569,724,724,724,724,724,724,724,724,724,633,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736]
  | 33 => [570,571,572,573,574,575,725,725,725,725,725,725,725,725,725,634,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737]
  | 34 => [576,577,578,579,580,581,726,726,726,726,726,726,726,726,726,635,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738]
  | 35 => [582,583,584,585,586,587,727,727,727,727,727,727,727,727,727,636,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739]
  | 36 => [588,589,590,591,592,593,728,728,728,728,728,728,728,728,728,637,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740]
  | 37 => [594,595,596,597,598,599,729,729,729,729,729,729,729,729,729,638,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741]
  | 38 => [600,601,602,603,604,605,730,730,730,730,730,730,730,730,730,639,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742]
  | 39 => [606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,668,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661]
  | 40 => [669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,881,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662]
  | 41 => [882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663]
  | 42 => [906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664]
  | 43 => [930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953,665,665,665,665,665,665,665,665,665,665,665,665,665,665,665,665]
  | 44 => [954,955,956,957,958,959,960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,976,977,666,666,666,666,666,666,666,666,666,666,666,666,666,666,666,666]
  | 45 => [978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,667,667,667,667,667,667,667,667,667,667,667,667,667,667,667,667]
  | 46 => [1002,1003,1004,1005,1006,642,642,642,642,642,642,642,642,642,642,642,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751]
  | 47 => [1007,1008,1009,1010,1011,643,643,643,643,643,643,643,643,643,643,643,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752]
  | 48 => [1012,1013,1014,1015,1016,1017,645,645,645,645,645,645,645,645,645,645,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743]
  | 49 => [1018,1019,1020,1021,1022,1023,646,646,646,646,646,646,646,646,646,646,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744]
  | 50 => [1024,1025,1026,1027,1028,1029,647,647,647,647,647,647,647,647,647,647,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745]
  | 51 => [1030,1031,1032,1033,1034,1035,648,648,648,648,648,648,648,648,648,648,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746]
  | 52 => [1036,1037,1038,1039,1040,1041,649,649,649,649,649,649,649,649,649,649,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747]
  | 53 => [1042,1043,1044,1045,1046,1047,650,650,650,650,650,650,650,650,650,650,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748]
  | 54 => [1048,1049,1050,1051,1052,1053,651,651,651,651,651,651,651,651,651,651,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749]
  | 55 => [1054,1055,1056,1057,1058,1059,652,652,652,652,652,652,652,652,652,652,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750]
  | 56 => [1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,644,644,644,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735]
  | 57 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,629,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731]
  | 58 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,630,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732]
  | 59 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,631,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733]
  | 60 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,632,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,1257589881178799009421332545,2515179762357598018842665090,3772769643536397028263997635,5030359524715196037685330180,6287949405893995047106662725,7545539287072794056527995270,8803129168251593065949327815,10060719049430392075370660360,11318308930609191084791992905,12575898811787990094213325450,13833488692966789103634657995,15091078574145588113055990540,16348668455324387122477323085,17606258336503186131898655630,18863848217681985141319988175,20121438098860784150741320720,21379027980039583160162653265,22636617861218382169583985810,23894207742397181179005318355,25151797623575980188426650900,27666977385933578207269315989,28924567267094076875347682710,28924567267112377216690648535,30182157148291176226111976919,31439746954511777094745294360,31439747029469975235533313625,32697336910648774244937602649,33954619763047988586649069210,33954926791827573254375978715,35212516673006372193987049179,35212516673006372263797311260,36470106554185171273218643805,37727696435363684339806492509,37727696435363970282639976350,41500466078882066969560741790,45273235647478566197289167010,49045698337193572231848286500,49046005365973161367431969255,47768453740656959477520431591,31419943597038753357609493909,50303590898386655542110439130,50303595247151960376853301800,13813526948821093881273813544,20101477778920853603341919564,70503320790252149750734337169,58025671209013245927939254368,88047,0,0,0,0,0,0,0,51561185128330759386274634240,52818775009491258054353001065,52818775009509558395695966890,54076364890688357405117299370,55333954771848856073195666155,55333954771867156414538631980,56591544653045955423959964460,59087074573491834366937455469,61621904177742851120302062575,65394673746339350348030487730,69167136436054356382589607220,70425033346012744527594356215,71682623227191543537015955064,74178153147655722821336411834,75455085841948355897553043195,287839480860625993977660] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (13 : Fin 18) :=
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
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 13)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 13))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R13


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R13
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (13 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (13 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (13 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (13 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R13


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R13

def spec (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨692,755,818,24,[24],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223],[]⟩
  | 1 => ⟨692,755,818,24,[25,24],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239],[]⟩
  | 2 => ⟨692,755,818,24,[26,24,25],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255],[]⟩
  | 3 => ⟨692,755,818,24,[27,24,25,26],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271],[]⟩
  | 4 => ⟨692,755,818,24,[28,24,25,26,27],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287],[]⟩
  | 5 => ⟨692,755,818,24,[29,24,25,26,27,28],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303],[]⟩
  | 6 => ⟨692,755,818,24,[30,24,25,26,27,28,29],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319],[]⟩
  | 7 => ⟨692,755,818,24,[31,24,25,26,27,28,29,30],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335],[]⟩
  | 8 => ⟨629,692,818,24,[39,32],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628],[]⟩
  | 9 => ⟨629,692,818,24,[40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,33,32],[9,10,11,12,13,14,15,16,17,18,19,20,21,22],[881],[]⟩
  | 10 => ⟨629,692,818,24,[34,32,33],[10,11,12,13,14,15,16,17,18,19,20,21,22],[882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905],[]⟩
  | 11 => ⟨629,692,818,24,[35,32,33,34],[11,12,13,14,15,16,17,18,19,20,21,22],[906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929],[]⟩
  | 12 => ⟨629,692,818,24,[36,32,33,34,35],[12,13,14,15,16,17,18,19,20,21,22],[930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953],[]⟩
  | 13 => ⟨629,692,818,24,[37,32,33,34,35,36],[13,14,15,16,17,18,19,20,21,22],[954,955,956,957,958,959,960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,976,977],[]⟩
  | 14 => ⟨629,692,818,24,[38,32,33,34,35,36,37],[14,15,16,17,18,19,20,21,22],[978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001],[]⟩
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
  | 8 => [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 9 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,23]
  | 10 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 11 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 12 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 13 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 14 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | _ => []

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R13.rawLabels i

def donorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def owner (i : Fin 15) : ℕ := (#[11,11,11,11,11,11,11,11,10,10,10,10,10,10,10] : Array ℕ)[i.val]!
def offset (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 15) : ℕ := (#[13,14,15,16,17,18,19,20,39,40,41,42,43,44,45] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R13



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R13
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R13
noncomputable section

def unitSeat (i : Fin 46) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 15) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R13.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 46 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inl 43,.inl 44,.inl 45] : Array (Fin 46 ⊕ Fin 15))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 46) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 1 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,693,692,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 2 => [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,694,692,693,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 3 => [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,695,692,693,694,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 4 => [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,696,692,693,694,695,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 5 => [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,697,692,693,694,695,696,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 6 => [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,698,692,693,694,695,696,697,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 7 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,699,692,693,694,695,696,697,698,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 8 => [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,700,692,693,694,695,696,697,698,699,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 9 => [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,701,692,693,694,695,696,697,698,699,700,702,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 10 => [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,702,692,693,694,695,696,697,698,699,700,701,703,704,705,706,707,708,709,710,711,712,713,714,715]
  | 11 => [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,703,692,693,694,695,696,697,698,699,700,701,702,704,705,706,707,708,709,710,711,712,713,714,715]
  | 12 => [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,704,692,693,694,695,696,697,698,699,700,701,702,703,705,706,707,708,709,710,711,712,713,714,715]
  | 13 => [336,705,692,693,694,695,696,697,698,699,700,701,702,703,704,640,754,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753]
  | 14 => [337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,706,692,693,694,695,696,697,698,699,700,701,702,703,704,641]
  | 15 => [362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,707,692,693,694,695,696,697,698,699,700,701,702,703,704,653]
  | 16 => [387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,708,692,693,694,695,696,697,698,699,700,701,702,703,704,654]
  | 17 => [412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,709,692,693,694,695,696,697,698,699,700,701,702,703,704,655]
  | 18 => [437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,710,692,693,694,695,696,697,698,699,700,701,702,703,704,656]
  | 19 => [462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,711,692,693,694,695,696,697,698,699,700,701,702,703,704,657]
  | 20 => [487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,712,692,693,694,695,696,697,698,699,700,701,702,703,704,658]
  | 21 => [512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,713,692,693,694,695,696,697,698,699,700,701,702,703,704,659]
  | 22 => [537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,714,692,693,694,695,696,697,698,699,700,701,702,703,704,660]
  | 23 => [562,563,715,692,693,694,695,696,697,698,699,700,701,702,703,704,753,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,754]
  | 24 => [564,565,566,567,568,569,724,716,717,718,719,720,721,722,723,633,736,731,732,733,734,735,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 25 => [570,571,572,573,574,575,725,716,717,718,719,720,721,722,723,634,737,731,732,733,734,735,736,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 26 => [576,577,578,579,580,581,726,716,717,718,719,720,721,722,723,635,738,731,732,733,734,735,736,737,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 27 => [582,583,584,585,586,587,727,716,717,718,719,720,721,722,723,636,739,731,732,733,734,735,736,737,738,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 28 => [588,589,590,591,592,593,728,716,717,718,719,720,721,722,723,637,740,731,732,733,734,735,736,737,738,739,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 29 => [594,595,596,597,598,599,729,716,717,718,719,720,721,722,723,638,741,731,732,733,734,735,736,737,738,739,740,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 30 => [600,601,602,603,604,605,730,716,717,718,719,720,721,722,723,639,742,731,732,733,734,735,736,737,738,739,740,741,743,744,745,746,747,748,749,750,751,752,753,754]
  | 31 => [1002,1003,1004,1005,1006,642,643,644,645,646,647,648,649,650,651,652,751,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,752,753,754]
  | 32 => [1007,1008,1009,1010,1011,643,642,644,645,646,647,648,649,650,651,652,752,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,753,754]
  | 33 => [1012,1013,1014,1015,1016,1017,645,642,643,646,647,648,649,650,651,652,743,731,732,733,734,735,736,737,738,739,740,741,742,744,745,746,747,748,749,750,751,752,753,754]
  | 34 => [1018,1019,1020,1021,1022,1023,646,642,643,645,647,648,649,650,651,652,744,731,732,733,734,735,736,737,738,739,740,741,742,743,745,746,747,748,749,750,751,752,753,754]
  | 35 => [1024,1025,1026,1027,1028,1029,647,642,643,645,646,648,649,650,651,652,745,731,732,733,734,735,736,737,738,739,740,741,742,743,744,746,747,748,749,750,751,752,753,754]
  | 36 => [1030,1031,1032,1033,1034,1035,648,642,643,645,646,647,649,650,651,652,746,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,747,748,749,750,751,752,753,754]
  | 37 => [1036,1037,1038,1039,1040,1041,649,642,643,645,646,647,648,650,651,652,747,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,748,749,750,751,752,753,754]
  | 38 => [1042,1043,1044,1045,1046,1047,650,642,643,645,646,647,648,649,651,652,748,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,749,750,751,752,753,754]
  | 39 => [1048,1049,1050,1051,1052,1053,651,642,643,645,646,647,648,649,650,652,749,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,750,751,752,753,754]
  | 40 => [1054,1055,1056,1057,1058,1059,652,642,643,645,646,647,648,649,650,651,750,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,751,752,753,754]
  | 41 => [1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,644,642,643,735,731,732,733,734,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 42 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,629,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 43 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,630,732,731,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 44 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,631,733,731,732,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | 45 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,632,734,731,732,733,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754]
  | _ => []


abbrev frameR13 : MidFrames 103 mass := catalogFrames massFits massOverlap (13 : Fin 18)

private theorem unitOK (i : Fin 46) : UnitListOK 1133 (start 13) (mass 13) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR13 : UnitBlock (I:=Fin 46) (b:=103) (lab roster (13 : Fin 18)) :=
  listedUnitBlock (lab roster 13) (label_readback 13) unitLabel unitOK

def donor (i : Fin 15) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 15) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (13 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 15) : (spec i).receiverStart = start 13 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 15) : next (donor i) ≠ 13 := by
  fin_cases i <;> decide +kernel

def catalogBankR13 (i : Fin 15) : CatalogBank roster next frameR13 (13 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 13) (label_readback 13) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR13 : CatalogMiddle roster next frameR13 (13 : Fin 18) (Fin 46) (Fin 15) (Fin 61) where
  unit := unitBlockR13
  bank := catalogBankR13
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

private theorem maskPaint (i : Fin 15) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 13 := by
  fin_cases i <;> decide +kernel

def maskR13 (i : Fin 15) : CatalogMaskTrace (middleR13.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR13.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 15) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 15) (h : middleR13.decode s = .inr i)
    (k : Fin (middleR13.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR13.bank i).order (.inl (.inr k))).val]! =
      start (middleR13.bank i).donor + coreWidth (middleR13.bank i).donor
        + (maskR13 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR13.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR13.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR13
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R13


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R13
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R13
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 46) (j : Fin 40) :
    some (unitBlockR13.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 15) (j : Fin 40) :
    ((catalogBankR13 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR13 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R13.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
    (middleR13.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR13,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR13,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR13 (s : Fin 61) (j : Fin 40) : R13.rawTag s j = middleR13.tag s j :=
  rawBands.tag_eq_of_readback 13 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR13.tag middleTagValue s j

#print axioms tagAgreeR13
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R13


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R13
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver13 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (13 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR13 tagAgreeR13 maskR13 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver13
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R13
