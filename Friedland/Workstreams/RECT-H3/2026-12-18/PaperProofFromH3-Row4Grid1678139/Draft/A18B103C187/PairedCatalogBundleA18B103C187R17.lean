import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R17
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 1 => [some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 945,some 944,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 2 => [some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 946,some 944,some 945,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 3 => [some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 947,some 944,some 945,some 946,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 4 => [some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 948,some 944,some 945,some 946,some 947,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 5 => [some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 949,some 944,some 945,some 946,some 947,some 948,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 6 => [some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 950,some 944,some 945,some 946,some 947,some 948,some 949,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 7 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 951,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 8 => [some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 952,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 9 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 953,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 10 => [some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 954,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 11 => [some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 955,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967]
  | 12 => [some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 968,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 969,some 968,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 970,some 968,some 969,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 971,some 968,some 969,some 970,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 972,some 968,some 969,some 970,some 971,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 973,some 968,some 969,some 970,some 971,some 972,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 964,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 965,some 966,some 967]
  | 19 => [some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 965,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 964]
  | 20 => [some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 966,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 964]
  | 21 => [some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 967,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 964]
  | 22 => [some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 956,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 891]
  | 23 => [some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 957,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 905]
  | 24 => [some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 958,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 906]
  | 25 => [some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 959,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 907]
  | 26 => [some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 960,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 908]
  | 27 => [some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 961,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 909]
  | 28 => [some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 962,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 910]
  | 29 => [some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 963,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 911]
  | 30 => [some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 974,some 968,some 969,some 970,some 971,some 972,some 973,some 882,some 985,some 983,some 984,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 31 => [some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 975,some 968,some 969,some 970,some 971,some 972,some 973,some 883,some 986,some 983,some 984,some 985,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 32 => [some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 976,some 968,some 969,some 970,some 971,some 972,some 973,some 884,some 987,some 983,some 984,some 985,some 986,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 33 => [some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 977,some 968,some 969,some 970,some 971,some 972,some 973,some 885,some 988,some 983,some 984,some 985,some 986,some 987,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 34 => [some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 978,some 968,some 969,some 970,some 971,some 972,some 973,some 886,some 989,some 983,some 984,some 985,some 986,some 987,some 988,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 35 => [some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 979,some 968,some 969,some 970,some 971,some 972,some 973,some 887,some 990,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 36 => [some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 980,some 968,some 969,some 970,some 971,some 972,some 973,some 888,some 991,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 37 => [some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 981,some 968,some 969,some 970,some 971,some 972,some 973,some 889,some 992,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 38 => [some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 982,some 968,some 969,some 970,some 971,some 972,some 973,some 890,some 993,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 39 => [some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 912,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 40 => [some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 914,some 912,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 41 => [some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 915,some 912,some 914,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 42 => [some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 916,some 912,some 914,some 915,none,none,none,none,none,none,none,none,none,none,none,none]
  | 43 => [some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 917,some 912,some 914,some 915,some 916,none,none,none,none,none,none,none,none,none,none,none]
  | 44 => [some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 798,some 799,some 800,some 801,some 802,some 803,some 804,some 805,some 806,some 807,some 808,some 809,some 810,some 811,some 812,some 918,some 912,some 914,some 915,some 916,some 917,none,none,none,none,none,none,none,none,none,none]
  | 45 => [some 813,some 814,some 815,some 816,some 817,some 818,some 819,some 820,some 821,some 822,some 823,some 824,some 825,some 826,some 827,some 828,some 829,some 830,some 831,some 832,some 833,some 834,some 835,some 836,some 919,some 912,some 914,some 915,some 916,some 917,some 918,none,none,none,none,none,none,none,none,none]
  | 46 => [some 837,some 838,some 839,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 994,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 47 => [some 840,some 841,some 842,some 893,some 892,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 995,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 48 => [some 843,some 844,some 845,some 894,some 892,some 893,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 996,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 49 => [some 846,some 847,some 848,some 895,some 892,some 893,some 894,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 997,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 50 => [some 849,some 850,some 851,some 896,some 892,some 893,some 894,some 895,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 998,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 51 => [some 852,some 853,some 854,some 897,some 892,some 893,some 894,some 895,some 896,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 999,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 52 => [some 855,some 856,some 857,some 898,some 892,some 893,some 894,some 895,some 896,some 897,some 899,some 900,some 901,some 902,some 903,some 904,some 1000,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 53 => [some 858,some 859,some 860,some 899,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 900,some 901,some 902,some 903,some 904,some 1001,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 54 => [some 861,some 862,some 863,some 900,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 901,some 902,some 903,some 904,some 1002,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1003,some 1004,some 1005,some 1006]
  | 55 => [some 864,some 865,some 866,some 901,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 902,some 903,some 904,some 1003,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1004,some 1005,some 1006]
  | 56 => [some 867,some 868,some 869,some 902,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 903,some 904,some 1004,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1005,some 1006]
  | 57 => [some 870,some 871,some 872,some 903,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 904,some 1005,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1006]
  | 58 => [some 873,some 874,some 875,some 904,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 1006,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005]
  | 59 => [some 876,some 877,some 878,some 879,some 880,some 920,some 921,some 922,some 923,some 924,some 925,some 926,some 927,some 928,some 913,some 912,some 984,some 983,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | 60 => [some 929,some 930,some 931,some 932,some 933,some 934,some 935,some 936,some 937,some 938,some 939,some 940,some 941,some 942,some 943,some 881,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944,944]
  | 1 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945,945]
  | 2 => [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946,946]
  | 3 => [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947,947]
  | 4 => [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948,948]
  | 5 => [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949,949]
  | 6 => [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950,950]
  | 7 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951,951]
  | 8 => [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952,952]
  | 9 => [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953,953]
  | 10 => [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954,954]
  | 11 => [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955,955]
  | 12 => [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968,968]
  | 13 => [208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969,969]
  | 14 => [224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970,970]
  | 15 => [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971,971]
  | 16 => [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972,972]
  | 17 => [272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973,973]
  | 18 => [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,964,964,964,964,964,964,964,964,964,964,964,964,964,964,964,964]
  | 19 => [312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,965,965,965,965,965,965,965,965,965,965,965,965,965,965]
  | 20 => [338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,966,966,966,966,966,966,966,966,966,966,966,966,966,966]
  | 21 => [364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,967,967,967,967,967,967,967,967,967,967,967,967,967,967]
  | 22 => [390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,956,956,956,956,956,956,956,956,956,956,956,956,956,891]
  | 23 => [416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,957,957,957,957,957,957,957,957,957,957,957,957,957,905]
  | 24 => [442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,958,958,958,958,958,958,958,958,958,958,958,958,958,906]
  | 25 => [468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,959,959,959,959,959,959,959,959,959,959,959,959,959,907]
  | 26 => [494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,960,960,960,960,960,960,960,960,960,960,960,960,960,908]
  | 27 => [520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,961,961,961,961,961,961,961,961,961,961,961,961,961,909]
  | 28 => [546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,962,962,962,962,962,962,962,962,962,962,962,962,962,910]
  | 29 => [572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,963,963,963,963,963,963,963,963,963,963,963,963,963,911]
  | 30 => [598,599,600,601,602,603,604,605,974,974,974,974,974,974,974,882,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985,985]
  | 31 => [606,607,608,609,610,611,612,613,975,975,975,975,975,975,975,883,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986,986]
  | 32 => [614,615,616,617,618,619,620,621,976,976,976,976,976,976,976,884,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987,987]
  | 33 => [622,623,624,625,626,627,628,629,977,977,977,977,977,977,977,885,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988,988]
  | 34 => [630,631,632,633,634,635,636,637,978,978,978,978,978,978,978,886,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989,989]
  | 35 => [638,639,640,641,642,643,644,645,979,979,979,979,979,979,979,887,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990,990]
  | 36 => [646,647,648,649,650,651,652,653,980,980,980,980,980,980,980,888,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991,991]
  | 37 => [654,655,656,657,658,659,660,661,981,981,981,981,981,981,981,889,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992,992]
  | 38 => [662,663,664,665,666,667,668,669,982,982,982,982,982,982,982,890,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993,993]
  | 39 => [670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,912,912,912,912,912,912,912,912,912,912,912,912,912,912,912,912,912]
  | 40 => [693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,914,914,914,914,914,914,914,914,914,914,914,914,914,914,914,914]
  | 41 => [717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915,915]
  | 42 => [741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,916,916,916,916,916,916,916,916,916,916,916,916,916,916,916,916]
  | 43 => [765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,917,917,917,917,917,917,917,917,917,917,917,917,917,917,917,917]
  | 44 => [789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,918,918,918,918,918,918,918,918,918,918,918,918,918,918,918,918]
  | 45 => [813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,919,919,919,919,919,919,919,919,919,919,919,919,919,919,919,919]
  | 46 => [837,838,839,892,892,892,892,892,892,892,892,892,892,892,892,892,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994,994]
  | 47 => [840,841,842,893,893,893,893,893,893,893,893,893,893,893,893,893,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995,995]
  | 48 => [843,844,845,894,894,894,894,894,894,894,894,894,894,894,894,894,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996,996]
  | 49 => [846,847,848,895,895,895,895,895,895,895,895,895,895,895,895,895,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997]
  | 50 => [849,850,851,896,896,896,896,896,896,896,896,896,896,896,896,896,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998,998]
  | 51 => [852,853,854,897,897,897,897,897,897,897,897,897,897,897,897,897,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999]
  | 52 => [855,856,857,898,898,898,898,898,898,898,898,898,898,898,898,898,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000,1000]
  | 53 => [858,859,860,899,899,899,899,899,899,899,899,899,899,899,899,899,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001]
  | 54 => [861,862,863,900,900,900,900,900,900,900,900,900,900,900,900,900,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002,1002]
  | 55 => [864,865,866,901,901,901,901,901,901,901,901,901,901,901,901,901,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003,1003]
  | 56 => [867,868,869,902,902,902,902,902,902,902,902,902,902,902,902,902,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004,1004]
  | 57 => [870,871,872,903,903,903,903,903,903,903,903,903,903,903,903,903,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005,1005]
  | 58 => [873,874,875,904,904,904,904,904,904,904,904,904,904,904,904,904,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006]
  | 59 => [876,877,878,879,880,920,921,922,923,924,925,926,927,928,913,913,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984,984]
  | 60 => [929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,881,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983,983]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,1257589881178799009421332545,2515179762357598018842665090,3772769643536397028263997635,5030359524715196037685330180,6287949405893995047106662725,7545539287072794056527995270,8803129168251593065949327815,10060719049430392075370660360,11318308930609191084791992905,12575898811787990094213325450,13833488692966789103634657995,15091078574145588113055990540,16348668455324387122477323085,17606258336503186131898655630,18863848217681985141319988175,20121438098860784150741320720,21379027980039583160162653265,22636617861218382169583985810,23894207742397176711148545170,23894207742397181179005318355,25151797623575980188426650835,26409387429796581057059964180,26409387504754779197847983445,27666977385933578206178530645,27666977385933578207269315990,28924567267112377216690648535,30182157148272875884769015255,30182157148291176226111981080,31439747029469975235533047320,32697029881869189577227736665,32697336910648774244954646170,33954926791827568786519205530,33954926791827573254375978715,35212516673006372263797311195,36470106479226973132430624540,36470106554185171273218643805,38984979287763184623243614045,41500159050120782642086279135,44015338812478380660928944225,46530518574835978679771609315,49045698337193576698614274405,49046005365973161367431969255,50303595247151960376836258279,51561180331006078375841401384,51561185128330759386274634345,52818775009509558395678923369,54076360093363676394684066474,54076364890688357405117299435,55333954771867156414521588459,56591539855721274413526731564,56591544653045955423959964525,61621597147810340480094755693,67909848786312165087165230257,74197802914590657471146327543,61601940729487670382295904059,36450144810049769992852294898,74197802989549078934945435367,75455392870727940565279952699,31419784535742298605281353792,38961640227042102735537555162,45253273978299654871498762336,1139378927566010114438523301,0,0,0,0,0,0,0,0] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (17 : Fin 18) :=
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
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 17)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 17))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R17


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R17
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (17 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (17 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (17 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (17 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R17


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R17

def spec (i : Fin 13) : BankSpec :=
  match i.val with
  | 0 => ⟨944,1007,1070,24,[24],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207],[]⟩
  | 1 => ⟨944,1007,1070,24,[25,24],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223],[]⟩
  | 2 => ⟨944,1007,1070,24,[26,24,25],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239],[]⟩
  | 3 => ⟨944,1007,1070,24,[27,24,25,26],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255],[]⟩
  | 4 => ⟨944,1007,1070,24,[28,24,25,26,27],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271],[]⟩
  | 5 => ⟨944,1007,1070,24,[29,24,25,26,27,28],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287],[]⟩
  | 6 => ⟨881,944,1070,24,[31],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692],[]⟩
  | 7 => ⟨881,944,1070,24,[33,31],[9,10,11,12,13,14,15,16,17,18,19,20,21,22],[693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716],[]⟩
  | 8 => ⟨881,944,1070,24,[34,31,33],[10,11,12,13,14,15,16,17,18,19,20,21,22],[717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740],[]⟩
  | 9 => ⟨881,944,1070,24,[35,31,33,34],[11,12,13,14,15,16,17,18,19,20,21,22],[741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764],[]⟩
  | 10 => ⟨881,944,1070,24,[36,31,33,34,35],[12,13,14,15,16,17,18,19,20,21,22],[765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788],[]⟩
  | 11 => ⟨881,944,1070,24,[37,31,33,34,35,36],[13,14,15,16,17,18,19,20,21,22],[789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,812],[]⟩
  | 12 => ⟨881,944,1070,24,[38,31,33,34,35,36,37],[14,15,16,17,18,19,20,21,22],[813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 13) : List ℕ :=
  match i.val with
  | 0 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 1 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 2 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 3 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 4 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 5 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 6 => [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 7 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 8 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 9 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 10 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 11 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | 12 => [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  | _ => []

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R17.rawLabels i

def donorMass (i : Fin 13) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 13) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def owner (i : Fin 13) : ℕ := (#[15,15,15,15,15,15,14,14,14,14,14,14,14] : Array ℕ)[i.val]!
def offset (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,7,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 13) : ℕ := (#[12,13,14,15,16,17,39,40,41,42,43,44,45] : Array ℕ)[i.val]!

def rawTag (i : Fin 13) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 13) : BankOK 1133 103 (donorMass i) (successorMass i) 63
    (donorMass i-(103-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 13) : (receipt i).length=40 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 13) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 13) : (receipt i).all (fun j => j<40)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 13) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R17



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R17
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R17
noncomputable section

def unitSeat (i : Fin 48) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 13) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R17.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,7,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 48 ⊕ Fin 13 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inl 43,.inl 44,.inl 45,.inl 46,.inl 47] : Array (Fin 48 ⊕ Fin 13))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 48) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 1 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,945,944,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 2 => [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,946,944,945,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 3 => [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,947,944,945,946,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 4 => [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,948,944,945,946,947,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 5 => [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,949,944,945,946,947,948,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 6 => [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,950,944,945,946,947,948,949,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 7 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,951,944,945,946,947,948,949,950,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 8 => [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,952,944,945,946,947,948,949,950,951,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 9 => [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,953,944,945,946,947,948,949,950,951,952,954,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 10 => [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,954,944,945,946,947,948,949,950,951,952,953,955,956,957,958,959,960,961,962,963,964,965,966,967]
  | 11 => [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,955,944,945,946,947,948,949,950,951,952,953,954,956,957,958,959,960,961,962,963,964,965,966,967]
  | 12 => [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,964,944,945,946,947,948,949,950,951,952,953,954,955,965,966,967]
  | 13 => [312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,965,944,945,946,947,948,949,950,951,952,953,954,955,964]
  | 14 => [338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,966,944,945,946,947,948,949,950,951,952,953,954,955,964]
  | 15 => [364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,967,944,945,946,947,948,949,950,951,952,953,954,955,964]
  | 16 => [390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,956,944,945,946,947,948,949,950,951,952,953,954,955,891]
  | 17 => [416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,957,944,945,946,947,948,949,950,951,952,953,954,955,905]
  | 18 => [442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,958,944,945,946,947,948,949,950,951,952,953,954,955,906]
  | 19 => [468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,959,944,945,946,947,948,949,950,951,952,953,954,955,907]
  | 20 => [494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,960,944,945,946,947,948,949,950,951,952,953,954,955,908]
  | 21 => [520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,961,944,945,946,947,948,949,950,951,952,953,954,955,909]
  | 22 => [546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,962,944,945,946,947,948,949,950,951,952,953,954,955,910]
  | 23 => [572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,963,944,945,946,947,948,949,950,951,952,953,954,955,911]
  | 24 => [598,599,600,601,602,603,604,605,974,968,969,970,971,972,973,882,985,983,984,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 25 => [606,607,608,609,610,611,612,613,975,968,969,970,971,972,973,883,986,983,984,985,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 26 => [614,615,616,617,618,619,620,621,976,968,969,970,971,972,973,884,987,983,984,985,986,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 27 => [622,623,624,625,626,627,628,629,977,968,969,970,971,972,973,885,988,983,984,985,986,987,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 28 => [630,631,632,633,634,635,636,637,978,968,969,970,971,972,973,886,989,983,984,985,986,987,988,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 29 => [638,639,640,641,642,643,644,645,979,968,969,970,971,972,973,887,990,983,984,985,986,987,988,989,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 30 => [646,647,648,649,650,651,652,653,980,968,969,970,971,972,973,888,991,983,984,985,986,987,988,989,990,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 31 => [654,655,656,657,658,659,660,661,981,968,969,970,971,972,973,889,992,983,984,985,986,987,988,989,990,991,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 32 => [662,663,664,665,666,667,668,669,982,968,969,970,971,972,973,890,993,983,984,985,986,987,988,989,990,991,992,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 33 => [837,838,839,892,893,894,895,896,897,898,899,900,901,902,903,904,994,983,984,985,986,987,988,989,990,991,992,993,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 34 => [840,841,842,893,892,894,895,896,897,898,899,900,901,902,903,904,995,983,984,985,986,987,988,989,990,991,992,993,994,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 35 => [843,844,845,894,892,893,895,896,897,898,899,900,901,902,903,904,996,983,984,985,986,987,988,989,990,991,992,993,994,995,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 36 => [846,847,848,895,892,893,894,896,897,898,899,900,901,902,903,904,997,983,984,985,986,987,988,989,990,991,992,993,994,995,996,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 37 => [849,850,851,896,892,893,894,895,897,898,899,900,901,902,903,904,998,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,999,1000,1001,1002,1003,1004,1005,1006]
  | 38 => [852,853,854,897,892,893,894,895,896,898,899,900,901,902,903,904,999,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,1000,1001,1002,1003,1004,1005,1006]
  | 39 => [855,856,857,898,892,893,894,895,896,897,899,900,901,902,903,904,1000,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1001,1002,1003,1004,1005,1006]
  | 40 => [858,859,860,899,892,893,894,895,896,897,898,900,901,902,903,904,1001,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1002,1003,1004,1005,1006]
  | 41 => [861,862,863,900,892,893,894,895,896,897,898,899,901,902,903,904,1002,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1003,1004,1005,1006]
  | 42 => [864,865,866,901,892,893,894,895,896,897,898,899,900,902,903,904,1003,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1004,1005,1006]
  | 43 => [867,868,869,902,892,893,894,895,896,897,898,899,900,901,903,904,1004,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1005,1006]
  | 44 => [870,871,872,903,892,893,894,895,896,897,898,899,900,901,902,904,1005,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1006]
  | 45 => [873,874,875,904,892,893,894,895,896,897,898,899,900,901,902,903,1006,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005]
  | 46 => [876,877,878,879,880,920,921,922,923,924,925,926,927,928,913,912,984,983,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | 47 => [929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,881,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006]
  | _ => []


abbrev frameR17 : MidFrames 103 mass := catalogFrames massFits massOverlap (17 : Fin 18)

private theorem unitOK (i : Fin 48) : UnitListOK 1133 (start 17) (mass 17) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR17 : UnitBlock (I:=Fin 48) (b:=103) (lab roster (17 : Fin 18)) :=
  listedUnitBlock (lab roster 17) (label_readback 17) unitLabel unitOK

def donor (i : Fin 13) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 13) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (17 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 13) : (spec i).receiverStart = start 17 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 13) : next (donor i) ≠ 17 := by
  fin_cases i <;> decide +kernel

def catalogBankR17 (i : Fin 13) : CatalogBank roster next frameR17 (17 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 17) (label_readback 17) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR17 : CatalogMiddle roster next frameR17 (17 : Fin 18) (Fin 48) (Fin 13) (Fin 61) where
  unit := unitBlockR17
  bank := catalogBankR17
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

private theorem maskPaint (i : Fin 13) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 17 := by
  fin_cases i <;> decide +kernel

def maskR17 (i : Fin 13) : CatalogMaskTrace (middleR17.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR17.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 13) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 13) (h : middleR17.decode s = .inr i)
    (k : Fin (middleR17.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR17.bank i).order (.inl (.inr k))).val]! =
      start (middleR17.bank i).donor + coreWidth (middleR17.bank i).donor
        + (maskR17 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR17.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR17.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR17
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R17


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R17
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R17
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 48) (j : Fin 40) :
    some (unitBlockR17.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 13) (j : Fin 40) :
    ((catalogBankR17 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR17 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R17.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
    (middleR17.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR17,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR17,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR17 (s : Fin 61) (j : Fin 40) : R17.rawTag s j = middleR17.tag s j :=
  rawBands.tag_eq_of_readback 17 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR17.tag middleTagValue s j

#print axioms tagAgreeR17
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R17


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R17
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver17 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (17 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR17 tagAgreeR17 maskR17 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver17
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R17
