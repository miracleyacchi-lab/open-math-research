import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R7
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 283]
  | 1 => [some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 315,some 314,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 284]
  | 2 => [some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 316,some 314,some 315,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 285]
  | 3 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 317,some 314,some 315,some 316,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 286]
  | 4 => [some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 318,some 314,some 315,some 316,some 317,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 5 => [some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 319,some 314,some 315,some 316,some 317,some 318,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 6 => [some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 320,some 314,some 315,some 316,some 317,some 318,some 319,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 7 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 321,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 8 => [some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 322,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 9 => [some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 323,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 10 => [some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 324,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 11 => [some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 325,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 12 => [some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 326,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 13 => [some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 327,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 14 => [some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 328,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 15 => [some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 290,some 329,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337]
  | 16 => [some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 338,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 339,some 338,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 340,some 338,some 339,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 341,some 338,some 339,some 340,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 342,some 338,some 339,some 340,some 341,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 343,some 338,some 339,some 340,some 341,some 342,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 344,some 338,some 339,some 340,some 341,some 342,some 343,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 345,some 338,some 339,some 340,some 341,some 342,some 343,some 344,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 346,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 347,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 26 => [some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 336,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 337,some 281]
  | 27 => [some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 337,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 336,some 282]
  | 28 => [some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 330,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 275]
  | 29 => [some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 331,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 276]
  | 30 => [some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 332,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 277]
  | 31 => [some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 333,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 278]
  | 32 => [some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 334,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 279]
  | 33 => [some 792,some 793,some 794,some 795,some 796,some 797,some 798,some 799,some 800,some 801,some 802,some 803,some 804,some 805,some 806,some 807,some 808,some 809,some 810,some 811,some 812,some 813,some 335,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 280]
  | 34 => [some 814,some 815,some 816,some 817,some 348,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 261,some 372,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 373,some 374,some 375,some 376]
  | 35 => [some 818,some 819,some 820,some 821,some 349,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 262,some 373,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 374,some 375,some 376]
  | 36 => [some 822,some 823,some 824,some 825,some 350,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 263,some 374,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 375,some 376]
  | 37 => [some 826,some 827,some 828,some 829,some 351,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 264,some 375,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 376]
  | 38 => [some 830,some 831,some 832,some 833,some 352,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 265,some 376,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375]
  | 39 => [some 834,some 835,some 836,some 837,some 838,some 839,some 840,some 841,some 842,some 843,some 844,some 845,some 846,some 847,some 848,some 849,some 850,some 851,some 852,some 853,some 854,some 855,some 856,some 857,some 858,some 859,some 860,some 861,some 287,none,none,none,none,none,none,none,none,none,none,none]
  | 40 => [some 862,some 863,some 864,some 865,some 866,some 867,some 868,some 869,some 870,some 871,some 872,some 873,some 874,some 875,some 876,some 877,some 878,some 879,some 880,some 881,some 882,some 883,some 884,some 885,some 886,some 887,some 888,some 889,some 288,some 287,none,none,none,none,none,none,none,none,none,none]
  | 41 => [some 890,some 891,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 905,some 906,some 907,some 908,some 909,some 910,some 911,some 912,some 913,some 914,some 915,some 916,some 917,some 289,some 287,some 288,none,none,none,none,none,none,none,none,none]
  | 42 => [some 918,some 919,some 920,some 921,some 922,some 923,some 924,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 365,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 43 => [some 925,some 926,some 927,some 928,some 929,some 930,some 931,some 267,some 266,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 366,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 44 => [some 932,some 933,some 934,some 935,some 936,some 937,some 938,some 268,some 266,some 267,some 269,some 270,some 271,some 272,some 273,some 274,some 367,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 45 => [some 939,some 940,some 941,some 942,some 943,some 944,some 945,some 269,some 266,some 267,some 268,some 270,some 271,some 272,some 273,some 274,some 368,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 46 => [some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 270,some 266,some 267,some 268,some 269,some 271,some 272,some 273,some 274,some 369,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 47 => [some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 271,some 266,some 267,some 268,some 269,some 270,some 272,some 273,some 274,some 370,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 371,some 372,some 373,some 374,some 375,some 376]
  | 48 => [some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 272,some 266,some 267,some 268,some 269,some 270,some 271,some 273,some 274,some 371,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 372,some 373,some 374,some 375,some 376]
  | 49 => [some 967,some 968,some 969,some 970,some 971,some 972,some 973,some 974,some 273,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 363,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 50 => [some 975,some 976,some 977,some 978,some 979,some 980,some 981,some 982,some 274,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 364,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 51 => [some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 251,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 52 => [some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006,some 1007,some 1008,some 1009,some 1010,some 1011,some 1012,some 252,some 354,some 353,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 53 => [some 1013,some 1014,some 1015,some 1016,some 1017,some 1018,some 1019,some 1020,some 1021,some 1022,some 1023,some 1024,some 1025,some 1026,some 1027,some 253,some 355,some 353,some 354,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 54 => [some 1028,some 1029,some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 1042,some 254,some 356,some 353,some 354,some 355,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 55 => [some 1043,some 1044,some 1045,some 1046,some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 1054,some 1055,some 1056,some 1057,some 255,some 357,some 353,some 354,some 355,some 356,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 56 => [some 1058,some 1059,some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 256,some 358,some 353,some 354,some 355,some 356,some 357,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 57 => [some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 257,some 359,some 353,some 354,some 355,some 356,some 357,some 358,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 58 => [some 1088,some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 258,some 360,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 59 => [some 1103,some 1104,some 1105,some 1106,some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 259,some 361,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | 60 => [some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 260,some 362,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,283]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,284]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,285]
  | 3 => [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,286]
  | 4 => [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318]
  | 5 => [76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319]
  | 6 => [92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320,320]
  | 7 => [108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321,321]
  | 8 => [124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322,322]
  | 9 => [140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323,323]
  | 10 => [156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324,324]
  | 11 => [172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325]
  | 12 => [188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326,326]
  | 13 => [204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327,327]
  | 14 => [220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328]
  | 15 => [236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,290,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329]
  | 16 => [291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338]
  | 17 => [307,308,309,310,311,312,313,503,504,505,506,507,508,509,510,511,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339]
  | 18 => [512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340]
  | 19 => [528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341]
  | 20 => [544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342]
  | 21 => [560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343]
  | 22 => [576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344]
  | 23 => [592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345]
  | 24 => [608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346]
  | 25 => [624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347]
  | 26 => [640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,281]
  | 27 => [661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,337,337,337,337,337,337,337,337,337,337,337,337,337,337,337,337,337,337,282]
  | 28 => [682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,275]
  | 29 => [704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,276]
  | 30 => [726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,277]
  | 31 => [748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,278]
  | 32 => [770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,279]
  | 33 => [792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,813,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,280]
  | 34 => [814,815,816,817,348,348,348,348,348,348,348,348,348,348,348,261,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372]
  | 35 => [818,819,820,821,349,349,349,349,349,349,349,349,349,349,349,262,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373]
  | 36 => [822,823,824,825,350,350,350,350,350,350,350,350,350,350,350,263,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374]
  | 37 => [826,827,828,829,351,351,351,351,351,351,351,351,351,351,351,264,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375]
  | 38 => [830,831,832,833,352,352,352,352,352,352,352,352,352,352,352,265,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376]
  | 39 => [834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860,861,287,287,287,287,287,287,287,287,287,287,287,287]
  | 40 => [862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,288,288,288,288,288,288,288,288,288,288,288,288]
  | 41 => [890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,289,289,289,289,289,289,289,289,289,289,289,289]
  | 42 => [918,919,920,921,922,923,924,266,266,266,266,266,266,266,266,266,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365]
  | 43 => [925,926,927,928,929,930,931,267,267,267,267,267,267,267,267,267,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366]
  | 44 => [932,933,934,935,936,937,938,268,268,268,268,268,268,268,268,268,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367]
  | 45 => [939,940,941,942,943,944,945,269,269,269,269,269,269,269,269,269,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368]
  | 46 => [946,947,948,949,950,951,952,270,270,270,270,270,270,270,270,270,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369]
  | 47 => [953,954,955,956,957,958,959,271,271,271,271,271,271,271,271,271,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370]
  | 48 => [960,961,962,963,964,965,966,272,272,272,272,272,272,272,272,272,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371]
  | 49 => [967,968,969,970,971,972,973,974,273,273,273,273,273,273,273,273,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363]
  | 50 => [975,976,977,978,979,980,981,982,274,274,274,274,274,274,274,274,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364]
  | 51 => [983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,251,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353]
  | 52 => [998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,252,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354]
  | 53 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,253,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355]
  | 54 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,254,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356]
  | 55 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,255,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357]
  | 56 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,256,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358]
  | 57 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,257,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359]
  | 58 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,258,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360]
  | 59 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,259,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361]
  | 60 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,260,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1237940039285380274899124224,2514872733578013351115755585,3772764846211716017830764674,5030359449756997896897310915,6287949330935796906318643460,7545539212114595915739976005,8803129093293394925161308550,10060718974472193934582641095,11318308855650992944003973640,12575898736829791953425306185,13833488618008590962846638730,15091078499187389972267971275,16348668380366188981689303820,17606258261544987991110636365,18863848142723787000531968910,69147481679714076510509659087,59086762671202957196862140024,48338299188354309666045635696,20121438098860784150741318248,6267987662077996450516894736,41480504334535067992416616902,46510863259804282999913383642,55314036217698252437463715046,10861288901245869,0,0,0,0,0,0,0,21379027980039581973388197888,22636617861218382169583985810,23894207742397181179005318355,25151797623575980188426650900,26409387504754779197847983445,27666977385933578207269315990,28924567267112377216690648535,30182157148291176226111981080,31439747029469975235533313625,32697336910648774244954646170,33954926791827573254358935194,35212516672988071922454345435,35212516673006372263797311260,36470106554185171273218643805,37727696435363970281549191005,38985286241584571151273289630,38985286316542769292061308895,40242876197721568301482641375,41500466078900362843047200800,42757748931299581652598397025,47788108455996477347849975970,49046005365973161367431969190,50303288218372375709126392295,50303595247151960376853301800,51561185128312459044931668520,51561185128330759386274634345,54076360093363676393593281129,56591544651874733578009885419,59106724415403267499969145709,62859844217046531666734156848,64137083940118749410677697714,65394673821297548488818506995,66652263702476347499313581364,67909853583655146508751691125,69167443464833945518173285814,70425033346012744527594622455,71682623227191543537015955064,74178153147655722821336411834,75455085841948355897553043195,287839480860625993977660] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (7 : Fin 18) :=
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
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 7)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 7))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R7


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R7
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (7 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (7 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (7 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (7 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R7


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R7

def spec (i : Fin 13) : BankSpec :=
  match i.val with
  | 0 => ⟨314,377,440,24,[24],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306],[]⟩
  | 1 => ⟨314,377,440,24,[25,24],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[307,308,309,310,311,312,313,503,504,505,506,507,508,509,510,511],[]⟩
  | 2 => ⟨314,377,440,24,[26,24,25],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527],[]⟩
  | 3 => ⟨314,377,440,24,[27,24,25,26],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543],[]⟩
  | 4 => ⟨314,377,440,24,[28,24,25,26,27],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559],[]⟩
  | 5 => ⟨314,377,440,24,[29,24,25,26,27,28],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575],[]⟩
  | 6 => ⟨314,377,440,24,[30,24,25,26,27,28,29],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591],[]⟩
  | 7 => ⟨314,377,440,24,[31,24,25,26,27,28,29,30],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607],[]⟩
  | 8 => ⟨314,377,440,24,[32,24,25,26,27,28,29,30,31],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623],[]⟩
  | 9 => ⟨314,377,440,24,[33,24,25,26,27,28,29,30,31,32],[9,10,11,12,13,14,15,16,17,18,19,20,21,22],[624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639],[]⟩
  | 10 => ⟨251,314,440,24,[36],[12,13,14,15,16,17,18,19,20,21,22],[834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860,861],[]⟩
  | 11 => ⟨251,314,440,24,[37,36],[13,14,15,16,17,18,19,20,21,22],[862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889],[]⟩
  | 12 => ⟨251,314,440,24,[38,36,37],[14,15,16,17,18,19,20,21,22],[890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 13) : List ℕ :=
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
  | 10 => [28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 11 => [28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | 12 => [28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | _ => []

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R7.rawLabels i

def donorMass (i : Fin 13) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 13) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def owner (i : Fin 13) : ℕ := (#[5,5,5,5,5,5,5,5,5,5,4,4,4] : Array ℕ)[i.val]!
def offset (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 13) : ℕ := (#[16,17,18,19,20,21,22,23,24,25,39,40,41] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R7



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R7
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R7
noncomputable section

def unitSeat (i : Fin 48) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,26,27,28,29,30,31,32,33,34,35,36,37,38,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 13) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R7.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 48 ⊕ Fin 13 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 10,.inr 11,.inr 12,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inl 43,.inl 44,.inl 45,.inl 46,.inl 47] : Array (Fin 48 ⊕ Fin 13))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 48) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,283]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,315,314,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,284]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,316,314,315,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,285]
  | 3 => [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,317,314,315,316,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,286]
  | 4 => [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,318,314,315,316,317,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337]
  | 5 => [76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,319,314,315,316,317,318,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337]
  | 6 => [92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,320,314,315,316,317,318,319,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337]
  | 7 => [108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,321,314,315,316,317,318,319,320,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337]
  | 8 => [124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,322,314,315,316,317,318,319,320,321,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337]
  | 9 => [140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,323,314,315,316,317,318,319,320,321,322,324,325,326,327,328,329,330,331,332,333,334,335,336,337]
  | 10 => [156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,324,314,315,316,317,318,319,320,321,322,323,325,326,327,328,329,330,331,332,333,334,335,336,337]
  | 11 => [172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,325,314,315,316,317,318,319,320,321,322,323,324,326,327,328,329,330,331,332,333,334,335,336,337]
  | 12 => [188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,326,314,315,316,317,318,319,320,321,322,323,324,325,327,328,329,330,331,332,333,334,335,336,337]
  | 13 => [204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,327,314,315,316,317,318,319,320,321,322,323,324,325,326,328,329,330,331,332,333,334,335,336,337]
  | 14 => [220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,328,314,315,316,317,318,319,320,321,322,323,324,325,326,327,329,330,331,332,333,334,335,336,337]
  | 15 => [236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,290,329,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,330,331,332,333,334,335,336,337]
  | 16 => [640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,336,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,337,281]
  | 17 => [661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,337,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,336,282]
  | 18 => [682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,330,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,275]
  | 19 => [704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,331,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,276]
  | 20 => [726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,332,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,277]
  | 21 => [748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,333,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,278]
  | 22 => [770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,334,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,279]
  | 23 => [792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,813,335,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,280]
  | 24 => [814,815,816,817,348,338,339,340,341,342,343,344,345,346,347,261,372,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,373,374,375,376]
  | 25 => [818,819,820,821,349,338,339,340,341,342,343,344,345,346,347,262,373,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,374,375,376]
  | 26 => [822,823,824,825,350,338,339,340,341,342,343,344,345,346,347,263,374,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,375,376]
  | 27 => [826,827,828,829,351,338,339,340,341,342,343,344,345,346,347,264,375,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,376]
  | 28 => [830,831,832,833,352,338,339,340,341,342,343,344,345,346,347,265,376,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375]
  | 29 => [918,919,920,921,922,923,924,266,267,268,269,270,271,272,273,274,365,353,354,355,356,357,358,359,360,361,362,363,364,366,367,368,369,370,371,372,373,374,375,376]
  | 30 => [925,926,927,928,929,930,931,267,266,268,269,270,271,272,273,274,366,353,354,355,356,357,358,359,360,361,362,363,364,365,367,368,369,370,371,372,373,374,375,376]
  | 31 => [932,933,934,935,936,937,938,268,266,267,269,270,271,272,273,274,367,353,354,355,356,357,358,359,360,361,362,363,364,365,366,368,369,370,371,372,373,374,375,376]
  | 32 => [939,940,941,942,943,944,945,269,266,267,268,270,271,272,273,274,368,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,369,370,371,372,373,374,375,376]
  | 33 => [946,947,948,949,950,951,952,270,266,267,268,269,271,272,273,274,369,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,370,371,372,373,374,375,376]
  | 34 => [953,954,955,956,957,958,959,271,266,267,268,269,270,272,273,274,370,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,371,372,373,374,375,376]
  | 35 => [960,961,962,963,964,965,966,272,266,267,268,269,270,271,273,274,371,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,372,373,374,375,376]
  | 36 => [967,968,969,970,971,972,973,974,273,266,267,268,269,270,271,272,363,353,354,355,356,357,358,359,360,361,362,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 37 => [975,976,977,978,979,980,981,982,274,266,267,268,269,270,271,272,364,353,354,355,356,357,358,359,360,361,362,363,365,366,367,368,369,370,371,372,373,374,375,376]
  | 38 => [983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,251,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 39 => [998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,252,354,353,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 40 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,253,355,353,354,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 41 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,254,356,353,354,355,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 42 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,255,357,353,354,355,356,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 43 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,256,358,353,354,355,356,357,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 44 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,257,359,353,354,355,356,357,358,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 45 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,258,360,353,354,355,356,357,358,359,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 46 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,259,361,353,354,355,356,357,358,359,360,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | 47 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,260,362,353,354,355,356,357,358,359,360,361,363,364,365,366,367,368,369,370,371,372,373,374,375,376]
  | _ => []


abbrev frameR7 : MidFrames 103 mass := catalogFrames massFits massOverlap (7 : Fin 18)

private theorem unitOK (i : Fin 48) : UnitListOK 1133 (start 7) (mass 7) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR7 : UnitBlock (I:=Fin 48) (b:=103) (lab roster (7 : Fin 18)) :=
  listedUnitBlock (lab roster 7) (label_readback 7) unitLabel unitOK

def donor (i : Fin 13) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 13) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (7 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 13) : (spec i).receiverStart = start 7 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 13) : next (donor i) ≠ 7 := by
  fin_cases i <;> decide +kernel

def catalogBankR7 (i : Fin 13) : CatalogBank roster next frameR7 (7 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 7) (label_readback 7) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR7 : CatalogMiddle roster next frameR7 (7 : Fin 18) (Fin 48) (Fin 13) (Fin 61) where
  unit := unitBlockR7
  bank := catalogBankR7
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

private theorem maskPaint (i : Fin 13) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 7 := by
  fin_cases i <;> decide +kernel

def maskR7 (i : Fin 13) : CatalogMaskTrace (middleR7.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR7.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 13) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 13) (h : middleR7.decode s = .inr i)
    (k : Fin (middleR7.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR7.bank i).order (.inl (.inr k))).val]! =
      start (middleR7.bank i).donor + coreWidth (middleR7.bank i).donor
        + (maskR7 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR7.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR7.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR7
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R7


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R7
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R7
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 48) (j : Fin 40) :
    some (unitBlockR7.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 13) (j : Fin 40) :
    ((catalogBankR7 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR7 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R7.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
    (middleR7.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR7,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR7,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR7 (s : Fin 61) (j : Fin 40) : R7.rawTag s j = middleR7.tag s j :=
  rawBands.tag_eq_of_readback 7 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR7.tag middleTagValue s j

#print axioms tagAgreeR7
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R7


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R7
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver7 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (7 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR7 tagAgreeR7 maskR7 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver7
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R7
