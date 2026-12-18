import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R8
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 345]
  | 1 => [some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 378,some 377,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 346]
  | 2 => [some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 379,some 377,some 378,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 347]
  | 3 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 380,some 377,some 378,some 379,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 4 => [some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 381,some 377,some 378,some 379,some 380,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 5 => [some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 382,some 377,some 378,some 379,some 380,some 381,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 6 => [some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 383,some 377,some 378,some 379,some 380,some 381,some 382,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 7 => [some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 384,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 8 => [some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 385,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 9 => [some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 386,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 10 => [some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 387,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 11 => [some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 388,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 12 => [some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 389,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 13 => [some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 390,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 14 => [some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 391,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400]
  | 15 => [some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 401,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 402,some 401,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 403,some 401,some 402,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 404,some 401,some 402,some 403,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 353,some 354,some 355,some 405,some 401,some 402,some 403,some 404,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 406,some 401,some 402,some 403,some 404,some 405,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 372,some 373,some 374,some 375,some 376,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 407,some 401,some 402,some 403,some 404,some 405,some 406,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 408,some 401,some 402,some 403,some 404,some 405,some 406,some 407,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 409,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 410,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 399,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 400,some 343]
  | 26 => [some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 400,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 399,some 344]
  | 27 => [some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 392,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 328]
  | 28 => [some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 393,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 329]
  | 29 => [some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 394,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 338]
  | 30 => [some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 395,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 339]
  | 31 => [some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 396,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 340]
  | 32 => [some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 798,some 799,some 800,some 801,some 802,some 803,some 804,some 805,some 806,some 397,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 341]
  | 33 => [some 807,some 808,some 809,some 810,some 811,some 812,some 813,some 814,some 815,some 816,some 817,some 818,some 819,some 820,some 821,some 822,some 823,some 824,some 825,some 826,some 827,some 828,some 829,some 398,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 342]
  | 34 => [some 830,some 831,some 832,some 833,some 411,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 323,some 433,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 434,some 435,some 436,some 437,some 438,some 439]
  | 35 => [some 834,some 835,some 836,some 837,some 412,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 324,some 434,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 435,some 436,some 437,some 438,some 439]
  | 36 => [some 838,some 839,some 840,some 841,some 413,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 325,some 435,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 436,some 437,some 438,some 439]
  | 37 => [some 842,some 843,some 844,some 845,some 414,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 326,some 436,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 437,some 438,some 439]
  | 38 => [some 846,some 847,some 848,some 849,some 415,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 327,some 437,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 438,some 439]
  | 39 => [some 850,some 851,some 348,none,none,none,none,none,none,none,none,none,none,none,none,none,some 438,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 439]
  | 40 => [some 852,some 853,some 349,some 348,none,none,none,none,none,none,none,none,none,none,none,none,some 439,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438]
  | 41 => [some 854,some 855,some 856,some 857,some 858,some 859,some 860,some 861,some 862,some 863,some 864,some 865,some 866,some 867,some 868,some 869,some 870,some 871,some 872,some 873,some 874,some 875,some 876,some 877,some 878,some 879,some 350,some 348,some 349,none,none,none,none,none,none,none,none,none,none,none]
  | 42 => [some 880,some 881,some 882,some 883,some 884,some 885,some 886,some 887,some 888,some 889,some 890,some 891,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 905,some 351,some 348,some 349,some 350,none,none,none,none,none,none,none,none,none,none]
  | 43 => [some 906,some 907,some 908,some 909,some 910,some 911,some 912,some 913,some 914,some 915,some 916,some 917,some 918,some 919,some 920,some 921,some 922,some 923,some 924,some 925,some 926,some 927,some 928,some 929,some 930,some 931,some 352,some 348,some 349,some 350,some 351,none,none,none,none,none,none,none,none,none]
  | 44 => [some 932,some 933,some 934,some 935,some 936,some 937,some 938,some 939,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 427,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 45 => [some 940,some 941,some 942,some 943,some 944,some 945,some 946,some 947,some 331,some 330,some 332,some 333,some 334,some 335,some 336,some 337,some 428,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 46 => [some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 332,some 330,some 331,some 333,some 334,some 335,some 336,some 337,some 429,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 47 => [some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 333,some 330,some 331,some 332,some 334,some 335,some 336,some 337,some 430,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 48 => [some 964,some 965,some 966,some 967,some 968,some 969,some 970,some 971,some 334,some 330,some 331,some 332,some 333,some 335,some 336,some 337,some 431,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 49 => [some 972,some 973,some 974,some 975,some 976,some 977,some 978,some 979,some 335,some 330,some 331,some 332,some 333,some 334,some 336,some 337,some 432,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 50 => [some 980,some 981,some 982,some 983,some 984,some 985,some 986,some 987,some 988,some 336,some 330,some 331,some 332,some 333,some 334,some 335,some 425,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 51 => [some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 337,some 330,some 331,some 332,some 333,some 334,some 335,some 426,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 52 => [some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006,some 1007,some 1008,some 1009,some 1010,some 1011,some 1012,some 314,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 53 => [some 1013,some 1014,some 1015,some 1016,some 1017,some 1018,some 1019,some 1020,some 1021,some 1022,some 1023,some 1024,some 1025,some 1026,some 1027,some 315,some 417,some 416,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 54 => [some 1028,some 1029,some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 1042,some 316,some 418,some 416,some 417,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 55 => [some 1043,some 1044,some 1045,some 1046,some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 1054,some 1055,some 1056,some 1057,some 317,some 419,some 416,some 417,some 418,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 56 => [some 1058,some 1059,some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 318,some 420,some 416,some 417,some 418,some 419,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 57 => [some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 319,some 421,some 416,some 417,some 418,some 419,some 420,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 58 => [some 1088,some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 320,some 422,some 416,some 417,some 418,some 419,some 420,some 421,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 59 => [some 1103,some 1104,some 1105,some 1106,some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 321,some 423,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | 60 => [some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 322,some 424,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,345]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,346]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,347]
  | 3 => [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380]
  | 4 => [61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381]
  | 5 => [77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382]
  | 6 => [93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383]
  | 7 => [109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384]
  | 8 => [125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385]
  | 9 => [141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386]
  | 10 => [157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387]
  | 11 => [173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388]
  | 12 => [189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389]
  | 13 => [205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390]
  | 14 => [221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391]
  | 15 => [237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401]
  | 16 => [253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402]
  | 17 => [269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403]
  | 18 => [285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404]
  | 19 => [301,302,303,304,305,306,307,308,309,310,311,312,313,353,354,355,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405]
  | 20 => [356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406]
  | 21 => [372,373,374,375,376,566,567,568,569,570,571,572,573,574,575,576,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407]
  | 22 => [577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408]
  | 23 => [593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409]
  | 24 => [609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410]
  | 25 => [625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,399,399,399,399,399,399,399,399,399,399,399,399,399,399,399,399,399,343]
  | 26 => [647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,400,400,400,400,400,400,400,400,400,400,400,400,400,400,400,400,400,344]
  | 27 => [669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,392,392,392,392,392,392,392,392,392,392,392,392,392,392,392,392,328]
  | 28 => [692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,393,393,393,393,393,393,393,393,393,393,393,393,393,393,393,393,329]
  | 29 => [715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,394,394,394,394,394,394,394,394,394,394,394,394,394,394,394,394,338]
  | 30 => [738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,395,395,395,395,395,395,395,395,395,395,395,395,395,395,395,395,339]
  | 31 => [761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,396,396,396,396,396,396,396,396,396,396,396,396,396,396,396,396,340]
  | 32 => [784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,397,397,397,397,397,397,397,397,397,397,397,397,397,397,397,397,341]
  | 33 => [807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,342]
  | 34 => [830,831,832,833,411,411,411,411,411,411,411,411,411,411,411,323,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433]
  | 35 => [834,835,836,837,412,412,412,412,412,412,412,412,412,412,412,324,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434]
  | 36 => [838,839,840,841,413,413,413,413,413,413,413,413,413,413,413,325,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435]
  | 37 => [842,843,844,845,414,414,414,414,414,414,414,414,414,414,414,326,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436]
  | 38 => [846,847,848,849,415,415,415,415,415,415,415,415,415,415,415,327,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437]
  | 39 => [850,851,348,348,348,348,348,348,348,348,348,348,348,348,348,348,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438]
  | 40 => [852,853,349,349,349,349,349,349,349,349,349,349,349,349,349,349,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439]
  | 41 => [854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,350,350,350,350,350,350,350,350,350,350,350,350,350,350]
  | 42 => [880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,351,351,351,351,351,351,351,351,351,351,351,351,351,351]
  | 43 => [906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,352,352,352,352,352,352,352,352,352,352,352,352,352,352]
  | 44 => [932,933,934,935,936,937,938,939,330,330,330,330,330,330,330,330,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427]
  | 45 => [940,941,942,943,944,945,946,947,331,331,331,331,331,331,331,331,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428]
  | 46 => [948,949,950,951,952,953,954,955,332,332,332,332,332,332,332,332,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429]
  | 47 => [956,957,958,959,960,961,962,963,333,333,333,333,333,333,333,333,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430]
  | 48 => [964,965,966,967,968,969,970,971,334,334,334,334,334,334,334,334,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431]
  | 49 => [972,973,974,975,976,977,978,979,335,335,335,335,335,335,335,335,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432]
  | 50 => [980,981,982,983,984,985,986,987,988,336,336,336,336,336,336,336,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425]
  | 51 => [989,990,991,992,993,994,995,996,997,337,337,337,337,337,337,337,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426]
  | 52 => [998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,314,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416]
  | 53 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,315,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417]
  | 54 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,316,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418]
  | 55 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,317,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419]
  | 56 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,318,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420]
  | 57 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,319,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421]
  | 58 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,320,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422]
  | 59 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,321,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423]
  | 60 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,322,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1237940039285380274899124224,2514872733578013351115755585,3772764846211716017830764674,5030354727390515027252097219,6287944608569314036673429764,7545534489748113046094762309,8803124370926912055516094854,10060714252105711064937427399,11318304133284510074358759944,12575894014463309083780092489,13833483895642108093201425034,15091073776820907102622757579,16348663657999706112044090124,17606253539178505121465422669,18863843420357304130886755214,20121433301536103140308087759,21379023182714902149729420304,22636613063893701159150752849,23894202945072500168572085394,71662661482460527873277899987,61601942433341004733410430714,52798810566876451189751930098,25151797623575980188426384619,7525577542933394115267740948,31596633862364995009580143111,47768453730107670522090554330,60344352561809577368619019636,178643352565937,0,0,0,0,0,0,0,26409387504754779174941491200,27666977385933578207269315989,28924567267112377216690648534,30182157148291176226111981079,31439747029469975235533313624,32697336910648774175144384089,33954921994502892243942745754,33954926791827573254375978715,35212516673006372263797044955,36470106553013949427268831004,36470106554185171273218643805,37727696435363970282639976285,38985286316542483349227825054,38985286316542769292061308895,40242876197721568301482641440,41500466078900367241093711904,42757748931299581652598397025,47788108455996477347849975970,51561185128330759385183582630,51561185128330759386274634345,52818775009509558395695966890,54076364890670057063774333610,54076364890688357405117299435,56591544578087757283171678955,59106724340445355302014344045,61621904102802953320857009135,64137079142794068470054460529,65394673821297548488818506995,66652263702476347499313581364,67909853583655146508751691125,69167443464833945518173285814,70425033346012744527594622455,71682623227191543537015955064,74178153147655722821336411834,75455085841948355897553043195,287839480860625993977660] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (8 : Fin 18) :=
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
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 8)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 8))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R8


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R8
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (8 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (8 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (8 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (8 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R8


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R8

def spec (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨377,440,503,24,[24],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252],[]⟩
  | 1 => ⟨377,440,503,24,[25,24],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268],[]⟩
  | 2 => ⟨377,440,503,24,[26,24,25],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284],[]⟩
  | 3 => ⟨377,440,503,24,[27,24,25,26],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300],[]⟩
  | 4 => ⟨377,440,503,24,[28,24,25,26,27],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[301,302,303,304,305,306,307,308,309,310,311,312,313,353,354,355],[]⟩
  | 5 => ⟨377,440,503,24,[29,24,25,26,27,28],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371],[]⟩
  | 6 => ⟨377,440,503,24,[30,24,25,26,27,28,29],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[372,373,374,375,376,566,567,568,569,570,571,572,573,574,575,576],[]⟩
  | 7 => ⟨377,440,503,24,[31,24,25,26,27,28,29,30],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592],[]⟩
  | 8 => ⟨377,440,503,24,[32,24,25,26,27,28,29,30,31],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608],[]⟩
  | 9 => ⟨377,440,503,24,[33,24,25,26,27,28,29,30,31,32],[9,10,11,12,13,14,15,16,17,18,19,20,21,22],[609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624],[]⟩
  | 10 => ⟨314,377,503,24,[34],[10,11,12,13,14,15,16,17,18,19,20,21,22],[850,851],[61,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62]⟩
  | 11 => ⟨314,377,503,24,[35,34],[11,12,13,14,15,16,17,18,19,20,21,22],[852,853],[62,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]⟩
  | 12 => ⟨314,377,503,24,[36,34,35],[12,13,14,15,16,17,18,19,20,21,22],[854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879],[]⟩
  | 13 => ⟨314,377,503,24,[37,34,35,36],[13,14,15,16,17,18,19,20,21,22],[880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905],[]⟩
  | 14 => ⟨314,377,503,24,[38,34,35,36,37],[14,15,16,17,18,19,20,21,22],[906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931],[]⟩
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

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R8.rawLabels i

def donorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def owner (i : Fin 15) : ℕ := (#[6,6,6,6,6,6,6,6,6,6,5,5,5,5,5] : Array ℕ)[i.val]!
def offset (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 15) : ℕ := (#[15,16,17,18,19,20,21,22,23,24,39,40,41,42,43] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R8



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R8
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R8
noncomputable section

def unitSeat (i : Fin 46) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,25,26,27,28,29,30,31,32,33,34,35,36,37,38,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 15) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R8.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 46 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inl 43,.inl 44,.inl 45] : Array (Fin 46 ⊕ Fin 15))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 46) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,345]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,378,377,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,346]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,379,377,378,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,347]
  | 3 => [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,380,377,378,379,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400]
  | 4 => [61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,381,377,378,379,380,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400]
  | 5 => [77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,382,377,378,379,380,381,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400]
  | 6 => [93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,383,377,378,379,380,381,382,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400]
  | 7 => [109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,384,377,378,379,380,381,382,383,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400]
  | 8 => [125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,385,377,378,379,380,381,382,383,384,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400]
  | 9 => [141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,386,377,378,379,380,381,382,383,384,385,387,388,389,390,391,392,393,394,395,396,397,398,399,400]
  | 10 => [157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,387,377,378,379,380,381,382,383,384,385,386,388,389,390,391,392,393,394,395,396,397,398,399,400]
  | 11 => [173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,388,377,378,379,380,381,382,383,384,385,386,387,389,390,391,392,393,394,395,396,397,398,399,400]
  | 12 => [189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,389,377,378,379,380,381,382,383,384,385,386,387,388,390,391,392,393,394,395,396,397,398,399,400]
  | 13 => [205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,390,377,378,379,380,381,382,383,384,385,386,387,388,389,391,392,393,394,395,396,397,398,399,400]
  | 14 => [221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,391,377,378,379,380,381,382,383,384,385,386,387,388,389,390,392,393,394,395,396,397,398,399,400]
  | 15 => [625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,399,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,400,343]
  | 16 => [647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,400,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,399,344]
  | 17 => [669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,392,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,328]
  | 18 => [692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,393,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,329]
  | 19 => [715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,394,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,338]
  | 20 => [738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,395,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,339]
  | 21 => [761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,396,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,340]
  | 22 => [784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,397,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,341]
  | 23 => [807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,398,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,342]
  | 24 => [830,831,832,833,411,401,402,403,404,405,406,407,408,409,410,323,433,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,434,435,436,437,438,439]
  | 25 => [834,835,836,837,412,401,402,403,404,405,406,407,408,409,410,324,434,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,435,436,437,438,439]
  | 26 => [838,839,840,841,413,401,402,403,404,405,406,407,408,409,410,325,435,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,436,437,438,439]
  | 27 => [842,843,844,845,414,401,402,403,404,405,406,407,408,409,410,326,436,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,437,438,439]
  | 28 => [846,847,848,849,415,401,402,403,404,405,406,407,408,409,410,327,437,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,438,439]
  | 29 => [932,933,934,935,936,937,938,939,330,331,332,333,334,335,336,337,427,416,417,418,419,420,421,422,423,424,425,426,428,429,430,431,432,433,434,435,436,437,438,439]
  | 30 => [940,941,942,943,944,945,946,947,331,330,332,333,334,335,336,337,428,416,417,418,419,420,421,422,423,424,425,426,427,429,430,431,432,433,434,435,436,437,438,439]
  | 31 => [948,949,950,951,952,953,954,955,332,330,331,333,334,335,336,337,429,416,417,418,419,420,421,422,423,424,425,426,427,428,430,431,432,433,434,435,436,437,438,439]
  | 32 => [956,957,958,959,960,961,962,963,333,330,331,332,334,335,336,337,430,416,417,418,419,420,421,422,423,424,425,426,427,428,429,431,432,433,434,435,436,437,438,439]
  | 33 => [964,965,966,967,968,969,970,971,334,330,331,332,333,335,336,337,431,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,432,433,434,435,436,437,438,439]
  | 34 => [972,973,974,975,976,977,978,979,335,330,331,332,333,334,336,337,432,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,433,434,435,436,437,438,439]
  | 35 => [980,981,982,983,984,985,986,987,988,336,330,331,332,333,334,335,425,416,417,418,419,420,421,422,423,424,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 36 => [989,990,991,992,993,994,995,996,997,337,330,331,332,333,334,335,426,416,417,418,419,420,421,422,423,424,425,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 37 => [998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,314,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 38 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,315,417,416,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 39 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,316,418,416,417,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 40 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,317,419,416,417,418,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 41 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,318,420,416,417,418,419,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 42 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,319,421,416,417,418,419,420,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 43 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,320,422,416,417,418,419,420,421,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 44 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,321,423,416,417,418,419,420,421,422,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | 45 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,322,424,416,417,418,419,420,421,422,423,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439]
  | _ => []


abbrev frameR8 : MidFrames 103 mass := catalogFrames massFits massOverlap (8 : Fin 18)

private theorem unitOK (i : Fin 46) : UnitListOK 1133 (start 8) (mass 8) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR8 : UnitBlock (I:=Fin 46) (b:=103) (lab roster (8 : Fin 18)) :=
  listedUnitBlock (lab roster 8) (label_readback 8) unitLabel unitOK

def donor (i : Fin 15) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 15) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (8 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 15) : (spec i).receiverStart = start 8 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 15) : next (donor i) ≠ 8 := by
  fin_cases i <;> decide +kernel

def catalogBankR8 (i : Fin 15) : CatalogBank roster next frameR8 (8 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 8) (label_readback 8) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR8 : CatalogMiddle roster next frameR8 (8 : Fin 18) (Fin 46) (Fin 15) (Fin 61) where
  unit := unitBlockR8
  bank := catalogBankR8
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

private theorem maskPaint (i : Fin 15) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 8 := by
  fin_cases i <;> decide +kernel

def maskR8 (i : Fin 15) : CatalogMaskTrace (middleR8.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR8.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 15) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 15) (h : middleR8.decode s = .inr i)
    (k : Fin (middleR8.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR8.bank i).order (.inl (.inr k))).val]! =
      start (middleR8.bank i).donor + coreWidth (middleR8.bank i).donor
        + (maskR8 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR8.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR8.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR8
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R8


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R8
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R8
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 46) (j : Fin 40) :
    some (unitBlockR8.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 15) (j : Fin 40) :
    ((catalogBankR8 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR8 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R8.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
    (middleR8.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR8,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR8,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR8 (s : Fin 61) (j : Fin 40) : R8.rawTag s j = middleR8.tag s j :=
  rawBands.tag_eq_of_readback 8 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR8.tag middleTagValue s j

#print axioms tagAgreeR8
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R8


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R8
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver8 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (8 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR8 tagAgreeR8 maskR8 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver8
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R8
