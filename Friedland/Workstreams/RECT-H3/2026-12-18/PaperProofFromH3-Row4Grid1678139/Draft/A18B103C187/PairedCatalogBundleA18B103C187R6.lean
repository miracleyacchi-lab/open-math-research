import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R6
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 219]
  | 1 => [some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 252,some 251,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 220]
  | 2 => [some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 253,some 251,some 252,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 221]
  | 3 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 254,some 251,some 252,some 253,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 222]
  | 4 => [some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 255,some 251,some 252,some 253,some 254,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 223]
  | 5 => [some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 256,some 251,some 252,some 253,some 254,some 255,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 6 => [some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 257,some 251,some 252,some 253,some 254,some 255,some 256,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 7 => [some 107,some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 258,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 8 => [some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 259,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 9 => [some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 260,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 10 => [some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 261,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 11 => [some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 262,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 12 => [some 187,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 263,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 13 => [some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 264,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 14 => [some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 265,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274]
  | 15 => [some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 275,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 276,some 275,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 277,some 275,some 276,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 278,some 275,some 276,some 277,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 279,some 275,some 276,some 277,some 278,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 280,some 275,some 276,some 277,some 278,some 279,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 281,some 275,some 276,some 277,some 278,some 279,some 280,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 282,some 275,some 276,some 277,some 278,some 279,some 280,some 281,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 283,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 284,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 285,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 26 => [some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 286,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,none,none,none,none,none,none,none,none,none,none,none,none]
  | 27 => [some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 273,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 274,some 217]
  | 28 => [some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 274,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 273,some 218]
  | 29 => [some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 266,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 202]
  | 30 => [some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 267,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 203]
  | 31 => [some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 268,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 212]
  | 32 => [some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 269,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 213]
  | 33 => [some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 798,some 799,some 800,some 801,some 802,some 803,some 804,some 805,some 806,some 807,some 808,some 809,some 810,some 811,some 812,some 813,some 270,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 214]
  | 34 => [some 814,some 815,some 816,some 817,some 818,some 819,some 820,some 821,some 822,some 823,some 824,some 825,some 826,some 827,some 828,some 829,some 830,some 831,some 832,some 833,some 834,some 835,some 836,some 271,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 215]
  | 35 => [some 837,some 838,some 839,some 840,some 841,some 842,some 843,some 844,some 845,some 846,some 847,some 848,some 849,some 850,some 851,some 852,some 853,some 854,some 855,some 856,some 857,some 858,some 859,some 272,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 216]
  | 36 => [some 860,some 861,some 287,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 199,some 312,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 313]
  | 37 => [some 862,some 863,some 288,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 200,some 313,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312]
  | 38 => [some 864,some 865,some 866,some 867,some 868,some 869,some 870,some 871,some 872,some 873,some 874,some 875,some 876,some 877,some 878,some 879,some 880,some 881,some 882,some 883,some 884,some 885,some 886,some 887,some 888,some 889,some 289,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 201]
  | 39 => [some 890,some 891,some 892,some 893,some 224,none,none,none,none,none,none,none,none,none,none,none,some 309,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 310,some 311,some 312,some 313]
  | 40 => [some 894,some 895,some 896,some 897,some 225,some 224,none,none,none,none,none,none,none,none,none,none,some 310,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 311,some 312,some 313]
  | 41 => [some 898,some 899,some 900,some 901,some 226,some 224,some 225,none,none,none,none,none,none,none,none,none,some 311,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 312,some 313]
  | 42 => [some 902,some 903,some 904,some 905,some 906,some 907,some 908,some 909,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 303,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 43 => [some 910,some 911,some 912,some 913,some 914,some 915,some 916,some 917,some 205,some 204,some 206,some 207,some 208,some 209,some 210,some 211,some 304,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 44 => [some 918,some 919,some 920,some 921,some 922,some 923,some 924,some 925,some 206,some 204,some 205,some 207,some 208,some 209,some 210,some 211,some 305,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 45 => [some 926,some 927,some 928,some 929,some 930,some 931,some 932,some 933,some 207,some 204,some 205,some 206,some 208,some 209,some 210,some 211,some 306,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 46 => [some 934,some 935,some 936,some 937,some 938,some 939,some 940,some 941,some 208,some 204,some 205,some 206,some 207,some 209,some 210,some 211,some 307,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 308,some 309,some 310,some 311,some 312,some 313]
  | 47 => [some 942,some 943,some 944,some 945,some 946,some 947,some 948,some 949,some 209,some 204,some 205,some 206,some 207,some 208,some 210,some 211,some 308,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 309,some 310,some 311,some 312,some 313]
  | 48 => [some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 210,some 204,some 205,some 206,some 207,some 208,some 209,some 301,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 49 => [some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967,some 211,some 204,some 205,some 206,some 207,some 208,some 209,some 302,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 50 => [some 968,some 969,some 970,some 971,some 972,some 973,some 974,some 975,some 976,some 977,some 978,some 979,some 980,some 981,some 982,some 188,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 51 => [some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 189,some 291,some 290,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 52 => [some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006,some 1007,some 1008,some 1009,some 1010,some 1011,some 1012,some 190,some 292,some 290,some 291,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 53 => [some 1013,some 1014,some 1015,some 1016,some 1017,some 1018,some 1019,some 1020,some 1021,some 1022,some 1023,some 1024,some 1025,some 1026,some 1027,some 191,some 293,some 290,some 291,some 292,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 54 => [some 1028,some 1029,some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 1042,some 192,some 294,some 290,some 291,some 292,some 293,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 55 => [some 1043,some 1044,some 1045,some 1046,some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 1054,some 1055,some 1056,some 1057,some 193,some 295,some 290,some 291,some 292,some 293,some 294,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 56 => [some 1058,some 1059,some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 194,some 296,some 290,some 291,some 292,some 293,some 294,some 295,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 57 => [some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 195,some 297,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 58 => [some 1088,some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 196,some 298,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 59 => [some 1103,some 1104,some 1105,some 1106,some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 197,some 299,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | 60 => [some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 198,some 300,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,219]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,220]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,221]
  | 3 => [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,222]
  | 4 => [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,223]
  | 5 => [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256]
  | 6 => [91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257]
  | 7 => [107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258]
  | 8 => [123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259]
  | 9 => [139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260]
  | 10 => [155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261]
  | 11 => [171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262]
  | 12 => [187,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263]
  | 13 => [242,243,244,245,246,247,248,249,250,440,441,442,443,444,445,446,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264]
  | 14 => [447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265]
  | 15 => [463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275]
  | 16 => [479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276]
  | 17 => [495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277]
  | 18 => [511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278]
  | 19 => [527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279]
  | 20 => [543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280]
  | 21 => [559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281]
  | 22 => [575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282]
  | 23 => [591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283]
  | 24 => [607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284]
  | 25 => [623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285]
  | 26 => [639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286]
  | 27 => [655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273,217]
  | 28 => [677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,218]
  | 29 => [699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,202]
  | 30 => [722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,203]
  | 31 => [745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,212]
  | 32 => [768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,213]
  | 33 => [791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,813,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270,214]
  | 34 => [814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271,215]
  | 35 => [837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,216]
  | 36 => [860,861,287,287,287,287,287,287,287,287,287,287,287,287,287,199,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312]
  | 37 => [862,863,288,288,288,288,288,288,288,288,288,288,288,288,288,200,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313]
  | 38 => [864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,289,289,289,289,289,289,289,289,289,289,289,289,289,201]
  | 39 => [890,891,892,893,224,224,224,224,224,224,224,224,224,224,224,224,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309]
  | 40 => [894,895,896,897,225,225,225,225,225,225,225,225,225,225,225,225,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310]
  | 41 => [898,899,900,901,226,226,226,226,226,226,226,226,226,226,226,226,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311]
  | 42 => [902,903,904,905,906,907,908,909,204,204,204,204,204,204,204,204,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303]
  | 43 => [910,911,912,913,914,915,916,917,205,205,205,205,205,205,205,205,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304]
  | 44 => [918,919,920,921,922,923,924,925,206,206,206,206,206,206,206,206,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305]
  | 45 => [926,927,928,929,930,931,932,933,207,207,207,207,207,207,207,207,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306]
  | 46 => [934,935,936,937,938,939,940,941,208,208,208,208,208,208,208,208,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307]
  | 47 => [942,943,944,945,946,947,948,949,209,209,209,209,209,209,209,209,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308]
  | 48 => [950,951,952,953,954,955,956,957,958,210,210,210,210,210,210,210,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301]
  | 49 => [959,960,961,962,963,964,965,966,967,211,211,211,211,211,211,211,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302]
  | 50 => [968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,188,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290]
  | 51 => [983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,189,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291]
  | 52 => [998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,190,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292]
  | 53 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,191,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293]
  | 54 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,192,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294]
  | 55 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,193,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295]
  | 56 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,194,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296]
  | 57 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,195,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297]
  | 58 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,196,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298]
  | 59 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,197,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299]
  | 60 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,198,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1237940039285380274899124224,2514872733578013351115755585,3772764846211716017830764674,5030359449756997896897310915,6287949404722773201156849924,7545539285901572210578182469,8803129167080371219999515014,10060719048259170229420847559,11318308929437969238842180104,12575898810616768248263512649,13833488691795567257684845194,66632299184895911890753729227,56571582084543085811606195702,5010397814537507833364548590,15091078574145588113056111143,5010397796985197481562526476,42738094215677266319152017797,45076425401250300506096387811,52956074365732066185133894053,676848955375147819,0,0,0,0,0,0,0,17586608494609709315238395904,18844198375788566406797779854,20101788256967365416219112399,21359378138146164425640444944,22616968019324963435061777489,23874557900503762444483110034,25132147781682561453904442579,26389737662861360463325775124,27647327544040159472747107669,28904917425218958482168440214,30162507306397757491589772759,31420097187576556501011105304,32677687068755355510432437849,33935276949934154519853770394,33954926791827573254375978715,35212516673006372263780267739,36470106553013949427268831004,36470106554185171273218643805,37727696435363970282639976285,38985286316542483349227825054,38985286316542769292061308895,40242876197721568301482641440,41500466078900367241093711904,42757748931299581652598397025,42758055960079166320325306530,44015645841257965329729595554,46530518499877780540074375395,47788415484794362358010636710,50303288218354075367783426470,54076057861908772736299604520,56591237624266370755142269675,59106417386623968773984934765,61602254335867732726032301039,62879494058939946003209854065,64137083940118749410677697714,65394673821297548488818506995,66652263702476347499313581364,67909853583655146508751691125,69167443464833945518173285814,70425033346012744527594622455,71682623227191543537015955064,74178153147655722821336411834,75455085841948355897553043195,287839480860625993977660] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (6 : Fin 18) :=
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
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 6)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 6))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R6


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R6
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (6 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (6 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (6 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (6 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R6


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R6

def spec (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨251,314,377,24,[24],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478],[]⟩
  | 1 => ⟨251,314,377,24,[25,24],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494],[]⟩
  | 2 => ⟨251,314,377,24,[26,24,25],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510],[]⟩
  | 3 => ⟨251,314,377,24,[27,24,25,26],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526],[]⟩
  | 4 => ⟨251,314,377,24,[28,24,25,26,27],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542],[]⟩
  | 5 => ⟨251,314,377,24,[29,24,25,26,27,28],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558],[]⟩
  | 6 => ⟨251,314,377,24,[30,24,25,26,27,28,29],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574],[]⟩
  | 7 => ⟨251,314,377,24,[31,24,25,26,27,28,29,30],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590],[]⟩
  | 8 => ⟨251,314,377,24,[32,24,25,26,27,28,29,30,31],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606],[]⟩
  | 9 => ⟨251,314,377,24,[33,24,25,26,27,28,29,30,31,32],[9,10,11,12,13,14,15,16,17,18,19,20,21,22],[607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622],[]⟩
  | 10 => ⟨251,314,377,24,[34,24,25,26,27,28,29,30,31,32,33],[10,11,12,13,14,15,16,17,18,19,20,21,22],[623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638],[]⟩
  | 11 => ⟨251,314,377,24,[35,24,25,26,27,28,29,30,31,32,33,34],[11,12,13,14,15,16,17,18,19,20,21,22],[639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654],[]⟩
  | 12 => ⟨188,251,377,24,[36],[12,13,14,15,16,17,18,19,20,21,22],[890,891,892,893],[58,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,59,60,61,62]⟩
  | 13 => ⟨188,251,377,24,[37,36],[13,14,15,16,17,18,19,20,21,22],[894,895,896,897],[59,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,60,61,62]⟩
  | 14 => ⟨188,251,377,24,[38,36,37],[14,15,16,17,18,19,20,21,22],[898,899,900,901],[60,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]⟩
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
  | 10 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 11 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  | 12 => [4,5,6,7,8,9,10,11,12,13,14,15,0,1,2,3,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | 13 => [4,5,6,7,8,9,10,11,12,13,14,15,0,1,2,3,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | 14 => [4,5,6,7,8,9,10,11,12,13,14,15,0,1,2,3,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | _ => []

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R6.rawLabels i

def donorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def owner (i : Fin 15) : ℕ := (#[4,4,4,4,4,4,4,4,4,4,4,4,3,3,3] : Array ℕ)[i.val]!
def offset (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 15) : ℕ := (#[15,16,17,18,19,20,21,22,23,24,25,26,39,40,41] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R6



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R6
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R6
noncomputable section

def unitSeat (i : Fin 46) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,27,28,29,30,31,32,33,34,35,36,37,38,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 15) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R6.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 46 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inr 12,.inr 13,.inr 14,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inl 43,.inl 44,.inl 45] : Array (Fin 46 ⊕ Fin 15))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 46) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,219]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,252,251,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,220]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,253,251,252,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,221]
  | 3 => [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,254,251,252,253,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,222]
  | 4 => [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,255,251,252,253,254,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,223]
  | 5 => [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,256,251,252,253,254,255,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274]
  | 6 => [91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,257,251,252,253,254,255,256,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274]
  | 7 => [107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,258,251,252,253,254,255,256,257,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274]
  | 8 => [123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,259,251,252,253,254,255,256,257,258,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274]
  | 9 => [139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,260,251,252,253,254,255,256,257,258,259,261,262,263,264,265,266,267,268,269,270,271,272,273,274]
  | 10 => [155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,261,251,252,253,254,255,256,257,258,259,260,262,263,264,265,266,267,268,269,270,271,272,273,274]
  | 11 => [171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,262,251,252,253,254,255,256,257,258,259,260,261,263,264,265,266,267,268,269,270,271,272,273,274]
  | 12 => [187,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,263,251,252,253,254,255,256,257,258,259,260,261,262,264,265,266,267,268,269,270,271,272,273,274]
  | 13 => [242,243,244,245,246,247,248,249,250,440,441,442,443,444,445,446,264,251,252,253,254,255,256,257,258,259,260,261,262,263,265,266,267,268,269,270,271,272,273,274]
  | 14 => [447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,265,251,252,253,254,255,256,257,258,259,260,261,262,263,264,266,267,268,269,270,271,272,273,274]
  | 15 => [655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,273,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,274,217]
  | 16 => [677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,274,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,273,218]
  | 17 => [699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,266,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,202]
  | 18 => [722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,267,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,203]
  | 19 => [745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,268,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,212]
  | 20 => [768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,269,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,213]
  | 21 => [791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,813,270,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,214]
  | 22 => [814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,271,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,215]
  | 23 => [837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,272,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,216]
  | 24 => [860,861,287,275,276,277,278,279,280,281,282,283,284,285,286,199,312,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,313]
  | 25 => [862,863,288,275,276,277,278,279,280,281,282,283,284,285,286,200,313,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312]
  | 26 => [864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,289,275,276,277,278,279,280,281,282,283,284,285,286,201]
  | 27 => [902,903,904,905,906,907,908,909,204,205,206,207,208,209,210,211,303,290,291,292,293,294,295,296,297,298,299,300,301,302,304,305,306,307,308,309,310,311,312,313]
  | 28 => [910,911,912,913,914,915,916,917,205,204,206,207,208,209,210,211,304,290,291,292,293,294,295,296,297,298,299,300,301,302,303,305,306,307,308,309,310,311,312,313]
  | 29 => [918,919,920,921,922,923,924,925,206,204,205,207,208,209,210,211,305,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,306,307,308,309,310,311,312,313]
  | 30 => [926,927,928,929,930,931,932,933,207,204,205,206,208,209,210,211,306,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,307,308,309,310,311,312,313]
  | 31 => [934,935,936,937,938,939,940,941,208,204,205,206,207,209,210,211,307,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,308,309,310,311,312,313]
  | 32 => [942,943,944,945,946,947,948,949,209,204,205,206,207,208,210,211,308,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,309,310,311,312,313]
  | 33 => [950,951,952,953,954,955,956,957,958,210,204,205,206,207,208,209,301,290,291,292,293,294,295,296,297,298,299,300,302,303,304,305,306,307,308,309,310,311,312,313]
  | 34 => [959,960,961,962,963,964,965,966,967,211,204,205,206,207,208,209,302,290,291,292,293,294,295,296,297,298,299,300,301,303,304,305,306,307,308,309,310,311,312,313]
  | 35 => [968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,188,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 36 => [983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,189,291,290,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 37 => [998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,190,292,290,291,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 38 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,191,293,290,291,292,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 39 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,192,294,290,291,292,293,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 40 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,193,295,290,291,292,293,294,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 41 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,194,296,290,291,292,293,294,295,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 42 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,195,297,290,291,292,293,294,295,296,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 43 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,196,298,290,291,292,293,294,295,296,297,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 44 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,197,299,290,291,292,293,294,295,296,297,298,300,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | 45 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,198,300,290,291,292,293,294,295,296,297,298,299,301,302,303,304,305,306,307,308,309,310,311,312,313]
  | _ => []


abbrev frameR6 : MidFrames 103 mass := catalogFrames massFits massOverlap (6 : Fin 18)

private theorem unitOK (i : Fin 46) : UnitListOK 1133 (start 6) (mass 6) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR6 : UnitBlock (I:=Fin 46) (b:=103) (lab roster (6 : Fin 18)) :=
  listedUnitBlock (lab roster 6) (label_readback 6) unitLabel unitOK

def donor (i : Fin 15) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 15) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (6 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 15) : (spec i).receiverStart = start 6 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 15) : next (donor i) ≠ 6 := by
  fin_cases i <;> decide +kernel

def catalogBankR6 (i : Fin 15) : CatalogBank roster next frameR6 (6 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 6) (label_readback 6) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR6 : CatalogMiddle roster next frameR6 (6 : Fin 18) (Fin 46) (Fin 15) (Fin 61) where
  unit := unitBlockR6
  bank := catalogBankR6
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

private theorem maskPaint (i : Fin 15) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 6 := by
  fin_cases i <;> decide +kernel

def maskR6 (i : Fin 15) : CatalogMaskTrace (middleR6.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR6.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 15) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 15) (h : middleR6.decode s = .inr i)
    (k : Fin (middleR6.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR6.bank i).order (.inl (.inr k))).val]! =
      start (middleR6.bank i).donor + coreWidth (middleR6.bank i).donor
        + (maskR6 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR6.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR6.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR6
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R6


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R6
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R6
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 46) (j : Fin 40) :
    some (unitBlockR6.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 15) (j : Fin 40) :
    ((catalogBankR6 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR6 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R6.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
    (middleR6.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR6,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR6,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR6 (s : Fin 61) (j : Fin 40) : R6.rawTag s j = middleR6.tag s j :=
  rawBands.tag_eq_of_readback 6 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR6.tag middleTagValue s j

#print axioms tagAgreeR6
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R6


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R6
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver6 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (6 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR6 tagAgreeR6 maskR6 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver6
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R6
