import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R5
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 155]
  | 1 => [some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 189,some 188,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 156]
  | 2 => [some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 190,some 188,some 189,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 157]
  | 3 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 191,some 188,some 189,some 190,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 158]
  | 4 => [some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 192,some 188,some 189,some 190,some 191,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 159]
  | 5 => [some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 193,some 188,some 189,some 190,some 191,some 192,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 160]
  | 6 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 194,some 188,some 189,some 190,some 191,some 192,some 193,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 7 => [some 106,some 107,some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 195,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 8 => [some 122,some 123,some 124,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 196,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 9 => [some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 377,some 378,some 379,some 380,some 381,some 197,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 10 => [some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 198,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 11 => [some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 199,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 12 => [some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 200,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 13 => [some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 201,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 14 => [some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 202,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 15 => [some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 203,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211]
  | 16 => [some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 212,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 213,some 212,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 214,some 212,some 213,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 215,some 212,some 213,some 214,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 216,some 212,some 213,some 214,some 215,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 217,some 212,some 213,some 214,some 215,some 216,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 218,some 212,some 213,some 214,some 215,some 216,some 217,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 219,some 212,some 213,some 214,some 215,some 216,some 217,some 218,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 220,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 221,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 26 => [some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 222,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 27 => [some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 223,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,none,none,none,none,none,none,none,none,none,none,none,none]
  | 28 => [some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 210,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 211,some 153]
  | 29 => [some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 211,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 210,some 154]
  | 30 => [some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 204,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 140]
  | 31 => [some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 205,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 141]
  | 32 => [some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 206,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 149]
  | 33 => [some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 798,some 799,some 207,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 150]
  | 34 => [some 800,some 801,some 802,some 803,some 804,some 805,some 806,some 807,some 808,some 809,some 810,some 811,some 812,some 813,some 814,some 815,some 816,some 817,some 818,some 819,some 820,some 821,some 208,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 151]
  | 35 => [some 822,some 823,some 824,some 825,some 826,some 827,some 828,some 829,some 830,some 831,some 832,some 833,some 834,some 835,some 836,some 837,some 838,some 839,some 840,some 841,some 842,some 843,some 209,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 152]
  | 36 => [some 844,some 845,some 224,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 137,some 249,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 250]
  | 37 => [some 846,some 847,some 225,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 138,some 250,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249]
  | 38 => [some 848,some 849,some 850,some 851,some 852,some 853,some 854,some 855,some 856,some 857,some 858,some 859,some 860,some 861,some 862,some 863,some 864,some 865,some 866,some 867,some 868,some 869,some 870,some 871,some 872,some 873,some 226,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 139]
  | 39 => [some 874,some 875,some 876,some 877,some 161,none,none,none,none,none,none,none,none,none,none,none,some 246,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 247,some 248,some 249,some 250]
  | 40 => [some 878,some 879,some 880,some 881,some 162,some 161,none,none,none,none,none,none,none,none,none,none,some 247,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 248,some 249,some 250]
  | 41 => [some 882,some 883,some 884,some 885,some 163,some 161,some 162,none,none,none,none,none,none,none,none,none,some 248,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 249,some 250]
  | 42 => [some 886,some 887,some 888,some 889,some 890,some 891,some 892,some 893,some 894,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 242,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 43 => [some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 143,some 142,some 144,some 145,some 146,some 147,some 148,some 243,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 44 => [some 904,some 905,some 906,some 907,some 908,some 909,some 910,some 911,some 912,some 144,some 142,some 143,some 145,some 146,some 147,some 148,some 244,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 245,some 246,some 247,some 248,some 249,some 250]
  | 45 => [some 913,some 914,some 915,some 916,some 917,some 918,some 919,some 920,some 921,some 145,some 142,some 143,some 144,some 146,some 147,some 148,some 245,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 246,some 247,some 248,some 249,some 250]
  | 46 => [some 922,some 923,some 924,some 925,some 926,some 927,some 928,some 929,some 930,some 931,some 147,some 142,some 143,some 144,some 145,some 148,some 240,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 47 => [some 932,some 933,some 934,some 935,some 936,some 937,some 938,some 939,some 940,some 941,some 148,some 142,some 143,some 144,some 145,some 147,some 241,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 48 => [some 942,some 943,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 146,some 142,some 143,some 144,some 145,some 239,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 49 => [some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 966,some 967,some 125,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 50 => [some 968,some 969,some 970,some 971,some 972,some 973,some 974,some 975,some 976,some 977,some 978,some 979,some 980,some 981,some 982,some 126,some 228,some 227,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 51 => [some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 997,some 127,some 229,some 227,some 228,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 52 => [some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006,some 1007,some 1008,some 1009,some 1010,some 1011,some 1012,some 128,some 230,some 227,some 228,some 229,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 53 => [some 1013,some 1014,some 1015,some 1016,some 1017,some 1018,some 1019,some 1020,some 1021,some 1022,some 1023,some 1024,some 1025,some 1026,some 1027,some 129,some 231,some 227,some 228,some 229,some 230,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 54 => [some 1028,some 1029,some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 1042,some 130,some 232,some 227,some 228,some 229,some 230,some 231,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 55 => [some 1043,some 1044,some 1045,some 1046,some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 1054,some 1055,some 1056,some 1057,some 131,some 233,some 227,some 228,some 229,some 230,some 231,some 232,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 56 => [some 1058,some 1059,some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 132,some 234,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 57 => [some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 133,some 235,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 58 => [some 1088,some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 134,some 236,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 59 => [some 1103,some 1104,some 1105,some 1106,some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 135,some 237,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 60 => [some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 136,some 238,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,155]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,156]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,157]
  | 3 => [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,158]
  | 4 => [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,159]
  | 5 => [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,160]
  | 6 => [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194]
  | 7 => [106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195]
  | 8 => [122,123,124,164,165,166,167,168,169,170,171,172,173,174,175,176,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196]
  | 9 => [177,178,179,180,181,182,183,184,185,186,187,377,378,379,380,381,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197]
  | 10 => [382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198]
  | 11 => [398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199]
  | 12 => [414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200]
  | 13 => [430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201]
  | 14 => [446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202]
  | 15 => [462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203]
  | 16 => [478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212]
  | 17 => [494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213]
  | 18 => [510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214]
  | 19 => [526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215]
  | 20 => [542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216]
  | 21 => [558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217]
  | 22 => [574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218]
  | 23 => [590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219]
  | 24 => [606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220]
  | 25 => [622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221]
  | 26 => [638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222]
  | 27 => [654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223]
  | 28 => [670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,153]
  | 29 => [691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,154]
  | 30 => [712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,140]
  | 31 => [734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205,141]
  | 32 => [756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206,149]
  | 33 => [778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,150]
  | 34 => [800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,151]
  | 35 => [822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209,152]
  | 36 => [844,845,224,224,224,224,224,224,224,224,224,224,224,224,224,137,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249]
  | 37 => [846,847,225,225,225,225,225,225,225,225,225,225,225,225,225,138,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250]
  | 38 => [848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,226,226,226,226,226,226,226,226,226,226,226,226,226,139]
  | 39 => [874,875,876,877,161,161,161,161,161,161,161,161,161,161,161,161,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246]
  | 40 => [878,879,880,881,162,162,162,162,162,162,162,162,162,162,162,162,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247]
  | 41 => [882,883,884,885,163,163,163,163,163,163,163,163,163,163,163,163,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248]
  | 42 => [886,887,888,889,890,891,892,893,894,142,142,142,142,142,142,142,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242]
  | 43 => [895,896,897,898,899,900,901,902,903,143,143,143,143,143,143,143,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243]
  | 44 => [904,905,906,907,908,909,910,911,912,144,144,144,144,144,144,144,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244]
  | 45 => [913,914,915,916,917,918,919,920,921,145,145,145,145,145,145,145,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245]
  | 46 => [922,923,924,925,926,927,928,929,930,931,147,147,147,147,147,147,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240]
  | 47 => [932,933,934,935,936,937,938,939,940,941,148,148,148,148,148,148,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241]
  | 48 => [942,943,944,945,946,947,948,949,950,951,952,146,146,146,146,146,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239]
  | 49 => [953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,125,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227]
  | 50 => [968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,126,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228]
  | 51 => [983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,127,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229]
  | 52 => [998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,128,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230]
  | 53 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,129,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231]
  | 54 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,130,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232]
  | 55 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,131,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233]
  | 56 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,132,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234]
  | 57 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,133,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235]
  | 58 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,134,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236]
  | 59 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,135,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237]
  | 60 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,136,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1237940039285380274899124224,2514872733578013351115755585,3772764846211716017830764674,5030359449756997896897310915,6287949404722773201156849924,7545539287054493715185029445,8803129168233292724606361990,64116930379115524309133324743,54053333533377747343405706612,5010397815708443736748526444,10060719049430392075379444165,3752808650162495882673820232,41480503285339898117499937092,33934965047681878032007940322,60599800497051100778640861540,43318333141827890158,0,0,0,0,0,0,0,12575591783005831940985061376,13833181664187204435907748490,15090771545366003445329081035,16348361426544802454750413580,17605951307723601464171746125,18863541188902400473593078670,20121131070081199483014411215,21378720951259998492435743760,22636310832438797501857076305,23893900713617596511278408850,25151490594796395520699741395,26409080475975194530121073940,27666670357153993539542406485,28924260238332792548963739030,30181850119511591558385071575,31439440000690390567806404120,32697029881869189577227736665,33954619763047988586649069210,35212209644226787596070401755,35212516673006372263797311260,36470106554185171273218639644,37727696435363965814783203165,38984979287763184624334399390,38985286316542769292061308895,40242876197721568301482375135,41500466078882066969561008160,41500466078900367310903973985,42758055960079166320325306530,44015645841257965328655853730,46530518499877780540074375395,47788415484794362358010636710,50303288218354075367783426470,54056715048794938669504305704,55333954771867151946681858795,57849134534206454092038331244,60364007267802767784496786350,61621904177760865518811810864,62879494058939946003209854065,64137083940118749410677697714,65394673821297548488818506995,66652263702476347499313581364,67909853583655146508751691125,69167443464833945518173285814,70425033346012744527594622455,71682623227191543537015955064,74178153147655722821336411834,75455085841948355897553043195,287839480860625993977660] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (5 : Fin 18) :=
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
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 5)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 5))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R5


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R5
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (5 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (5 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (5 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (5 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R5


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R5

def spec (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨188,251,314,24,[24],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493],[]⟩
  | 1 => ⟨188,251,314,24,[25,24],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509],[]⟩
  | 2 => ⟨188,251,314,24,[26,24,25],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525],[]⟩
  | 3 => ⟨188,251,314,24,[27,24,25,26],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541],[]⟩
  | 4 => ⟨188,251,314,24,[28,24,25,26,27],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557],[]⟩
  | 5 => ⟨188,251,314,24,[29,24,25,26,27,28],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573],[]⟩
  | 6 => ⟨188,251,314,24,[30,24,25,26,27,28,29],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589],[]⟩
  | 7 => ⟨188,251,314,24,[31,24,25,26,27,28,29,30],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605],[]⟩
  | 8 => ⟨188,251,314,24,[32,24,25,26,27,28,29,30,31],[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621],[]⟩
  | 9 => ⟨188,251,314,24,[33,24,25,26,27,28,29,30,31,32],[9,10,11,12,13,14,15,16,17,18,19,20,21,22],[622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637],[]⟩
  | 10 => ⟨188,251,314,24,[34,24,25,26,27,28,29,30,31,32,33],[10,11,12,13,14,15,16,17,18,19,20,21,22],[638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653],[]⟩
  | 11 => ⟨188,251,314,24,[35,24,25,26,27,28,29,30,31,32,33,34],[11,12,13,14,15,16,17,18,19,20,21,22],[654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669],[]⟩
  | 12 => ⟨125,188,314,24,[36],[12,13,14,15,16,17,18,19,20,21,22],[874,875,876,877],[58,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,59,60,61,62]⟩
  | 13 => ⟨125,188,314,24,[37,36],[13,14,15,16,17,18,19,20,21,22],[878,879,880,881],[59,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,60,61,62]⟩
  | 14 => ⟨125,188,314,24,[38,36,37],[14,15,16,17,18,19,20,21,22],[882,883,884,885],[60,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,62]⟩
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

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R5.rawLabels i

def donorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 15) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def owner (i : Fin 15) : ℕ := (#[3,3,3,3,3,3,3,3,3,3,3,3,2,2,2] : Array ℕ)[i.val]!
def offset (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 15) : ℕ := (#[16,17,18,19,20,21,22,23,24,25,26,27,39,40,41] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R5



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R5
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R5
noncomputable section

def unitSeat (i : Fin 46) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,28,29,30,31,32,33,34,35,36,37,38,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 15) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R5.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 46 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inr 12,.inr 13,.inr 14,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inl 43,.inl 44,.inl 45] : Array (Fin 46 ⊕ Fin 15))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 46) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,155]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,189,188,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,156]
  | 2 => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,190,188,189,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,157]
  | 3 => [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,191,188,189,190,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,158]
  | 4 => [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,192,188,189,190,191,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,159]
  | 5 => [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,193,188,189,190,191,192,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,160]
  | 6 => [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,194,188,189,190,191,192,193,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211]
  | 7 => [106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,195,188,189,190,191,192,193,194,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211]
  | 8 => [122,123,124,164,165,166,167,168,169,170,171,172,173,174,175,176,196,188,189,190,191,192,193,194,195,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211]
  | 9 => [177,178,179,180,181,182,183,184,185,186,187,377,378,379,380,381,197,188,189,190,191,192,193,194,195,196,198,199,200,201,202,203,204,205,206,207,208,209,210,211]
  | 10 => [382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,198,188,189,190,191,192,193,194,195,196,197,199,200,201,202,203,204,205,206,207,208,209,210,211]
  | 11 => [398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,199,188,189,190,191,192,193,194,195,196,197,198,200,201,202,203,204,205,206,207,208,209,210,211]
  | 12 => [414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,200,188,189,190,191,192,193,194,195,196,197,198,199,201,202,203,204,205,206,207,208,209,210,211]
  | 13 => [430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,201,188,189,190,191,192,193,194,195,196,197,198,199,200,202,203,204,205,206,207,208,209,210,211]
  | 14 => [446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,202,188,189,190,191,192,193,194,195,196,197,198,199,200,201,203,204,205,206,207,208,209,210,211]
  | 15 => [462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,203,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,204,205,206,207,208,209,210,211]
  | 16 => [670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,210,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,211,153]
  | 17 => [691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,211,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,210,154]
  | 18 => [712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,204,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,140]
  | 19 => [734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,205,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,141]
  | 20 => [756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,206,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,149]
  | 21 => [778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,207,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,150]
  | 22 => [800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,208,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,151]
  | 23 => [822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,209,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,152]
  | 24 => [844,845,224,212,213,214,215,216,217,218,219,220,221,222,223,137,249,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,250]
  | 25 => [846,847,225,212,213,214,215,216,217,218,219,220,221,222,223,138,250,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249]
  | 26 => [848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,226,212,213,214,215,216,217,218,219,220,221,222,223,139]
  | 27 => [886,887,888,889,890,891,892,893,894,142,143,144,145,146,147,148,242,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,243,244,245,246,247,248,249,250]
  | 28 => [895,896,897,898,899,900,901,902,903,143,142,144,145,146,147,148,243,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,244,245,246,247,248,249,250]
  | 29 => [904,905,906,907,908,909,910,911,912,144,142,143,145,146,147,148,244,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,245,246,247,248,249,250]
  | 30 => [913,914,915,916,917,918,919,920,921,145,142,143,144,146,147,148,245,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,246,247,248,249,250]
  | 31 => [922,923,924,925,926,927,928,929,930,931,147,142,143,144,145,148,240,227,228,229,230,231,232,233,234,235,236,237,238,239,241,242,243,244,245,246,247,248,249,250]
  | 32 => [932,933,934,935,936,937,938,939,940,941,148,142,143,144,145,147,241,227,228,229,230,231,232,233,234,235,236,237,238,239,240,242,243,244,245,246,247,248,249,250]
  | 33 => [942,943,944,945,946,947,948,949,950,951,952,146,142,143,144,145,239,227,228,229,230,231,232,233,234,235,236,237,238,240,241,242,243,244,245,246,247,248,249,250]
  | 34 => [953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,125,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 35 => [968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,126,228,227,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 36 => [983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,127,229,227,228,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 37 => [998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,128,230,227,228,229,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 38 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,129,231,227,228,229,230,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 39 => [1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,130,232,227,228,229,230,231,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 40 => [1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,131,233,227,228,229,230,231,232,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 41 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,132,234,227,228,229,230,231,232,233,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 42 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,133,235,227,228,229,230,231,232,233,234,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 43 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,134,236,227,228,229,230,231,232,233,234,235,237,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 44 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,135,237,227,228,229,230,231,232,233,234,235,236,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 45 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,136,238,227,228,229,230,231,232,233,234,235,236,237,239,240,241,242,243,244,245,246,247,248,249,250]
  | _ => []


abbrev frameR5 : MidFrames 103 mass := catalogFrames massFits massOverlap (5 : Fin 18)

private theorem unitOK (i : Fin 46) : UnitListOK 1133 (start 5) (mass 5) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR5 : UnitBlock (I:=Fin 46) (b:=103) (lab roster (5 : Fin 18)) :=
  listedUnitBlock (lab roster 5) (label_readback 5) unitLabel unitOK

def donor (i : Fin 15) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 15) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (5 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 15) : (spec i).receiverStart = start 5 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 15) : next (donor i) ≠ 5 := by
  fin_cases i <;> decide +kernel

def catalogBankR5 (i : Fin 15) : CatalogBank roster next frameR5 (5 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 5) (label_readback 5) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR5 : CatalogMiddle roster next frameR5 (5 : Fin 18) (Fin 46) (Fin 15) (Fin 61) where
  unit := unitBlockR5
  bank := catalogBankR5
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

private theorem maskPaint (i : Fin 15) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 5 := by
  fin_cases i <;> decide +kernel

def maskR5 (i : Fin 15) : CatalogMaskTrace (middleR5.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR5.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 15) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 15) (h : middleR5.decode s = .inr i)
    (k : Fin (middleR5.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR5.bank i).order (.inl (.inr k))).val]! =
      start (middleR5.bank i).donor + coreWidth (middleR5.bank i).donor
        + (maskR5 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR5.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR5.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR5
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R5


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R5
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R5
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 46) (j : Fin 40) :
    some (unitBlockR5.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 15) (j : Fin 40) :
    ((catalogBankR5 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR5 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R5.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
    (middleR5.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR5,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR5,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR5 (s : Fin 61) (j : Fin 40) : R5.rawTag s j = middleR5.tag s j :=
  rawBands.tag_eq_of_readback 5 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR5.tag middleTagValue s j

#print axioms tagAgreeR5
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R5


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R5
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver5 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (5 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR5 tagAgreeR5 maskR5 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver5
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R5
