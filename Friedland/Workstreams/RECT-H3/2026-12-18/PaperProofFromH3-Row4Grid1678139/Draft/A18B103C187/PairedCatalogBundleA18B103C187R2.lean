import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R2
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1096]
  | 1 => [some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 1,some 0,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1097]
  | 2 => [some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 2,some 0,some 1,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1098]
  | 3 => [some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 3,some 0,some 1,some 2,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1099]
  | 4 => [some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 4,some 0,some 1,some 2,some 3,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1100]
  | 5 => [some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 5,some 0,some 1,some 2,some 3,some 4,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1101]
  | 6 => [some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 6,some 0,some 1,some 2,some 3,some 4,some 5,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1102]
  | 7 => [some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 7,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1103]
  | 8 => [some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 8,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1104]
  | 9 => [some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 9,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 1105]
  | 10 => [some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 10,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22]
  | 11 => [some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 11,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22]
  | 12 => [some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 12,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22]
  | 13 => [some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 13,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22]
  | 14 => [some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 14,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22]
  | 15 => [some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 15,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 16,some 17,some 18,some 19,some 20,some 21,some 22]
  | 16 => [some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 16,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 17,some 18,some 19,some 20,some 21,some 22]
  | 17 => [some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 23,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 24,some 23,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 25,some 23,some 24,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 26,some 23,some 24,some 25,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 27,some 23,some 24,some 25,some 26,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 28,some 23,some 24,some 25,some 26,some 27,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 29,some 23,some 24,some 25,some 26,some 27,some 28,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 30,some 23,some 24,some 25,some 26,some 27,some 28,some 29,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 31,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 26 => [some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 32,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 27 => [some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 33,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32,none,none,none,none,none,none,none,none,none,none,none,none]
  | 28 => [some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 34,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,none,none,none,none,none,none,none,none,none,none,none]
  | 29 => [some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 35,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,none,none,none,none,none,none,none,none,none,none]
  | 30 => [some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 36,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,none,none,none,none,none,none,none,none,none]
  | 31 => [some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 38,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,none,none,none,none,none,none,none,some 1095]
  | 32 => [some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 17,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 1080]
  | 33 => [some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 18,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 1081]
  | 34 => [some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 19,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 1082]
  | 35 => [some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 798,some 799,some 800,some 801,some 802,some 803,some 804,some 805,some 20,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 1083]
  | 36 => [some 806,some 807,some 808,some 809,some 810,some 811,some 812,some 813,some 814,some 815,some 816,some 817,some 818,some 819,some 820,some 821,some 822,some 823,some 824,some 825,some 826,some 21,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 1093]
  | 37 => [some 827,some 828,some 829,some 830,some 831,some 832,some 833,some 834,some 835,some 836,some 837,some 838,some 839,some 840,some 841,some 842,some 843,some 844,some 845,some 846,some 847,some 22,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 1094]
  | 38 => [some 848,some 37,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 1079,some 61,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60]
  | 39 => [some 849,some 850,some 851,some 852,some 853,some 854,some 855,some 1106,none,none,none,none,none,none,none,none,none,some 57,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 58,some 59,some 60,some 61]
  | 40 => [some 856,some 857,some 858,some 859,some 860,some 861,some 862,some 1107,some 1106,none,none,none,none,none,none,none,none,some 58,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 59,some 60,some 61]
  | 41 => [some 863,some 864,some 865,some 866,some 867,some 868,some 869,some 1108,some 1106,some 1107,none,none,none,none,none,none,none,some 59,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 60,some 61]
  | 42 => [some 870,some 871,some 872,some 873,some 874,some 875,some 876,some 1109,some 1106,some 1107,some 1108,none,none,none,none,none,none,some 60,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 61]
  | 43 => [some 877,some 878,some 879,some 880,some 881,some 882,some 883,some 884,some 1084,some 1085,some 1086,some 1087,some 1088,some 1089,some 1090,some 1091,some 1092,some 48,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 44 => [some 885,some 886,some 887,some 888,some 889,some 890,some 891,some 892,some 1085,some 1084,some 1086,some 1087,some 1088,some 1089,some 1090,some 1091,some 1092,some 49,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 45 => [some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 1086,some 1084,some 1085,some 1087,some 1088,some 1089,some 1090,some 1091,some 1092,some 50,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 46 => [some 901,some 902,some 903,some 904,some 905,some 906,some 907,some 908,some 1087,some 1084,some 1085,some 1086,some 1088,some 1089,some 1090,some 1091,some 1092,some 51,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 47 => [some 909,some 910,some 911,some 912,some 913,some 914,some 915,some 916,some 1088,some 1084,some 1085,some 1086,some 1087,some 1089,some 1090,some 1091,some 1092,some 52,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 48 => [some 917,some 918,some 919,some 920,some 921,some 922,some 923,some 924,some 1089,some 1084,some 1085,some 1086,some 1087,some 1088,some 1090,some 1091,some 1092,some 53,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 49 => [some 925,some 926,some 927,some 928,some 929,some 930,some 931,some 932,some 1090,some 1084,some 1085,some 1086,some 1087,some 1088,some 1089,some 1091,some 1092,some 54,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 50 => [some 933,some 934,some 935,some 936,some 937,some 938,some 939,some 940,some 1091,some 1084,some 1085,some 1086,some 1087,some 1088,some 1089,some 1090,some 1092,some 55,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 57,some 58,some 59,some 60,some 61]
  | 51 => [some 941,some 942,some 943,some 944,some 945,some 946,some 947,some 948,some 1092,some 1084,some 1085,some 1086,some 1087,some 1088,some 1089,some 1090,some 1091,some 56,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 57,some 58,some 59,some 60,some 61]
  | 52 => [some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 1070,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 53 => [some 965,some 966,some 967,some 968,some 969,some 970,some 971,some 972,some 973,some 974,some 975,some 976,some 977,some 978,some 979,some 980,some 1071,some 40,some 39,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 54 => [some 981,some 982,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 992,some 993,some 994,some 995,some 996,some 1072,some 41,some 39,some 40,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 55 => [some 997,some 998,some 999,some 1000,some 1001,some 1002,some 1003,some 1004,some 1005,some 1006,some 1007,some 1008,some 1009,some 1010,some 1011,some 1012,some 1073,some 42,some 39,some 40,some 41,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 56 => [some 1013,some 1014,some 1015,some 1016,some 1017,some 1018,some 1019,some 1020,some 1021,some 1022,some 1023,some 1024,some 1025,some 1026,some 1027,some 1028,some 1074,some 43,some 39,some 40,some 41,some 42,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 57 => [some 1029,some 1030,some 1031,some 1032,some 1033,some 1034,some 1035,some 1036,some 1037,some 1038,some 1039,some 1040,some 1041,some 1042,some 1043,some 1044,some 1075,some 44,some 39,some 40,some 41,some 42,some 43,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 58 => [some 1045,some 1046,some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 1054,some 1055,some 1056,some 1057,some 1058,some 1059,some 1060,some 1076,some 45,some 39,some 40,some 41,some 42,some 43,some 44,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 59 => [some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1077,some 46,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | 60 => [some 1117,some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 1078,some 47,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1096]
  | 1 => [204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1097]
  | 2 => [220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1098]
  | 3 => [236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1099]
  | 4 => [252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1100]
  | 5 => [268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1101]
  | 6 => [284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1102]
  | 7 => [300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,1103]
  | 8 => [316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1104]
  | 9 => [332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,1105]
  | 10 => [348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10]
  | 11 => [365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
  | 12 => [382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12]
  | 13 => [399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13]
  | 14 => [416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14]
  | 15 => [433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]
  | 16 => [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16]
  | 17 => [467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23]
  | 18 => [484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24]
  | 19 => [501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25]
  | 20 => [518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26]
  | 21 => [535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27]
  | 22 => [552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28]
  | 23 => [569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29]
  | 24 => [586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30]
  | 25 => [603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31]
  | 26 => [620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]
  | 27 => [637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]
  | 28 => [654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]
  | 29 => [671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  | 30 => [688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36]
  | 31 => [705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,1095]
  | 32 => [722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,1080]
  | 33 => [743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,1081]
  | 34 => [764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,1082]
  | 35 => [785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,1083]
  | 36 => [806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,1093]
  | 37 => [827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,1094]
  | 38 => [848,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,1079,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61]
  | 39 => [849,850,851,852,853,854,855,1106,1106,1106,1106,1106,1106,1106,1106,1106,1106,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57]
  | 40 => [856,857,858,859,860,861,862,1107,1107,1107,1107,1107,1107,1107,1107,1107,1107,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58]
  | 41 => [863,864,865,866,867,868,869,1108,1108,1108,1108,1108,1108,1108,1108,1108,1108,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59]
  | 42 => [870,871,872,873,874,875,876,1109,1109,1109,1109,1109,1109,1109,1109,1109,1109,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60]
  | 43 => [877,878,879,880,881,882,883,884,1084,1084,1084,1084,1084,1084,1084,1084,1084,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48]
  | 44 => [885,886,887,888,889,890,891,892,1085,1085,1085,1085,1085,1085,1085,1085,1085,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49]
  | 45 => [893,894,895,896,897,898,899,900,1086,1086,1086,1086,1086,1086,1086,1086,1086,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50]
  | 46 => [901,902,903,904,905,906,907,908,1087,1087,1087,1087,1087,1087,1087,1087,1087,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51]
  | 47 => [909,910,911,912,913,914,915,916,1088,1088,1088,1088,1088,1088,1088,1088,1088,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52]
  | 48 => [917,918,919,920,921,922,923,924,1089,1089,1089,1089,1089,1089,1089,1089,1089,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53]
  | 49 => [925,926,927,928,929,930,931,932,1090,1090,1090,1090,1090,1090,1090,1090,1090,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54]
  | 50 => [933,934,935,936,937,938,939,940,1091,1091,1091,1091,1091,1091,1091,1091,1091,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55]
  | 51 => [941,942,943,944,945,946,947,948,1092,1092,1092,1092,1092,1092,1092,1092,1092,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56]
  | 52 => [949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,1070,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39]
  | 53 => [965,966,967,968,969,970,971,972,973,974,975,976,977,978,979,980,1071,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40]
  | 54 => [981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,1072,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41]
  | 55 => [997,998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1073,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42]
  | 56 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,1028,1074,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43]
  | 57 => [1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,1044,1075,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44]
  | 58 => [1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1076,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45]
  | 59 => [1061,1062,1063,1064,1065,1066,1067,1068,1069,1110,1111,1112,1113,1114,1115,1116,1077,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46]
  | 60 => [1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1078,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[18843886473536289918948220992,31419785285324281479177050128,75435431126582243955309922010,11686206778647862501366571,0,0,0,0,0,0,0,0,1257589806220600868633313280,2515179687399399878054645825,3772769568578198887475978370,5030359449756997896897310915,6287949330935796906318643460,7545539212114595915739976005,8803129093293394925161308550,10060718974472193934582641095,11318308855650992944003973640,12575898736829791953425306185,13833483895642108093201425034,15090771545366003445329081035,16329018613430968387955114764,16348668455324387122477323085,17606258336503186131898655630,18863848217681985141319988174,20121438098860784150741320655,21379027980039583160162649104,22636617861218382169583719505,23894207742397181178988274834,25151797623575980187335865555,26409387504754779128037721364,27666977385933573739412542805,28924567267112091273857164694,30182157148272875884769015255,31439747028298753389583500824,32697336835690576104166626905,33954921994502892243942745754,35212209644226787596070401755,36450456712291752538696435484,36470106554185171273218643805,37727696435363970282639976350,38985286316542769292061308894,40242876197721568301482641375,41500466078900367241093711904,42758055885120968179537287265,42758055960079166320325306530,44015645841257965329746639074,45273235722436764338077186275,46530825602444341502639491364,46530825603615563348589304165,51541535286437336183895652838,54076360093363676393593281129,56591539855721274413509688043,59106719618078872432352353133,61621899380436470451195018223,64137079142794068470037683313,65394673821297548489892248819,66652263702476347499313581364,67909853583655146508734913909,69167443464833945518156246454,70425033346012744527577578999,71682623227191543536998911544,72940213108370342546420244089,66634763062040021438879739578,57829172265371705106126835190,8783167424106041303938833455,75455388073403259536286052936,287839480860625993977660] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (2 : Fin 18) :=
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
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 2)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 2))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R2


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R2
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (2 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (2 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (2 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (2 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R2


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R2

def spec (i : Fin 19) : BankSpec :=
  match i.val with
  | 0 => ⟨0,62,125,23,[23],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483],[]⟩
  | 1 => ⟨0,62,125,23,[24,23],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500],[]⟩
  | 2 => ⟨0,62,125,23,[25,23,24],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517],[]⟩
  | 3 => ⟨0,62,125,23,[26,23,24,25],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534],[]⟩
  | 4 => ⟨0,62,125,23,[27,23,24,25,26],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551],[]⟩
  | 5 => ⟨0,62,125,23,[28,23,24,25,26,27],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568],[]⟩
  | 6 => ⟨0,62,125,23,[29,23,24,25,26,27,28],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585],[]⟩
  | 7 => ⟨0,62,125,23,[30,23,24,25,26,27,28,29],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602],[]⟩
  | 8 => ⟨0,62,125,23,[31,23,24,25,26,27,28,29,30],[8,9,10,11,12,13,14,15,16,17,18,19,20,21],[603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619],[]⟩
  | 9 => ⟨0,62,125,23,[32,23,24,25,26,27,28,29,30,31],[9,10,11,12,13,14,15,16,17,18,19,20,21],[620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636],[]⟩
  | 10 => ⟨0,62,125,23,[33,23,24,25,26,27,28,29,30,31,32],[10,11,12,13,14,15,16,17,18,19,20,21],[637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653],[]⟩
  | 11 => ⟨0,62,125,23,[34,23,24,25,26,27,28,29,30,31,32,33],[11,12,13,14,15,16,17,18,19,20,21],[654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670],[]⟩
  | 12 => ⟨0,62,125,23,[35,23,24,25,26,27,28,29,30,31,32,33,34],[12,13,14,15,16,17,18,19,20,21],[671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687],[]⟩
  | 13 => ⟨0,62,125,23,[36,23,24,25,26,27,28,29,30,31,32,33,34,35],[13,14,15,16,17,18,19,20,21],[688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704],[]⟩
  | 14 => ⟨0,62,125,23,[38,23,24,25,26,27,28,29,30,31,32,33,34,35,36],[15,16,17,18,19,20,21],[705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,1095],[]⟩
  | 15 => ⟨1070,0,125,23,[36],[13,14,15,16,17,18,19,20,21],[849,850,851,852,853,854,855],[57,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,58,59,60,61]⟩
  | 16 => ⟨1070,0,125,23,[37,36],[14,15,16,17,18,19,20,21],[856,857,858,859,860,861,862],[58,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,59,60,61]⟩
  | 17 => ⟨1070,0,125,23,[38,36,37],[15,16,17,18,19,20,21],[863,864,865,866,867,868,869],[59,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,60,61]⟩
  | 18 => ⟨1070,0,125,23,[39,36,37,38],[16,17,18,19,20,21],[870,871,872,873,874,875,876],[60,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 19) : List ℕ :=
  match i.val with
  | 0 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 1 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 2 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 3 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 4 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 5 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 6 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 7 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 8 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 9 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 10 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 11 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 12 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 13 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 14 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,39]
  | 15 => [7,8,9,10,11,12,13,14,15,16,0,1,2,3,4,5,6,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | 16 => [7,8,9,10,11,12,13,14,15,16,0,1,2,3,4,5,6,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | 17 => [7,8,9,10,11,12,13,14,15,16,0,1,2,3,4,5,6,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | 18 => [7,8,9,10,11,12,13,14,15,16,0,1,2,3,4,5,6,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | _ => []

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R2.rawLabels i

def donorMass (i : Fin 19) : ℕ := (#[62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 19) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,62,62,62,62] : Array ℕ)[i.val]!
def owner (i : Fin 19) : ℕ := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,17,17,17] : Array ℕ)[i.val]!
def offset (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,13,14,15,16] : Array ℕ)[i.val]!
def seat (i : Fin 19) : ℕ := (#[17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,39,40,41,42] : Array ℕ)[i.val]!

def rawTag (i : Fin 19) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 19) : BankOK 1133 103 (donorMass i) (successorMass i) 63
    (donorMass i-(103-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 19) : (receipt i).length=40 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 19) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 19) : (receipt i).all (fun j => j<40)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 19) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R2



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R2
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R2
noncomputable section

def unitSeat (i : Fin 42) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,32,33,34,35,36,37,38,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 19) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R2.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,13,14,15,16] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 42 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inr 15,.inr 16,.inr 17,.inr 18,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41] : Array (Fin 42 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 42) : List ℕ :=
  match i.val with
  | 0 => [188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1096]
  | 1 => [204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1097]
  | 2 => [220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,2,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1098]
  | 3 => [236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,3,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1099]
  | 4 => [252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,4,0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1100]
  | 5 => [268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,5,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1101]
  | 6 => [284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,6,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1102]
  | 7 => [300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,7,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1103]
  | 8 => [316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,8,0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1104]
  | 9 => [332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,9,0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,1105]
  | 10 => [348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,10,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22]
  | 11 => [365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,11,0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21,22]
  | 12 => [382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,12,0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22]
  | 13 => [399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,13,0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,21,22]
  | 14 => [416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,14,0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22]
  | 15 => [433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,15,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22]
  | 16 => [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,16,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22]
  | 17 => [722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,17,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1080]
  | 18 => [743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,18,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1081]
  | 19 => [764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,19,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1082]
  | 20 => [785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,20,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1083]
  | 21 => [806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,21,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1093]
  | 22 => [827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,22,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1094]
  | 23 => [848,37,23,24,25,26,27,28,29,30,31,32,33,34,35,36,1079,61,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60]
  | 24 => [877,878,879,880,881,882,883,884,1084,1085,1086,1087,1088,1089,1090,1091,1092,48,39,40,41,42,43,44,45,46,47,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | 25 => [885,886,887,888,889,890,891,892,1085,1084,1086,1087,1088,1089,1090,1091,1092,49,39,40,41,42,43,44,45,46,47,48,50,51,52,53,54,55,56,57,58,59,60,61]
  | 26 => [893,894,895,896,897,898,899,900,1086,1084,1085,1087,1088,1089,1090,1091,1092,50,39,40,41,42,43,44,45,46,47,48,49,51,52,53,54,55,56,57,58,59,60,61]
  | 27 => [901,902,903,904,905,906,907,908,1087,1084,1085,1086,1088,1089,1090,1091,1092,51,39,40,41,42,43,44,45,46,47,48,49,50,52,53,54,55,56,57,58,59,60,61]
  | 28 => [909,910,911,912,913,914,915,916,1088,1084,1085,1086,1087,1089,1090,1091,1092,52,39,40,41,42,43,44,45,46,47,48,49,50,51,53,54,55,56,57,58,59,60,61]
  | 29 => [917,918,919,920,921,922,923,924,1089,1084,1085,1086,1087,1088,1090,1091,1092,53,39,40,41,42,43,44,45,46,47,48,49,50,51,52,54,55,56,57,58,59,60,61]
  | 30 => [925,926,927,928,929,930,931,932,1090,1084,1085,1086,1087,1088,1089,1091,1092,54,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,58,59,60,61]
  | 31 => [933,934,935,936,937,938,939,940,1091,1084,1085,1086,1087,1088,1089,1090,1092,55,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,56,57,58,59,60,61]
  | 32 => [941,942,943,944,945,946,947,948,1092,1084,1085,1086,1087,1088,1089,1090,1091,56,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,58,59,60,61]
  | 33 => [949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,1070,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | 34 => [965,966,967,968,969,970,971,972,973,974,975,976,977,978,979,980,1071,40,39,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | 35 => [981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,1072,41,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | 36 => [997,998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1073,42,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | 37 => [1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,1027,1028,1074,43,39,40,41,42,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | 38 => [1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,1044,1075,44,39,40,41,42,43,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | 39 => [1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1076,45,39,40,41,42,43,44,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | 40 => [1061,1062,1063,1064,1065,1066,1067,1068,1069,1110,1111,1112,1113,1114,1115,1116,1077,46,39,40,41,42,43,44,45,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | 41 => [1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1078,47,39,40,41,42,43,44,45,46,48,49,50,51,52,53,54,55,56,57,58,59,60,61]
  | _ => []


abbrev frameR2 : MidFrames 103 mass := catalogFrames massFits massOverlap (2 : Fin 18)

private theorem unitOK (i : Fin 42) : UnitListOK 1133 (start 2) (mass 2) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR2 : UnitBlock (I:=Fin 42) (b:=103) (lab roster (2 : Fin 18)) :=
  listedUnitBlock (lab roster 2) (label_readback 2) unitLabel unitOK

def donor (i : Fin 19) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (2 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 2 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 2 := by
  fin_cases i <;> decide +kernel

def catalogBankR2 (i : Fin 19) : CatalogBank roster next frameR2 (2 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 2) (label_readback 2) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR2 : CatalogMiddle roster next frameR2 (2 : Fin 18) (Fin 42) (Fin 19) (Fin 61) where
  unit := unitBlockR2
  bank := catalogBankR2
  decode := middleDecode

private theorem bankCutoff (i : Fin 19) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 19) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 19) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 19) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 19) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 2 := by
  fin_cases i <;> decide +kernel

def maskR2 (i : Fin 19) : CatalogMaskTrace (middleR2.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR2.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 19) (h : middleR2.decode s = .inr i)
    (k : Fin (middleR2.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR2.bank i).order (.inl (.inr k))).val]! =
      start (middleR2.bank i).donor + coreWidth (middleR2.bank i).donor
        + (maskR2 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR2.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR2.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR2
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R2


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R2
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R2
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 42) (j : Fin 40) :
    some (unitBlockR2.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 19) (j : Fin 40) :
    ((catalogBankR2 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR2 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R2.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
    (middleR2.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR2,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR2,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR2 (s : Fin 61) (j : Fin 40) : R2.rawTag s j = middleR2.tag s j :=
  rawBands.tag_eq_of_readback 2 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR2.tag middleTagValue s j

#print axioms tagAgreeR2
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R2


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R2
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver2 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (2 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR2 tagAgreeR2 maskR2 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver2
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R2
