import PairedInputA18B103C187
import PairedInputA18B103C187Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R12
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 61) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 1 => [some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 630,some 629,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 2 => [some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 631,some 629,some 630,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 3 => [some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 632,some 629,some 630,some 631,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 4 => [some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 633,some 629,some 630,some 631,some 632,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 5 => [some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 634,some 629,some 630,some 631,some 632,some 633,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 6 => [some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 635,some 629,some 630,some 631,some 632,some 633,some 634,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 7 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 636,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 8 => [some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 637,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 9 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 638,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 10 => [some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 639,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 11 => [some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 640,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 12 => [some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 641,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 13 => [some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 653,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 654,some 653,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 655,some 653,some 654,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 656,some 653,some 654,some 655,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 657,some 653,some 654,some 655,some 656,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 658,some 653,some 654,some 655,some 656,some 657,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 659,some 653,some 654,some 655,some 656,some 657,some 658,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 660,some 653,some 654,some 655,some 656,some 657,some 658,some 659,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 644,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652]
  | 22 => [some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 645,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 644,some 591]
  | 23 => [some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 646,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 644,some 592]
  | 24 => [some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 647,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 644,some 593]
  | 25 => [some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 648,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 644,some 594]
  | 26 => [some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 649,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 644,some 595]
  | 27 => [some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 650,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 644,some 596]
  | 28 => [some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 651,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 644,some 597]
  | 29 => [some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 652,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 644,some 598]
  | 30 => [some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 605,some 606,some 607,some 608,some 609,some 642,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 578]
  | 31 => [some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 818,some 819,some 820,some 821,some 822,some 823,some 643,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 590]
  | 32 => [some 824,some 825,some 826,some 827,some 828,some 829,some 661,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 571,some 674,some 668,some 669,some 670,some 671,some 672,some 673,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 33 => [some 830,some 831,some 832,some 833,some 834,some 835,some 662,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 572,some 675,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 34 => [some 836,some 837,some 838,some 839,some 840,some 841,some 663,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 573,some 676,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 35 => [some 842,some 843,some 844,some 845,some 846,some 847,some 664,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 574,some 677,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 36 => [some 848,some 849,some 850,some 851,some 852,some 853,some 665,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 575,some 678,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 37 => [some 854,some 855,some 856,some 857,some 858,some 859,some 666,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 576,some 679,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 38 => [some 860,some 861,some 862,some 863,some 864,some 865,some 667,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 577,some 680,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 39 => [some 866,some 867,some 868,some 869,some 870,some 871,some 872,some 873,some 874,some 875,some 876,some 877,some 878,some 879,some 880,some 881,some 882,some 883,some 884,some 885,some 886,some 887,some 888,some 889,some 890,some 599,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 40 => [some 891,some 892,some 893,some 894,some 895,some 896,some 897,some 898,some 899,some 900,some 901,some 902,some 903,some 904,some 905,some 906,some 907,some 908,some 909,some 910,some 911,some 912,some 913,some 914,some 915,some 600,some 599,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 41 => [some 916,some 917,some 918,some 919,some 920,some 921,some 922,some 923,some 924,some 925,some 926,some 927,some 928,some 929,some 930,some 931,some 932,some 933,some 934,some 935,some 936,some 937,some 938,some 939,some 940,some 601,some 599,some 600,none,none,none,none,none,none,none,none,none,none,none,none]
  | 42 => [some 941,some 942,some 943,some 944,some 945,some 946,some 947,some 948,some 949,some 950,some 951,some 952,some 953,some 954,some 955,some 956,some 957,some 958,some 959,some 960,some 961,some 962,some 963,some 964,some 965,some 602,some 599,some 600,some 601,none,none,none,none,none,none,none,none,none,none,none]
  | 43 => [some 966,some 967,some 968,some 969,some 970,some 971,some 972,some 973,some 974,some 975,some 976,some 977,some 978,some 979,some 980,some 981,some 982,some 983,some 984,some 985,some 986,some 987,some 988,some 989,some 990,some 991,some 604,some 599,some 600,some 601,some 602,none,none,none,none,none,none,none,none,none]
  | 44 => [some 992,some 993,some 994,some 995,some 996,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 681,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 45 => [some 997,some 998,some 999,some 1000,some 1001,some 580,some 579,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 682,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 46 => [some 1002,some 1003,some 1004,some 1005,some 1006,some 581,some 579,some 580,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 683,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 47 => [some 1007,some 1008,some 1009,some 1010,some 1011,some 582,some 579,some 580,some 581,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 684,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 48 => [some 1012,some 1013,some 1014,some 1015,some 1016,some 583,some 579,some 580,some 581,some 582,some 584,some 585,some 586,some 587,some 588,some 589,some 685,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 686,some 687,some 688,some 689,some 690,some 691]
  | 49 => [some 1017,some 1018,some 1019,some 1020,some 1021,some 584,some 579,some 580,some 581,some 582,some 583,some 585,some 586,some 587,some 588,some 589,some 686,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 687,some 688,some 689,some 690,some 691]
  | 50 => [some 1022,some 1023,some 1024,some 1025,some 1026,some 585,some 579,some 580,some 581,some 582,some 583,some 584,some 586,some 587,some 588,some 589,some 687,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 688,some 689,some 690,some 691]
  | 51 => [some 1027,some 1028,some 1029,some 1030,some 1031,some 586,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 587,some 588,some 589,some 688,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 689,some 690,some 691]
  | 52 => [some 1032,some 1033,some 1034,some 1035,some 1036,some 587,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 588,some 589,some 689,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 690,some 691]
  | 53 => [some 1037,some 1038,some 1039,some 1040,some 1041,some 588,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 589,some 690,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 691]
  | 54 => [some 1042,some 1043,some 1044,some 1045,some 1046,some 589,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 691,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690]
  | 55 => [some 1047,some 1048,some 1049,some 1050,some 1051,some 1052,some 1053,some 1054,some 1055,some 1056,some 1057,some 603,some 599,some 600,some 601,some 602,some 673,some 668,some 669,some 670,some 671,some 672,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 56 => [some 1058,some 1059,some 1060,some 1061,some 1062,some 1063,some 1064,some 1065,some 1066,some 1067,some 1068,some 1069,some 1070,some 1071,some 1072,some 566,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 57 => [some 1073,some 1074,some 1075,some 1076,some 1077,some 1078,some 1079,some 1080,some 1081,some 1082,some 1083,some 1084,some 1085,some 1086,some 1087,some 567,some 669,some 668,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 58 => [some 1088,some 1089,some 1090,some 1091,some 1092,some 1093,some 1094,some 1095,some 1096,some 1097,some 1098,some 1099,some 1100,some 1101,some 1102,some 568,some 670,some 668,some 669,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 59 => [some 1103,some 1104,some 1105,some 1106,some 1107,some 1108,some 1109,some 1110,some 1111,some 1112,some 1113,some 1114,some 1115,some 1116,some 1117,some 569,some 671,some 668,some 669,some 670,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | 60 => [some 1118,some 1119,some 1120,some 1121,some 1122,some 1123,some 1124,some 1125,some 1126,some 1127,some 1128,some 1129,some 1130,some 1131,some 1132,some 570,some 672,some 668,some 669,some 670,some 671,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691]
  | _ => []

def thirdLabels (i : Fin 61) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629]
  | 1 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630]
  | 2 => [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631]
  | 3 => [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632]
  | 4 => [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633]
  | 5 => [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634]
  | 6 => [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635]
  | 7 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636,636]
  | 8 => [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637,637]
  | 9 => [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638,638]
  | 10 => [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639]
  | 11 => [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640]
  | 12 => [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641]
  | 13 => [208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653]
  | 14 => [224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654]
  | 15 => [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655]
  | 16 => [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656]
  | 17 => [272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657]
  | 18 => [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658]
  | 19 => [304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659]
  | 20 => [320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660]
  | 21 => [336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644]
  | 22 => [354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,645,645,645,645,645,645,645,645,645,645,645,645,645,645,645,591]
  | 23 => [378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,646,646,646,646,646,646,646,646,646,646,646,646,646,646,646,592]
  | 24 => [402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,647,647,647,647,647,647,647,647,647,647,647,647,647,647,647,593]
  | 25 => [426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,594]
  | 26 => [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,649,649,649,649,649,649,649,649,649,649,649,649,649,649,649,595]
  | 27 => [474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,650,650,650,650,650,650,650,650,650,650,650,650,650,650,650,596]
  | 28 => [498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,651,651,651,651,651,651,651,651,651,651,651,651,651,651,651,597]
  | 29 => [522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,598]
  | 30 => [546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,605,606,607,608,609,642,642,642,642,642,642,642,642,642,642,642,642,642,642,578]
  | 31 => [610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,818,819,820,821,822,823,643,643,643,643,643,643,643,643,643,643,643,643,643,643,590]
  | 32 => [824,825,826,827,828,829,661,661,661,661,661,661,661,661,661,571,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674,674]
  | 33 => [830,831,832,833,834,835,662,662,662,662,662,662,662,662,662,572,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675]
  | 34 => [836,837,838,839,840,841,663,663,663,663,663,663,663,663,663,573,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676]
  | 35 => [842,843,844,845,846,847,664,664,664,664,664,664,664,664,664,574,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677]
  | 36 => [848,849,850,851,852,853,665,665,665,665,665,665,665,665,665,575,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678]
  | 37 => [854,855,856,857,858,859,666,666,666,666,666,666,666,666,666,576,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679]
  | 38 => [860,861,862,863,864,865,667,667,667,667,667,667,667,667,667,577,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680]
  | 39 => [866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,599,599,599,599,599,599,599,599,599,599,599,599,599,599,599]
  | 40 => [891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,600,600,600,600,600,600,600,600,600,600,600,600,600,600,600]
  | 41 => [916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940,601,601,601,601,601,601,601,601,601,601,601,601,601,601,601]
  | 42 => [941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,602,602,602,602,602,602,602,602,602,602,602,602,602,602,602]
  | 43 => [966,967,968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991,604,604,604,604,604,604,604,604,604,604,604,604,604,604]
  | 44 => [992,993,994,995,996,579,579,579,579,579,579,579,579,579,579,579,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681]
  | 45 => [997,998,999,1000,1001,580,580,580,580,580,580,580,580,580,580,580,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682]
  | 46 => [1002,1003,1004,1005,1006,581,581,581,581,581,581,581,581,581,581,581,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683]
  | 47 => [1007,1008,1009,1010,1011,582,582,582,582,582,582,582,582,582,582,582,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684]
  | 48 => [1012,1013,1014,1015,1016,583,583,583,583,583,583,583,583,583,583,583,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685]
  | 49 => [1017,1018,1019,1020,1021,584,584,584,584,584,584,584,584,584,584,584,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686]
  | 50 => [1022,1023,1024,1025,1026,585,585,585,585,585,585,585,585,585,585,585,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687]
  | 51 => [1027,1028,1029,1030,1031,586,586,586,586,586,586,586,586,586,586,586,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688]
  | 52 => [1032,1033,1034,1035,1036,587,587,587,587,587,587,587,587,587,587,587,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689]
  | 53 => [1037,1038,1039,1040,1041,588,588,588,588,588,588,588,588,588,588,588,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690]
  | 54 => [1042,1043,1044,1045,1046,589,589,589,589,589,589,589,589,589,589,589,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691]
  | 55 => [1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,603,603,603,603,603,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673,673]
  | 56 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,566,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668]
  | 57 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,567,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669]
  | 58 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,568,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670,670]
  | 59 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,569,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671,671]
  | 60 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,570,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672,672]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,1257589881178799009421332545,2515179762357598018842665090,3772769643536397028263997635,5030359524715196037685330180,6287949405893995047106662725,7545539287072794056527995270,8803129168251593065949327815,10060719049430392075370660360,11318308930609191084791992905,12575898811787990094213325450,13833488692966789103634657995,15091078574145588113055990540,16348668455324387122477323085,17606258336503186131898655630,18863848217681985141319988175,20121438098860784150741320720,21379027980039583160162653265,22636617861218382169583985810,23894207742397181179005318355,25151797623575980188426650900,26409387504754779197847983445,27666977385933578207269315925,28924567267094076875347682710,28924567267112377216690648535,30182157148291176226111981015,31439747029451674894190347800,31439747029469975235533313625,32697336910648774244954646105,33954926791809272913033012890,33954926791827573254375978715,35212516673006372263797311195,36470106554166870931875677980,36470106554185171273218643805,37727696435363970282639976285,45253274012256502622088456094,27850882751432102355565406629,37727759684838725659136726551,38985286316542769292061308830,12555937067642294872387221471,18843968028055867096316109579,74177839971114077939903046736,62859532314792825534527442428,14376243,0,0,0,0,0,0,0,41500159050120778175320289280,44015645841239664988403406945,47788415409836164216131832100,49046005365973161367431969190,50303595245980738530903488999,50303595247151960376853301800,51561185128330759386274368040,52818770212184877385262733929,52818775009509558395695966890,54076364890688357404026514090,54076364890688357405117299435,59087074573491834366920411948,62879187030160079860505967599,66652258905151662021040614578,69167443464833945448363027829,70425033346012744527594622455,71682623227191543537015955064,74178153147655722821336411834,75455085841948355897553043195,287839480860625993977660] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 187 mass next (12 : Fin 18) :=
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
      (pivotBlock T ((markRows (b:=187) (thirdHead roster next noFixed 12)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 12))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R12


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R12
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 61) : (rawLabels s).length=40 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (12 : Fin 18) 1133)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 61) (j : Fin 40) : Option (Fin 1133) :=
  rawBands.tag (12 : Fin 18) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 103 mass)
    (x : RawVar 1133 103 → ℂ) (z : ListOf 1133 187) (hx : ChartsAt roster next F x)
    (s : Fin 61) (j : Fin 40) {m : Fin 1133} (hm : rawTag s j=some m) :
    box (axis (12 : Fin 18)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (12 : Fin 18) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R12


namespace RectangularH3.SmallWide.Split186.Pilot18_103_187_R12

def spec (i : Fin 13) : BankSpec :=
  match i.val with
  | 0 => ⟨629,692,755,24,[24],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223],[]⟩
  | 1 => ⟨629,692,755,24,[25,24],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239],[]⟩
  | 2 => ⟨629,692,755,24,[26,24,25],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255],[]⟩
  | 3 => ⟨629,692,755,24,[27,24,25,26],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271],[]⟩
  | 4 => ⟨629,692,755,24,[28,24,25,26,27],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287],[]⟩
  | 5 => ⟨629,692,755,24,[29,24,25,26,27,28],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303],[]⟩
  | 6 => ⟨629,692,755,24,[30,24,25,26,27,28,29],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319],[]⟩
  | 7 => ⟨629,692,755,24,[31,24,25,26,27,28,29,30],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335],[]⟩
  | 8 => ⟨566,629,755,24,[33],[9,10,11,12,13,14,15,16,17,18,19,20,21,22],[866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890],[]⟩
  | 9 => ⟨566,629,755,24,[34,33],[10,11,12,13,14,15,16,17,18,19,20,21,22],[891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915],[]⟩
  | 10 => ⟨566,629,755,24,[35,33,34],[11,12,13,14,15,16,17,18,19,20,21,22],[916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940],[]⟩
  | 11 => ⟨566,629,755,24,[36,33,34,35],[12,13,14,15,16,17,18,19,20,21,22],[941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965],[]⟩
  | 12 => ⟨566,629,755,24,[38,33,34,35,36],[14,15,16,17,18,19,20,21,22],[966,967,968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991],[]⟩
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
  | 8 => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
  | 9 => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
  | 10 => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
  | 11 => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
  | 12 => [26,27,28,29,30,31,32,33,34,35,36,37,38,39,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
  | _ => []

def rawRow (i : Fin 61) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA18B103C187.R12.rawLabels i

def donorMass (i : Fin 13) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def successorMass (i : Fin 13) : ℕ := (#[63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[i.val]!
def owner (i : Fin 13) : ℕ := (#[10,10,10,10,10,10,10,10,9,9,9,9,9] : Array ℕ)[i.val]!
def offset (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,6,7,9,10,11,12,14] : Array ℕ)[i.val]!
def seat (i : Fin 13) : ℕ := (#[13,14,15,16,17,18,19,20,39,40,41,42,43] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot18_103_187_R12



namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R12
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R12
noncomputable section

def unitSeat (i : Fin 48) : Fin 61 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] : Array (Fin 61))[i.val]!
def bankSeat (i : Fin 13) : Fin 61 := ⟨RectangularH3.SmallWide.Split186.Pilot18_103_187_R12.seat i % 61,Nat.mod_lt _ (by decide : 0 < 61)⟩
def maskedTailNat (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,6,7,9,10,11,12,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 61) : Fin 48 ⊕ Fin 13 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38,.inl 39,.inl 40,.inl 41,.inl 42,.inl 43,.inl 44,.inl 45,.inl 46,.inl 47] : Array (Fin 48 ⊕ Fin 13))[s.val]!

theorem seat_readback (s : Fin 61) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 48) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 1 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,630,629,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 2 => [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,631,629,630,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 3 => [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,632,629,630,631,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 4 => [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,633,629,630,631,632,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 5 => [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,634,629,630,631,632,633,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 6 => [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,635,629,630,631,632,633,634,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 7 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,636,629,630,631,632,633,634,635,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 8 => [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,637,629,630,631,632,633,634,635,636,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 9 => [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,638,629,630,631,632,633,634,635,636,637,639,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 10 => [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,639,629,630,631,632,633,634,635,636,637,638,640,641,642,643,644,645,646,647,648,649,650,651,652]
  | 11 => [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,640,629,630,631,632,633,634,635,636,637,638,639,641,642,643,644,645,646,647,648,649,650,651,652]
  | 12 => [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,641,629,630,631,632,633,634,635,636,637,638,639,640,642,643,644,645,646,647,648,649,650,651,652]
  | 13 => [336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,644,629,630,631,632,633,634,635,636,637,638,639,640,641,645,646,647,648,649,650,651,652]
  | 14 => [354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,645,629,630,631,632,633,634,635,636,637,638,639,640,641,644,591]
  | 15 => [378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,646,629,630,631,632,633,634,635,636,637,638,639,640,641,644,592]
  | 16 => [402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,647,629,630,631,632,633,634,635,636,637,638,639,640,641,644,593]
  | 17 => [426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,648,629,630,631,632,633,634,635,636,637,638,639,640,641,644,594]
  | 18 => [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,649,629,630,631,632,633,634,635,636,637,638,639,640,641,644,595]
  | 19 => [474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,650,629,630,631,632,633,634,635,636,637,638,639,640,641,644,596]
  | 20 => [498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,651,629,630,631,632,633,634,635,636,637,638,639,640,641,644,597]
  | 21 => [522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,652,629,630,631,632,633,634,635,636,637,638,639,640,641,644,598]
  | 22 => [546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,605,606,607,608,609,642,629,630,631,632,633,634,635,636,637,638,639,640,641,578]
  | 23 => [610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,818,819,820,821,822,823,643,629,630,631,632,633,634,635,636,637,638,639,640,641,590]
  | 24 => [824,825,826,827,828,829,661,653,654,655,656,657,658,659,660,571,674,668,669,670,671,672,673,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 25 => [830,831,832,833,834,835,662,653,654,655,656,657,658,659,660,572,675,668,669,670,671,672,673,674,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 26 => [836,837,838,839,840,841,663,653,654,655,656,657,658,659,660,573,676,668,669,670,671,672,673,674,675,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 27 => [842,843,844,845,846,847,664,653,654,655,656,657,658,659,660,574,677,668,669,670,671,672,673,674,675,676,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 28 => [848,849,850,851,852,853,665,653,654,655,656,657,658,659,660,575,678,668,669,670,671,672,673,674,675,676,677,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 29 => [854,855,856,857,858,859,666,653,654,655,656,657,658,659,660,576,679,668,669,670,671,672,673,674,675,676,677,678,680,681,682,683,684,685,686,687,688,689,690,691]
  | 30 => [860,861,862,863,864,865,667,653,654,655,656,657,658,659,660,577,680,668,669,670,671,672,673,674,675,676,677,678,679,681,682,683,684,685,686,687,688,689,690,691]
  | 31 => [992,993,994,995,996,579,580,581,582,583,584,585,586,587,588,589,681,668,669,670,671,672,673,674,675,676,677,678,679,680,682,683,684,685,686,687,688,689,690,691]
  | 32 => [997,998,999,1000,1001,580,579,581,582,583,584,585,586,587,588,589,682,668,669,670,671,672,673,674,675,676,677,678,679,680,681,683,684,685,686,687,688,689,690,691]
  | 33 => [1002,1003,1004,1005,1006,581,579,580,582,583,584,585,586,587,588,589,683,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,684,685,686,687,688,689,690,691]
  | 34 => [1007,1008,1009,1010,1011,582,579,580,581,583,584,585,586,587,588,589,684,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,685,686,687,688,689,690,691]
  | 35 => [1012,1013,1014,1015,1016,583,579,580,581,582,584,585,586,587,588,589,685,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,686,687,688,689,690,691]
  | 36 => [1017,1018,1019,1020,1021,584,579,580,581,582,583,585,586,587,588,589,686,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,687,688,689,690,691]
  | 37 => [1022,1023,1024,1025,1026,585,579,580,581,582,583,584,586,587,588,589,687,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,688,689,690,691]
  | 38 => [1027,1028,1029,1030,1031,586,579,580,581,582,583,584,585,587,588,589,688,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,689,690,691]
  | 39 => [1032,1033,1034,1035,1036,587,579,580,581,582,583,584,585,586,588,589,689,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,690,691]
  | 40 => [1037,1038,1039,1040,1041,588,579,580,581,582,583,584,585,586,587,589,690,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,691]
  | 41 => [1042,1043,1044,1045,1046,589,579,580,581,582,583,584,585,586,587,588,691,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690]
  | 42 => [1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,603,599,600,601,602,673,668,669,670,671,672,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 43 => [1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,566,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 44 => [1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,567,669,668,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 45 => [1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,568,670,668,669,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 46 => [1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,569,671,668,669,670,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | 47 => [1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,570,672,668,669,670,671,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691]
  | _ => []


abbrev frameR12 : MidFrames 103 mass := catalogFrames massFits massOverlap (12 : Fin 18)

private theorem unitOK (i : Fin 48) : UnitListOK 1133 (start 12) (mass 12) 40 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR12 : UnitBlock (I:=Fin 48) (b:=103) (lab roster (12 : Fin 18)) :=
  listedUnitBlock (lab roster 12) (label_readback 12) unitLabel unitOK

def donor (i : Fin 13) : Fin 18 :=
  ⟨owner i % 18,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 13) :
    CatalogBankOK (r:=1133) (b:=103) (M:=mass) (next:=next) (donor i) (12 : Fin 18) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 1133 103 (mass (donor i)) (mass (next (donor i))) 63
    (mass (donor i)-(103-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 13) : (spec i).receiverStart = start 12 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 13) : next (donor i) ≠ 12 := by
  fin_cases i <;> decide +kernel

def catalogBankR12 (i : Fin 13) : CatalogBank roster next frameR12 (12 : Fin 18) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 12) (label_readback 12) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR12 : CatalogMiddle roster next frameR12 (12 : Fin 18) (Fin 48) (Fin 13) (Fin 61) where
  unit := unitBlockR12
  bank := catalogBankR12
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

private theorem maskPaint (i : Fin 13) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 12 := by
  fin_cases i <;> decide +kernel

def maskR12 (i : Fin 13) : CatalogMaskTrace (middleR12.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 13) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 61) (i : Fin 13) (h : middleR12.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R12


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R12
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot18_103_187_R12
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 48) (j : Fin 40) :
    some (unitBlockR12.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 40, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 13) (j : Fin 40) :
    ((catalogBankR12 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR12 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot18_103_187_R12.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 61) (j : Fin 40) :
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

theorem tagAgreeR12 (s : Fin 61) (j : Fin 40) : R12.rawTag s j = middleR12.tag s j :=
  rawBands.tag_eq_of_readback 12 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR12.tag middleTagValue s j

#print axioms tagAgreeR12
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R12


namespace RectangularH3.SmallWide.Paired186.InputA18B103C187.R12
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot18103187_receiver12 :
    Nonempty (PairedReceiptCertificate (b:=103) (c:=187) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (12 : Fin 18)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR12 tagAgreeR12 maskR12 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot18103187_receiver12
end RectangularH3.SmallWide.Paired186.InputA18B103C187.R12
