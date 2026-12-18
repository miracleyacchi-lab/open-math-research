import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R13
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 476]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 517,some 516,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 477]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 518,some 516,some 517,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 478]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 519,some 516,some 517,some 518,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 479]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 520,some 516,some 517,some 518,some 519,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 480]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 521,some 516,some 517,some 518,some 519,some 520,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 481]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 522,some 516,some 517,some 518,some 519,some 520,some 521,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 482]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 523,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 498]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 524,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 499]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 525,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 500]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 526,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 501]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 527,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 502]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 528,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 529,some 530,some 531,some 532,some 533,some 534,some 503]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 529,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 530,some 531,some 532,some 533,some 534,some 504]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 545,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 505]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 546,some 545,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 506]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 547,some 545,some 546,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 548,some 545,some 546,some 547,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 549,some 545,some 546,some 547,some 548,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 550,some 545,some 546,some 547,some 548,some 549,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 551,some 545,some 546,some 547,some 548,some 549,some 550,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 552,some 545,some 546,some 547,some 548,some 549,some 550,some 551,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 554,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,none,none,none,none,none,none,none,none,none,some 475]
  | 23 => [some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 530,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 490,some 483,some 484,some 485,some 486]
  | 24 => [some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 531,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 491,some 483,some 484,some 485,some 486]
  | 25 => [some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 532,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 492,some 483,some 484,some 485,some 486]
  | 26 => [some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 533,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 493,some 483,some 484,some 485,some 486]
  | 27 => [some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 534,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 494,some 483,some 484,some 485,some 486]
  | 28 => [some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 535,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 495,some 483,some 484,some 485,some 486]
  | 29 => [some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 536,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 496,some 483,some 484,some 485,some 486]
  | 30 => [some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 537,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 497,some 483,some 484,some 485,some 486]
  | 31 => [some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 538,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 510,some 507,some 508,some 509]
  | 32 => [some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 539,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 469]
  | 33 => [some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 540,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 470]
  | 34 => [some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 541,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 471]
  | 35 => [some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 542,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 472]
  | 36 => [some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 543,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 473]
  | 37 => [some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 544,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 474]
  | 38 => [some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 555,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 515,some 507,some 508,some 509,some 511,some 512,some 513,some 514,none]
  | 39 => [some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 556,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 483,some 484,some 485,some 486,some 487]
  | 40 => [some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 557,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 484,some 483,some 485,some 486,some 487]
  | 41 => [some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 558,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 485,some 483,some 484,some 486,some 487]
  | 42 => [some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 559,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 486,some 483,some 484,some 485,some 487]
  | 43 => [some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 560,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 487,some 483,some 484,some 485,some 486]
  | 44 => [some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 561,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 488,some 483,some 484,some 485,some 486]
  | 45 => [some 468,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 562,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 489,some 483,some 484,some 485,some 486]
  | 46 => [some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 553,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 514,some 507,some 508,some 509,some 511,some 512,some 513,none,none]
  | 47 => [some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 507,none,none,none,none,none,none,none,none,none]
  | 48 => [some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 508,some 507,none,none,none,none,none,none,none,none]
  | 49 => [some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 509,some 507,some 508,none,none,none,none,none,none,none]
  | 50 => [some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 511,some 507,some 508,some 509,none,none,none,none,none]
  | 51 => [some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 512,some 507,some 508,some 509,some 511,none,none,none,none]
  | 52 => [some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 513,some 507,some 508,some 509,some 511,some 512,none,none,none]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,516,516,516,516,516,516,516,516,516,516,516,516,516,516,516,516,516,516,516,476]
  | 1 => [9,10,11,12,13,14,15,16,17,517,517,517,517,517,517,517,517,517,517,517,517,517,517,517,517,517,517,517,477]
  | 2 => [18,19,20,21,22,23,24,25,26,518,518,518,518,518,518,518,518,518,518,518,518,518,518,518,518,518,518,518,478]
  | 3 => [27,28,29,30,31,32,33,34,35,519,519,519,519,519,519,519,519,519,519,519,519,519,519,519,519,519,519,519,479]
  | 4 => [36,37,38,39,40,41,42,43,44,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,520,480]
  | 5 => [45,46,47,48,49,50,51,52,53,521,521,521,521,521,521,521,521,521,521,521,521,521,521,521,521,521,521,521,481]
  | 6 => [54,55,56,57,58,59,60,61,62,522,522,522,522,522,522,522,522,522,522,522,522,522,522,522,522,522,522,522,482]
  | 7 => [63,64,65,66,67,68,69,70,71,523,523,523,523,523,523,523,523,523,523,523,523,523,523,523,523,523,523,523,498]
  | 8 => [72,73,74,75,76,77,78,79,80,524,524,524,524,524,524,524,524,524,524,524,524,524,524,524,524,524,524,524,499]
  | 9 => [81,82,83,84,85,86,87,88,89,525,525,525,525,525,525,525,525,525,525,525,525,525,525,525,525,525,525,525,500]
  | 10 => [90,91,92,93,94,95,96,97,98,526,526,526,526,526,526,526,526,526,526,526,526,526,526,526,526,526,526,526,501]
  | 11 => [99,100,101,102,103,104,105,106,107,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,527,502]
  | 12 => [108,109,110,111,112,113,114,115,116,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,528,503]
  | 13 => [117,118,119,120,121,122,123,124,125,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,529,504]
  | 14 => [126,127,128,129,130,131,132,133,134,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,505]
  | 15 => [135,136,137,138,139,140,141,142,143,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,546,506]
  | 16 => [144,145,146,147,148,149,150,151,152,153,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547,547]
  | 17 => [154,155,156,157,158,159,160,161,162,163,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548,548]
  | 18 => [164,165,166,167,168,169,170,171,172,173,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549,549]
  | 19 => [174,175,176,177,178,179,180,181,182,183,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550]
  | 20 => [184,185,186,187,188,189,190,191,192,193,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551,551]
  | 21 => [194,195,196,197,198,199,200,201,202,203,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552,552]
  | 22 => [204,205,206,207,208,209,210,211,212,213,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,554,475]
  | 23 => [214,215,216,217,218,219,220,221,222,530,530,530,530,530,530,530,530,530,530,530,530,530,530,530,490,490,490,490,490]
  | 24 => [223,224,225,226,227,228,229,230,231,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,491,491,491,491,491]
  | 25 => [232,233,234,235,236,237,238,239,240,532,532,532,532,532,532,532,532,532,532,532,532,532,532,532,492,492,492,492,492]
  | 26 => [241,242,243,244,245,246,247,248,249,533,533,533,533,533,533,533,533,533,533,533,533,533,533,533,493,493,493,493,493]
  | 27 => [250,251,252,253,254,255,256,257,258,534,534,534,534,534,534,534,534,534,534,534,534,534,534,534,494,494,494,494,494]
  | 28 => [259,260,261,262,263,264,265,266,267,535,535,535,535,535,535,535,535,535,535,535,535,535,535,535,495,495,495,495,495]
  | 29 => [268,269,270,271,272,273,274,275,276,536,536,536,536,536,536,536,536,536,536,536,536,536,536,536,496,496,496,496,496]
  | 30 => [277,278,279,280,281,282,283,284,285,537,537,537,537,537,537,537,537,537,537,537,537,537,537,537,497,497,497,497,497]
  | 31 => [286,287,288,289,290,291,292,293,294,295,538,538,538,538,538,538,538,538,538,538,538,538,538,538,538,510,510,510,510]
  | 32 => [296,297,298,299,300,301,302,303,304,305,306,307,308,539,539,539,539,539,539,539,539,539,539,539,539,539,539,539,469]
  | 33 => [309,310,311,312,313,314,315,316,317,318,319,320,321,540,540,540,540,540,540,540,540,540,540,540,540,540,540,540,470]
  | 34 => [322,323,324,325,326,327,328,329,330,331,332,333,334,541,541,541,541,541,541,541,541,541,541,541,541,541,541,541,471]
  | 35 => [335,336,337,338,339,340,341,342,343,344,345,346,347,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,472]
  | 36 => [348,349,350,351,352,353,354,355,356,357,358,359,360,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,473]
  | 37 => [361,362,363,364,365,366,367,368,369,370,371,372,373,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,474]
  | 38 => [374,375,376,377,378,379,380,381,382,383,555,555,555,555,555,555,555,555,555,555,515,515,515,515,515,515,515,515,515]
  | 39 => [384,385,386,387,388,389,390,391,392,393,394,395,396,397,556,556,556,556,556,556,556,556,556,556,483,483,483,483,483]
  | 40 => [398,399,400,401,402,403,404,405,406,407,408,409,410,411,557,557,557,557,557,557,557,557,557,557,484,484,484,484,484]
  | 41 => [412,413,414,415,416,417,418,419,420,421,422,423,424,425,558,558,558,558,558,558,558,558,558,558,485,485,485,485,485]
  | 42 => [426,427,428,429,430,431,432,433,434,435,436,437,438,439,559,559,559,559,559,559,559,559,559,559,486,486,486,486,486]
  | 43 => [440,441,442,443,444,445,446,447,448,449,450,451,452,453,560,560,560,560,560,560,560,560,560,560,487,487,487,487,487]
  | 44 => [454,455,456,457,458,459,460,461,462,463,464,465,466,467,561,561,561,561,561,561,561,561,561,561,488,488,488,488,488]
  | 45 => [468,657,658,659,660,661,662,663,664,665,666,667,668,669,562,562,562,562,562,562,562,562,562,562,489,489,489,489,489]
  | 46 => [670,671,672,673,674,675,676,677,678,679,680,553,553,553,553,553,553,553,553,553,514,514,514,514,514,514,514,514,514]
  | 47 => [681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,507,507,507,507,507,507,507,507,507,507]
  | 48 => [700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,508,508,508,508,508,508,508,508,508,508]
  | 49 => [719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,509,509,509,509,509,509,509,509,509,509]
  | 50 => [738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,511,511,511,511,511,511,511,511,511]
  | 51 => [758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,512,512,512,512,512,512,512,512,512]
  | 52 => [778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,513,513,513,513,513,513,513,513,513]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681985071509726094,21379027980021282818819687440,23893900713617596511278142545,25151797623575975720569877715,27666977310975380066481296660,30162507306397757490498987414,31439747029469970767676540440,33954926791809272913033012889,36470106479226973132430620379,38984979287763184624317355869,40242876197721563833625868255,41500466078900367310886930464,43995995999364546595224430689,45273235647478566198379952355,46530825603615277405755820324,47788415484794362356919851365,50303288218372375709126392295,51561185053372561245486615080,52818775009491258054353001065,54076364890688352937260526250,55333954771867156413447846635,3752809642168808579452291884,35192554929281584892313624900,62511668671216949489662195613,13813526948821093881273314611,45253273978291069116796203852,52798813248246181389647541157,187179,0,0,0,0,0,57848827505445169765654387520,59106724415403267499969145774,60364314221624154311435942895,61602254335867732727123086384,61621904177761151461645294705,62879494058939950471066627185,64137083940118749479397174450,65394673821279248148566326515,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (13 : Fin 17) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 53) : thirdData.check start 798 29 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 53) (j : Fin 29) : Fin 798 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 53) (j : Fin 29) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 53) : (thirdLabels i).length=29 := (thirdChecks i).1

theorem third (T : Fin 94 ⊕ Fin 53 ≃ Fin 147) :
    ∃ q : RawVar 798 147 → ℂ,
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 13)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 13))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R13


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R13
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (13 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (13 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (13 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (13 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R13


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R13

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨516,563,610,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[126,127,128,129,130,131,132,133,134,505],[]⟩
  | 1 => ⟨516,563,610,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[135,136,137,138,139,140,141,142,143,506],[]⟩
  | 2 => ⟨516,563,610,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,153],[]⟩
  | 3 => ⟨516,563,610,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[154,155,156,157,158,159,160,161,162,163],[]⟩
  | 4 => ⟨516,563,610,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[164,165,166,167,168,169,170,171,172,173],[]⟩
  | 5 => ⟨516,563,610,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[174,175,176,177,178,179,180,181,182,183],[]⟩
  | 6 => ⟨516,563,610,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[184,185,186,187,188,189,190,191,192,193],[]⟩
  | 7 => ⟨516,563,610,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[194,195,196,197,198,199,200,201,202,203],[]⟩
  | 8 => ⟨516,563,610,29,[38,29,30,31,32,33,34,35,36],[9,10,11,12,13,14,15,16,17],[204,205,206,207,208,209,210,211,212,213,475],[]⟩
  | 9 => ⟨469,516,610,29,[46,38,39,40,42,43,44,45],[17],[374,375,376,377,378,379,380,381,382,383],[39,29,30,31,32,33,34,35,36,38]⟩
  | 10 => ⟨469,516,610,29,[45,38,39,40,42,43,44],[16,17],[670,671,672,673,674,675,676,677,678,679,680],[37,29,30,31,32,33,34,35,36]⟩
  | 11 => ⟨469,516,610,29,[38],[9,10,11,12,13,14,15,16,17],[681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699],[]⟩
  | 12 => ⟨469,516,610,29,[39,38],[10,11,12,13,14,15,16,17],[700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718],[]⟩
  | 13 => ⟨469,516,610,29,[40,38,39],[11,12,13,14,15,16,17],[719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737],[]⟩
  | 14 => ⟨469,516,610,29,[42,38,39,40],[13,14,15,16,17],[738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757],[]⟩
  | 15 => ⟨469,516,610,29,[43,38,39,40,42],[14,15,16,17],[758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777],[]⟩
  | 16 => ⟨469,516,610,29,[44,38,39,40,42,43],[15,16,17],[778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 9 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 10 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 11 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 13 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 14 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 15 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 16 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R13.rawLabels i

def donorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[11,11,11,11,11,11,11,11,11,10,10,10,10,10,10,10,10] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,9,17,16,9,10,11,13,14,15] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[14,15,16,17,18,19,20,21,22,38,46,47,48,49,50,51,52] : Array ℕ)[i.val]!

def rawTag (i : Fin 17) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 17) : BankOK 798 76 (donorMass i) (successorMass i) 47
    (donorMass i-(76-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 17) : (receipt i).length=29 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 17) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 17) : (receipt i).all (fun j => j<29)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 17) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R13



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R13
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R13
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R13.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,9,17,16,9,10,11,13,14,15] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 9,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,476]
  | 1 => [9,10,11,12,13,14,15,16,17,517,516,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,477]
  | 2 => [18,19,20,21,22,23,24,25,26,518,516,517,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,478]
  | 3 => [27,28,29,30,31,32,33,34,35,519,516,517,518,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,479]
  | 4 => [36,37,38,39,40,41,42,43,44,520,516,517,518,519,521,522,523,524,525,526,527,528,529,530,531,532,533,534,480]
  | 5 => [45,46,47,48,49,50,51,52,53,521,516,517,518,519,520,522,523,524,525,526,527,528,529,530,531,532,533,534,481]
  | 6 => [54,55,56,57,58,59,60,61,62,522,516,517,518,519,520,521,523,524,525,526,527,528,529,530,531,532,533,534,482]
  | 7 => [63,64,65,66,67,68,69,70,71,523,516,517,518,519,520,521,522,524,525,526,527,528,529,530,531,532,533,534,498]
  | 8 => [72,73,74,75,76,77,78,79,80,524,516,517,518,519,520,521,522,523,525,526,527,528,529,530,531,532,533,534,499]
  | 9 => [81,82,83,84,85,86,87,88,89,525,516,517,518,519,520,521,522,523,524,526,527,528,529,530,531,532,533,534,500]
  | 10 => [90,91,92,93,94,95,96,97,98,526,516,517,518,519,520,521,522,523,524,525,527,528,529,530,531,532,533,534,501]
  | 11 => [99,100,101,102,103,104,105,106,107,527,516,517,518,519,520,521,522,523,524,525,526,528,529,530,531,532,533,534,502]
  | 12 => [108,109,110,111,112,113,114,115,116,528,516,517,518,519,520,521,522,523,524,525,526,527,529,530,531,532,533,534,503]
  | 13 => [117,118,119,120,121,122,123,124,125,529,516,517,518,519,520,521,522,523,524,525,526,527,528,530,531,532,533,534,504]
  | 14 => [214,215,216,217,218,219,220,221,222,530,516,517,518,519,520,521,522,523,524,525,526,527,528,529,490,483,484,485,486]
  | 15 => [223,224,225,226,227,228,229,230,231,531,516,517,518,519,520,521,522,523,524,525,526,527,528,529,491,483,484,485,486]
  | 16 => [232,233,234,235,236,237,238,239,240,532,516,517,518,519,520,521,522,523,524,525,526,527,528,529,492,483,484,485,486]
  | 17 => [241,242,243,244,245,246,247,248,249,533,516,517,518,519,520,521,522,523,524,525,526,527,528,529,493,483,484,485,486]
  | 18 => [250,251,252,253,254,255,256,257,258,534,516,517,518,519,520,521,522,523,524,525,526,527,528,529,494,483,484,485,486]
  | 19 => [259,260,261,262,263,264,265,266,267,535,516,517,518,519,520,521,522,523,524,525,526,527,528,529,495,483,484,485,486]
  | 20 => [268,269,270,271,272,273,274,275,276,536,516,517,518,519,520,521,522,523,524,525,526,527,528,529,496,483,484,485,486]
  | 21 => [277,278,279,280,281,282,283,284,285,537,516,517,518,519,520,521,522,523,524,525,526,527,528,529,497,483,484,485,486]
  | 22 => [286,287,288,289,290,291,292,293,294,295,538,516,517,518,519,520,521,522,523,524,525,526,527,528,529,510,507,508,509]
  | 23 => [296,297,298,299,300,301,302,303,304,305,306,307,308,539,516,517,518,519,520,521,522,523,524,525,526,527,528,529,469]
  | 24 => [309,310,311,312,313,314,315,316,317,318,319,320,321,540,516,517,518,519,520,521,522,523,524,525,526,527,528,529,470]
  | 25 => [322,323,324,325,326,327,328,329,330,331,332,333,334,541,516,517,518,519,520,521,522,523,524,525,526,527,528,529,471]
  | 26 => [335,336,337,338,339,340,341,342,343,344,345,346,347,542,516,517,518,519,520,521,522,523,524,525,526,527,528,529,472]
  | 27 => [348,349,350,351,352,353,354,355,356,357,358,359,360,543,516,517,518,519,520,521,522,523,524,525,526,527,528,529,473]
  | 28 => [361,362,363,364,365,366,367,368,369,370,371,372,373,544,516,517,518,519,520,521,522,523,524,525,526,527,528,529,474]
  | 29 => [384,385,386,387,388,389,390,391,392,393,394,395,396,397,556,545,546,547,548,549,550,551,552,554,483,484,485,486,487]
  | 30 => [398,399,400,401,402,403,404,405,406,407,408,409,410,411,557,545,546,547,548,549,550,551,552,554,484,483,485,486,487]
  | 31 => [412,413,414,415,416,417,418,419,420,421,422,423,424,425,558,545,546,547,548,549,550,551,552,554,485,483,484,486,487]
  | 32 => [426,427,428,429,430,431,432,433,434,435,436,437,438,439,559,545,546,547,548,549,550,551,552,554,486,483,484,485,487]
  | 33 => [440,441,442,443,444,445,446,447,448,449,450,451,452,453,560,545,546,547,548,549,550,551,552,554,487,483,484,485,486]
  | 34 => [454,455,456,457,458,459,460,461,462,463,464,465,466,467,561,545,546,547,548,549,550,551,552,554,488,483,484,485,486]
  | 35 => [468,657,658,659,660,661,662,663,664,665,666,667,668,669,562,545,546,547,548,549,550,551,552,554,489,483,484,485,486]
  | _ => []


abbrev frameR13 : MidFrames 76 mass := catalogFrames massFits massOverlap (13 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 13) (mass 13) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR13 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (13 : Fin 17)) :=
  listedUnitBlock (lab roster 13) (label_readback 13) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (13 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 13 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 13 := by
  fin_cases i <;> decide +kernel

def catalogBankR13 (i : Fin 17) : CatalogBank roster next frameR13 (13 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 13) (label_readback 13) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR13 : CatalogMiddle roster next frameR13 (13 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR13
  bank := catalogBankR13
  decode := middleDecode

private theorem bankCutoff (i : Fin 17) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 17) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 17) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 17) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 17) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 13 := by
  fin_cases i <;> decide +kernel

def maskR13 (i : Fin 17) : CatalogMaskTrace (middleR13.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR13.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R13


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R13
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R13
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 36) (j : Fin 29) :
    some (unitBlockR13.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 17) (j : Fin 29) :
    ((catalogBankR13 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR13 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R13.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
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

theorem tagAgreeR13 (s : Fin 53) (j : Fin 29) : R13.rawTag s j = middleR13.tag s j :=
  rawBands.tag_eq_of_readback 13 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR13.tag middleTagValue s j

#print axioms tagAgreeR13
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R13


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R13
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver13 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (13 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR13 tagAgreeR13 maskR13 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver13
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R13
