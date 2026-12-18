import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R9
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 287]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 329,some 328,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 288]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 330,some 328,some 329,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 289]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 331,some 328,some 329,some 330,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 290]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 332,some 328,some 329,some 330,some 331,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 291]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 333,some 328,some 329,some 330,some 331,some 332,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 292]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 334,some 328,some 329,some 330,some 331,some 332,some 333,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 293]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 335,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 294]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 336,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 295]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 337,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 296]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 338,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 310]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 339,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 311]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 340,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 341,some 342,some 343,some 344,some 345,some 346,some 312]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 341,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 342,some 343,some 344,some 345,some 346,some 313]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 342,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 343,some 344,some 345,some 346,some 314]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 357,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 315]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 358,some 357,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 316]
  | 17 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 359,some 357,some 358,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 317]
  | 18 => [some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 360,some 357,some 358,some 359,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 318]
  | 19 => [some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 361,some 357,some 358,some 359,some 360,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 319]
  | 20 => [some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 362,some 357,some 358,some 359,some 360,some 361,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 363,some 357,some 358,some 359,some 360,some 361,some 362,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 364,some 357,some 358,some 359,some 360,some 361,some 362,some 363,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 365,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 366,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,none,none,none,none,none,none,none,none,none]
  | 25 => [some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 367,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,none,none,none,none,none,none,none,none]
  | 26 => [some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 343,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 302,some 297]
  | 27 => [some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 344,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 303,some 297]
  | 28 => [some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 345,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 304,some 297]
  | 29 => [some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 469,some 470,some 471,some 346,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 305,some 297]
  | 30 => [some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 347,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 306,some 297]
  | 31 => [some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 348,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 307,some 297]
  | 32 => [some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 349,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 308,some 297]
  | 33 => [some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 350,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 309,some 297]
  | 34 => [some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 351,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 281]
  | 35 => [some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 352,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 282]
  | 36 => [some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 353,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 283]
  | 37 => [some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 354,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 284]
  | 38 => [some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 355,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 285]
  | 39 => [some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 356,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 286]
  | 40 => [some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 368,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 326,some 320,some 321,some 322,some 323,some 324,some 325,none,none]
  | 41 => [some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 369,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 327,some 320,some 321,some 322,some 323,some 324,some 325,some 326,none]
  | 42 => [some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 370,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 297,some 298,some 299]
  | 43 => [some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 371,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 298,some 297]
  | 44 => [some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 372,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 299,some 297]
  | 45 => [some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 373,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 300,some 297]
  | 46 => [some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 374,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 301,some 297]
  | 47 => [some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 320,none,none,none,none,none,none,none,none]
  | 48 => [some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 321,some 320,none,none,none,none,none,none,none]
  | 49 => [some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 322,some 320,some 321,none,none,none,none,none,none]
  | 50 => [some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 323,some 320,some 321,some 322,none,none,none,none,none]
  | 51 => [some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 324,some 320,some 321,some 322,some 323,none,none,none,none]
  | 52 => [some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 325,some 320,some 321,some 322,some 323,some 324,none,none,none]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,287]
  | 1 => [9,10,11,12,13,14,15,16,17,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,288]
  | 2 => [18,19,20,21,22,23,24,25,26,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,289]
  | 3 => [27,28,29,30,31,32,33,34,35,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,290]
  | 4 => [36,37,38,39,40,41,42,43,44,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,291]
  | 5 => [45,46,47,48,49,50,51,52,53,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,292]
  | 6 => [54,55,56,57,58,59,60,61,62,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,293]
  | 7 => [63,64,65,66,67,68,69,70,71,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,294]
  | 8 => [72,73,74,75,76,77,78,79,80,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,295]
  | 9 => [81,82,83,84,85,86,87,88,89,337,337,337,337,337,337,337,337,337,337,337,337,337,337,337,337,337,337,337,296]
  | 10 => [90,91,92,93,94,95,96,97,98,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,338,310]
  | 11 => [99,100,101,102,103,104,105,106,107,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,339,311]
  | 12 => [108,109,110,111,112,113,114,115,116,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,340,312]
  | 13 => [117,118,119,120,121,122,123,124,125,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,341,313]
  | 14 => [126,127,128,129,130,131,132,133,134,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,342,314]
  | 15 => [135,136,137,138,139,140,141,142,143,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,357,315]
  | 16 => [144,145,146,147,148,149,150,151,152,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,316]
  | 17 => [153,154,155,156,157,158,159,160,161,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,317]
  | 18 => [162,163,164,165,166,167,168,169,170,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,318]
  | 19 => [171,172,173,174,175,176,177,178,179,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,319]
  | 20 => [180,181,182,183,184,185,186,187,188,189,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362]
  | 21 => [190,191,192,193,194,195,196,197,198,199,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363]
  | 22 => [200,201,202,203,204,205,206,207,208,209,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364]
  | 23 => [210,211,212,213,214,215,216,217,218,219,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365]
  | 24 => [220,221,222,223,224,225,226,227,228,229,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366]
  | 25 => [230,231,232,233,234,235,236,237,238,239,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367]
  | 26 => [240,241,242,243,244,245,246,247,248,249,250,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,302,302]
  | 27 => [251,252,253,254,255,256,257,258,259,260,261,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,344,303,303]
  | 28 => [262,263,264,265,266,267,268,269,270,271,272,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,345,304,304]
  | 29 => [273,274,275,276,277,278,279,280,469,470,471,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,305,305]
  | 30 => [472,473,474,475,476,477,478,479,480,481,482,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,306,306]
  | 31 => [483,484,485,486,487,488,489,490,491,492,493,348,348,348,348,348,348,348,348,348,348,348,348,348,348,348,348,307,307]
  | 32 => [494,495,496,497,498,499,500,501,502,503,504,349,349,349,349,349,349,349,349,349,349,349,349,349,349,349,349,308,308]
  | 33 => [505,506,507,508,509,510,511,512,513,514,515,350,350,350,350,350,350,350,350,350,350,350,350,350,350,350,350,309,309]
  | 34 => [516,517,518,519,520,521,522,523,524,525,526,527,351,351,351,351,351,351,351,351,351,351,351,351,351,351,351,351,281]
  | 35 => [528,529,530,531,532,533,534,535,536,537,538,539,352,352,352,352,352,352,352,352,352,352,352,352,352,352,352,352,282]
  | 36 => [540,541,542,543,544,545,546,547,548,549,550,551,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,353,283]
  | 37 => [552,553,554,555,556,557,558,559,560,561,562,563,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,354,284]
  | 38 => [564,565,566,567,568,569,570,571,572,573,574,575,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,355,285]
  | 39 => [576,577,578,579,580,581,582,583,584,585,586,587,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,356,286]
  | 40 => [588,589,590,591,592,593,594,595,368,368,368,368,368,368,368,368,368,368,368,368,326,326,326,326,326,326,326,326,326]
  | 41 => [596,597,598,599,600,601,602,603,369,369,369,369,369,369,369,369,369,369,369,369,327,327,327,327,327,327,327,327,327]
  | 42 => [604,605,606,607,608,609,610,611,612,613,614,615,616,617,370,370,370,370,370,370,370,370,370,370,370,370,297,297,297]
  | 43 => [618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,371,371,371,371,371,371,371,371,371,371,371,371,298,298]
  | 44 => [633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,372,372,372,372,372,372,372,372,372,372,372,372,299,299]
  | 45 => [648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,373,373,373,373,373,373,373,373,373,373,373,373,300,300]
  | 46 => [663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,374,374,374,374,374,374,374,374,374,374,374,374,301,301]
  | 47 => [678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,320,320,320,320,320,320,320,320,320]
  | 48 => [698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,321,321,321,321,321,321,321,321,321]
  | 49 => [718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,322,322,322,322,322,322,322,322,322]
  | 50 => [738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,323,323,323,323,323,323,323,323,323]
  | 51 => [758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,324,324,324,324,324,324,324,324,324]
  | 52 => [778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,325,325,325,325,325,325,325,325,325]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681985071509726094,21379027980039297217329169424,23894207741225959333055505489,26409080475975194530120807635,27666977385933573739412542805,30182157073332978085323961750,31439747029469975234442528280,33954926790656351408426165914,35212516673006372262706525915,766031931589914925957764956,33941412652044005883597828225,23874245998251485982812399452,8783167424106085507742243887,42738094215933470330040656456,31419785285324280013587634467,3210163956328,0,0,0,0,0,37727696435363965814288941056,40242569168941983633755727774,41500466078900081368070490144,42758055960079166320325040225,45273235647478566198379952355,46530825603615558880732530980,47788415484794362358010370405,50303595172193762236065282535,52818774934551360254907681320,54076364890670057063774333610,55333954771866870471705148139,56591544653045950956103191340,57849134534224754363571034989,59106724415403553441711844270,60364314296564052110880996335,61621597148981566793918385200,61621904177761151461645294705,62879494058939950471066627185,64137083940118749479397174450,65394673821279248148566326515,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (9 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 9)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 9))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R9


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R9
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (9 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (9 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (9 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (9 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R9


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R9

def spec (i : Fin 19) : BankSpec :=
  match i.val with
  | 0 => ⟨328,375,422,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[135,136,137,138,139,140,141,142,143,315],[]⟩
  | 1 => ⟨328,375,422,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,316],[]⟩
  | 2 => ⟨328,375,422,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[153,154,155,156,157,158,159,160,161,317],[]⟩
  | 3 => ⟨328,375,422,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[162,163,164,165,166,167,168,169,170,318],[]⟩
  | 4 => ⟨328,375,422,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[171,172,173,174,175,176,177,178,179,319],[]⟩
  | 5 => ⟨328,375,422,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[180,181,182,183,184,185,186,187,188,189],[]⟩
  | 6 => ⟨328,375,422,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[190,191,192,193,194,195,196,197,198,199],[]⟩
  | 7 => ⟨328,375,422,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[200,201,202,203,204,205,206,207,208,209],[]⟩
  | 8 => ⟨328,375,422,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[210,211,212,213,214,215,216,217,218,219],[]⟩
  | 9 => ⟨328,375,422,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16,17],[220,221,222,223,224,225,226,227,228,229],[]⟩
  | 10 => ⟨328,375,422,29,[39,29,30,31,32,33,34,35,36,37,38],[10,11,12,13,14,15,16,17],[230,231,232,233,234,235,236,237,238,239],[]⟩
  | 11 => ⟨281,328,422,29,[45,39,40,41,42,43,44],[16,17],[588,589,590,591,592,593,594,595],[40,29,30,31,32,33,34,35,36,37,38,39]⟩
  | 12 => ⟨281,328,422,29,[46,39,40,41,42,43,44,45],[17],[596,597,598,599,600,601,602,603],[41,29,30,31,32,33,34,35,36,37,38,39]⟩
  | 13 => ⟨281,328,422,29,[39],[10,11,12,13,14,15,16,17],[678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697],[]⟩
  | 14 => ⟨281,328,422,29,[40,39],[11,12,13,14,15,16,17],[698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717],[]⟩
  | 15 => ⟨281,328,422,29,[41,39,40],[12,13,14,15,16,17],[718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737],[]⟩
  | 16 => ⟨281,328,422,29,[42,39,40,41],[13,14,15,16,17],[738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757],[]⟩
  | 17 => ⟨281,328,422,29,[43,39,40,41,42],[14,15,16,17],[758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777],[]⟩
  | 18 => ⟨281,328,422,29,[44,39,40,41,42,43],[15,16,17],[778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 19) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 3 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 4 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 9 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 10 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 11 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 12 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 13 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 14 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 15 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 16 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 17 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 18 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R9.rawLabels i

def donorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 19) : ℕ := (#[7,7,7,7,7,7,7,7,7,7,7,6,6,6,6,6,6,6,6] : Array ℕ)[i.val]!
def offset (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,16,17,10,11,12,13,14,15] : Array ℕ)[i.val]!
def seat (i : Fin 19) : ℕ := (#[15,16,17,18,19,20,21,22,23,24,25,40,41,47,48,49,50,51,52] : Array ℕ)[i.val]!

def rawTag (i : Fin 19) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 19) : BankOK 798 76 (donorMass i) (successorMass i) 47
    (donorMass i-(76-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 19) : (receipt i).length=29 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 19) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 19) : (receipt i).all (fun j => j<29)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 19) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R9



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R9
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R9
noncomputable section

def unitSeat (i : Fin 34) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,26,27,28,29,30,31,32,33,34,35,36,37,38,39,42,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 19) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R9.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,16,17,10,11,12,13,14,15] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 34 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 11,.inr 12,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 34 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,287]
  | 1 => [9,10,11,12,13,14,15,16,17,329,328,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,288]
  | 2 => [18,19,20,21,22,23,24,25,26,330,328,329,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,289]
  | 3 => [27,28,29,30,31,32,33,34,35,331,328,329,330,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,290]
  | 4 => [36,37,38,39,40,41,42,43,44,332,328,329,330,331,333,334,335,336,337,338,339,340,341,342,343,344,345,346,291]
  | 5 => [45,46,47,48,49,50,51,52,53,333,328,329,330,331,332,334,335,336,337,338,339,340,341,342,343,344,345,346,292]
  | 6 => [54,55,56,57,58,59,60,61,62,334,328,329,330,331,332,333,335,336,337,338,339,340,341,342,343,344,345,346,293]
  | 7 => [63,64,65,66,67,68,69,70,71,335,328,329,330,331,332,333,334,336,337,338,339,340,341,342,343,344,345,346,294]
  | 8 => [72,73,74,75,76,77,78,79,80,336,328,329,330,331,332,333,334,335,337,338,339,340,341,342,343,344,345,346,295]
  | 9 => [81,82,83,84,85,86,87,88,89,337,328,329,330,331,332,333,334,335,336,338,339,340,341,342,343,344,345,346,296]
  | 10 => [90,91,92,93,94,95,96,97,98,338,328,329,330,331,332,333,334,335,336,337,339,340,341,342,343,344,345,346,310]
  | 11 => [99,100,101,102,103,104,105,106,107,339,328,329,330,331,332,333,334,335,336,337,338,340,341,342,343,344,345,346,311]
  | 12 => [108,109,110,111,112,113,114,115,116,340,328,329,330,331,332,333,334,335,336,337,338,339,341,342,343,344,345,346,312]
  | 13 => [117,118,119,120,121,122,123,124,125,341,328,329,330,331,332,333,334,335,336,337,338,339,340,342,343,344,345,346,313]
  | 14 => [126,127,128,129,130,131,132,133,134,342,328,329,330,331,332,333,334,335,336,337,338,339,340,341,343,344,345,346,314]
  | 15 => [240,241,242,243,244,245,246,247,248,249,250,343,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,302,297]
  | 16 => [251,252,253,254,255,256,257,258,259,260,261,344,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,303,297]
  | 17 => [262,263,264,265,266,267,268,269,270,271,272,345,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,304,297]
  | 18 => [273,274,275,276,277,278,279,280,469,470,471,346,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,305,297]
  | 19 => [472,473,474,475,476,477,478,479,480,481,482,347,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,306,297]
  | 20 => [483,484,485,486,487,488,489,490,491,492,493,348,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,307,297]
  | 21 => [494,495,496,497,498,499,500,501,502,503,504,349,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,308,297]
  | 22 => [505,506,507,508,509,510,511,512,513,514,515,350,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,309,297]
  | 23 => [516,517,518,519,520,521,522,523,524,525,526,527,351,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,281]
  | 24 => [528,529,530,531,532,533,534,535,536,537,538,539,352,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,282]
  | 25 => [540,541,542,543,544,545,546,547,548,549,550,551,353,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,283]
  | 26 => [552,553,554,555,556,557,558,559,560,561,562,563,354,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,284]
  | 27 => [564,565,566,567,568,569,570,571,572,573,574,575,355,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,285]
  | 28 => [576,577,578,579,580,581,582,583,584,585,586,587,356,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,286]
  | 29 => [604,605,606,607,608,609,610,611,612,613,614,615,616,617,370,357,358,359,360,361,362,363,364,365,366,367,297,298,299]
  | 30 => [618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,371,357,358,359,360,361,362,363,364,365,366,367,298,297]
  | 31 => [633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,372,357,358,359,360,361,362,363,364,365,366,367,299,297]
  | 32 => [648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,373,357,358,359,360,361,362,363,364,365,366,367,300,297]
  | 33 => [663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,374,357,358,359,360,361,362,363,364,365,366,367,301,297]
  | _ => []


abbrev frameR9 : MidFrames 76 mass := catalogFrames massFits massOverlap (9 : Fin 17)

private theorem unitOK (i : Fin 34) : UnitListOK 798 (start 9) (mass 9) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR9 : UnitBlock (I:=Fin 34) (b:=76) (lab roster (9 : Fin 17)) :=
  listedUnitBlock (lab roster 9) (label_readback 9) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (9 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 9 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 9 := by
  fin_cases i <;> decide +kernel

def catalogBankR9 (i : Fin 19) : CatalogBank roster next frameR9 (9 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 9) (label_readback 9) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR9 : CatalogMiddle roster next frameR9 (9 : Fin 17) (Fin 34) (Fin 19) (Fin 53) where
  unit := unitBlockR9
  bank := catalogBankR9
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

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 9 := by
  fin_cases i <;> decide +kernel

def maskR9 (i : Fin 19) : CatalogMaskTrace (middleR9.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR9.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 19) (h : middleR9.decode s = .inr i)
    (k : Fin (middleR9.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR9.bank i).order (.inl (.inr k))).val]! =
      start (middleR9.bank i).donor + coreWidth (middleR9.bank i).donor
        + (maskR9 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR9.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR9.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR9
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R9


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R9
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R9
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 29) :
    some (unitBlockR9.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 19) (j : Fin 29) :
    ((catalogBankR9 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR9 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R9.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
    (middleR9.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR9,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR9,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR9 (s : Fin 53) (j : Fin 29) : R9.rawTag s j = middleR9.tag s j :=
  rawBands.tag_eq_of_readback 9 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR9.tag middleTagValue s j

#print axioms tagAgreeR9
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R9


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R9
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver9 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (9 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR9 tagAgreeR9 maskR9 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver9
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R9
