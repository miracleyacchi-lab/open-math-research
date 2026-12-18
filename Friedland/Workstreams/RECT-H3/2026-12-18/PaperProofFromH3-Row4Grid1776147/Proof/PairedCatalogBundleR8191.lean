import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R8
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 241]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 282,some 281,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 242]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 283,some 281,some 282,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 243]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 284,some 281,some 282,some 283,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 244]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 285,some 281,some 282,some 283,some 284,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 245]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 286,some 281,some 282,some 283,some 284,some 285,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 246]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 287,some 281,some 282,some 283,some 284,some 285,some 286,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 247]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 288,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 248]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 289,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 249]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 290,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 263]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 291,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 264]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 292,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 265]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 293,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 294,some 295,some 296,some 297,some 298,some 299,some 266]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 294,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 295,some 296,some 297,some 298,some 299,some 267]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 295,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 296,some 297,some 298,some 299,some 268]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 296,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 297,some 298,some 299,some 269]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 310,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 270]
  | 17 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 311,some 310,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 271]
  | 18 => [some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 312,some 310,some 311,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 272]
  | 19 => [some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 313,some 310,some 311,some 312,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 273]
  | 20 => [some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 314,some 310,some 311,some 312,some 313,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 315,some 310,some 311,some 312,some 313,some 314,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 316,some 310,some 311,some 312,some 313,some 314,some 315,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 317,some 310,some 311,some 312,some 313,some 314,some 315,some 316,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 318,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 230,some 231,some 232,some 233,some 422,some 423,some 424,some 425,some 426,some 427,some 319,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,none,none,none,none,none,none,none,none,none]
  | 26 => [some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 298,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 299,some 259,some 250,some 251]
  | 27 => [some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 299,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 260,some 250,some 251]
  | 28 => [some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 300,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 261,some 250,some 251]
  | 29 => [some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 301,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 262,some 250,some 251]
  | 30 => [some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 302,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 276,some 274,some 275]
  | 31 => [some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 303,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 234]
  | 32 => [some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 304,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 235]
  | 33 => [some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 305,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 236]
  | 34 => [some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 306,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 237]
  | 35 => [some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 307,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 238]
  | 36 => [some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 308,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 239]
  | 37 => [some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 309,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 298,some 240]
  | 38 => [some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 297,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 258,some 250,some 251]
  | 39 => [some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 320,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 250,some 251,some 252]
  | 40 => [some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 321,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 251,some 250,some 252]
  | 41 => [some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 322,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 252,some 250,some 251]
  | 42 => [some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 323,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 253,some 250,some 251]
  | 43 => [some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 324,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 254,some 250,some 251]
  | 44 => [some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 325,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 255,some 250,some 251]
  | 45 => [some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 326,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 256,some 250,some 251]
  | 46 => [some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 327,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 257,some 250,some 251]
  | 47 => [some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 274,none,none,none,none,none,none,none]
  | 48 => [some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 275,some 274,none,none,none,none,none,none]
  | 49 => [some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 277,some 274,some 275,none,none,none,none]
  | 50 => [some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 278,some 274,some 275,some 277,none,none,none]
  | 51 => [some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 279,some 274,some 275,some 277,some 278,none,none]
  | 52 => [some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 280,some 274,some 275,some 277,some 278,some 279]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,241]
  | 1 => [9,10,11,12,13,14,15,16,17,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,242]
  | 2 => [18,19,20,21,22,23,24,25,26,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,243]
  | 3 => [27,28,29,30,31,32,33,34,35,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,244]
  | 4 => [36,37,38,39,40,41,42,43,44,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,245]
  | 5 => [45,46,47,48,49,50,51,52,53,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,246]
  | 6 => [54,55,56,57,58,59,60,61,62,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287,247]
  | 7 => [63,64,65,66,67,68,69,70,71,288,288,288,288,288,288,288,288,288,288,288,288,288,288,288,288,288,288,288,248]
  | 8 => [72,73,74,75,76,77,78,79,80,289,289,289,289,289,289,289,289,289,289,289,289,289,289,289,289,289,289,289,249]
  | 9 => [81,82,83,84,85,86,87,88,89,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,263]
  | 10 => [90,91,92,93,94,95,96,97,98,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,264]
  | 11 => [99,100,101,102,103,104,105,106,107,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,265]
  | 12 => [108,109,110,111,112,113,114,115,116,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,293,266]
  | 13 => [117,118,119,120,121,122,123,124,125,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,294,267]
  | 14 => [126,127,128,129,130,131,132,133,134,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,295,268]
  | 15 => [135,136,137,138,139,140,141,142,143,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,296,269]
  | 16 => [144,145,146,147,148,149,150,151,152,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,310,270]
  | 17 => [153,154,155,156,157,158,159,160,161,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,311,271]
  | 18 => [162,163,164,165,166,167,168,169,170,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,312,272]
  | 19 => [171,172,173,174,175,176,177,178,179,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,313,273]
  | 20 => [180,181,182,183,184,185,186,187,188,189,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314,314]
  | 21 => [190,191,192,193,194,195,196,197,198,199,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315,315]
  | 22 => [200,201,202,203,204,205,206,207,208,209,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316,316]
  | 23 => [210,211,212,213,214,215,216,217,218,219,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317,317]
  | 24 => [220,221,222,223,224,225,226,227,228,229,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318,318]
  | 25 => [230,231,232,233,422,423,424,425,426,427,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319,319]
  | 26 => [428,429,430,431,432,433,434,435,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,298,259,259,259]
  | 27 => [436,437,438,439,440,441,442,443,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,299,260,260,260]
  | 28 => [444,445,446,447,448,449,450,451,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,300,261,261,261]
  | 29 => [452,453,454,455,456,457,458,459,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,301,262,262,262]
  | 30 => [460,461,462,463,464,465,466,467,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,302,276,276,276]
  | 31 => [468,469,470,471,472,473,474,475,476,477,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,303,234]
  | 32 => [478,479,480,481,482,483,484,485,486,487,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,304,235]
  | 33 => [488,489,490,491,492,493,494,495,496,497,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,236]
  | 34 => [498,499,500,501,502,503,504,505,506,507,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,306,237]
  | 35 => [508,509,510,511,512,513,514,515,516,517,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,307,238]
  | 36 => [518,519,520,521,522,523,524,525,526,527,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,239]
  | 37 => [528,529,530,531,532,533,534,535,536,537,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,309,240]
  | 38 => [538,539,540,541,542,543,544,545,546,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,297,258,258,258]
  | 39 => [547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,320,320,320,320,320,320,320,320,320,320,320,250,250,250]
  | 40 => [562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,321,321,321,321,321,321,321,321,321,321,321,251,251,251]
  | 41 => [577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,322,322,322,322,322,322,322,322,322,322,322,252,252,252]
  | 42 => [592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,323,323,323,323,323,323,323,323,323,323,323,253,253,253]
  | 43 => [607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,324,324,324,324,324,324,324,324,324,324,324,254,254,254]
  | 44 => [622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,325,325,325,325,325,325,325,325,325,325,325,255,255,255]
  | 45 => [637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,326,326,326,326,326,326,326,326,326,326,326,256,256,256]
  | 46 => [652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,327,327,327,327,327,327,327,327,327,327,327,257,257,257]
  | 47 => [667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,274,274,274,274,274,274,274,274]
  | 48 => [688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,275,275,275,275,275,275,275,275]
  | 49 => [709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,277,277,277,277,277,277,277]
  | 50 => [731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,278,278,278,278,278,278,278]
  | 51 => [753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,279,279,279,279,279,279,279]
  | 52 => [775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,280,280,280,280,280,280]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681985071509726094,21379027980039297217329169424,23894207741225959333055505489,26409080475975194530120807635,27666977385933573739412542805,30182157073332978085323961750,45253273978199857890599208472,55313993027172450951877890085,21359066235893889403806444461,7525577542942253804029146322,38965324572628687764811452935,31419785285324280037158824032,205450493205031,0,0,0,0,0,32697336835690576076896993280,35212516598048174123009025690,37727696360405772141851690780,40242569168941983633755465630,41500466078900362843047200800,44015645766299767188958619745,45273235722436764338077186275,47788415484776062016667670885,49046005365973161367431965094,50303595247151960376853301735,51561185128330759386274634344,54056715048794938670595091114,55333647743087571746811722475,56591539855721274413526731564,57849134459266556292593277805,59106724414232331596852816814,59106724415403553442802629615,60364314296582352452223962160,61621904177761151461628251184,62879494057768728625116814449,62879494058939950471066627250,64137083940118749480487959794,65394673821297548420099030259,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (8 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 8)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 8))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R8


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R8
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (8 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (8 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (8 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (8 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R8


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R8

def spec (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨281,328,375,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,270],[]⟩
  | 1 => ⟨281,328,375,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[153,154,155,156,157,158,159,160,161,271],[]⟩
  | 2 => ⟨281,328,375,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[162,163,164,165,166,167,168,169,170,272],[]⟩
  | 3 => ⟨281,328,375,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[171,172,173,174,175,176,177,178,179,273],[]⟩
  | 4 => ⟨281,328,375,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[180,181,182,183,184,185,186,187,188,189],[]⟩
  | 5 => ⟨281,328,375,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[190,191,192,193,194,195,196,197,198,199],[]⟩
  | 6 => ⟨281,328,375,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[200,201,202,203,204,205,206,207,208,209],[]⟩
  | 7 => ⟨281,328,375,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[210,211,212,213,214,215,216,217,218,219],[]⟩
  | 8 => ⟨281,328,375,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[220,221,222,223,224,225,226,227,228,229],[]⟩
  | 9 => ⟨281,328,375,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16,17],[230,231,232,233,422,423,424,425,426,427],[]⟩
  | 10 => ⟨234,281,375,29,[40],[11,12,13,14,15,16,17],[667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687],[]⟩
  | 11 => ⟨234,281,375,29,[41,40],[12,13,14,15,16,17],[688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708],[]⟩
  | 12 => ⟨234,281,375,29,[43,40,41],[14,15,16,17],[709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730],[]⟩
  | 13 => ⟨234,281,375,29,[44,40,41,43],[15,16,17],[731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752],[]⟩
  | 14 => ⟨234,281,375,29,[45,40,41,43,44],[16,17],[753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 3 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 9 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 10 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 11 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 12 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 13 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 14 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R8.rawLabels i

def donorMass (i : Fin 15) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 15) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 15) : ℕ := (#[6,6,6,6,6,6,6,6,6,6,5,5,5,5,5] : Array ℕ)[i.val]!
def offset (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,11,12,14,15,16] : Array ℕ)[i.val]!
def seat (i : Fin 15) : ℕ := (#[16,17,18,19,20,21,22,23,24,25,47,48,49,50,51] : Array ℕ)[i.val]!

def rawTag (i : Fin 15) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 15) : BankOK 798 76 (donorMass i) (successorMass i) 47
    (donorMass i-(76-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 15) : (receipt i).length=29 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 15) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 15) : (receipt i).all (fun j => j<29)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 15) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R8



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R8
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R8
noncomputable section

def unitSeat (i : Fin 38) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 15) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R8.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,11,12,14,15,16] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 38 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inl 36,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inl 37] : Array (Fin 38 ⊕ Fin 15))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 38) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,241]
  | 1 => [9,10,11,12,13,14,15,16,17,282,281,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,242]
  | 2 => [18,19,20,21,22,23,24,25,26,283,281,282,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,243]
  | 3 => [27,28,29,30,31,32,33,34,35,284,281,282,283,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,244]
  | 4 => [36,37,38,39,40,41,42,43,44,285,281,282,283,284,286,287,288,289,290,291,292,293,294,295,296,297,298,299,245]
  | 5 => [45,46,47,48,49,50,51,52,53,286,281,282,283,284,285,287,288,289,290,291,292,293,294,295,296,297,298,299,246]
  | 6 => [54,55,56,57,58,59,60,61,62,287,281,282,283,284,285,286,288,289,290,291,292,293,294,295,296,297,298,299,247]
  | 7 => [63,64,65,66,67,68,69,70,71,288,281,282,283,284,285,286,287,289,290,291,292,293,294,295,296,297,298,299,248]
  | 8 => [72,73,74,75,76,77,78,79,80,289,281,282,283,284,285,286,287,288,290,291,292,293,294,295,296,297,298,299,249]
  | 9 => [81,82,83,84,85,86,87,88,89,290,281,282,283,284,285,286,287,288,289,291,292,293,294,295,296,297,298,299,263]
  | 10 => [90,91,92,93,94,95,96,97,98,291,281,282,283,284,285,286,287,288,289,290,292,293,294,295,296,297,298,299,264]
  | 11 => [99,100,101,102,103,104,105,106,107,292,281,282,283,284,285,286,287,288,289,290,291,293,294,295,296,297,298,299,265]
  | 12 => [108,109,110,111,112,113,114,115,116,293,281,282,283,284,285,286,287,288,289,290,291,292,294,295,296,297,298,299,266]
  | 13 => [117,118,119,120,121,122,123,124,125,294,281,282,283,284,285,286,287,288,289,290,291,292,293,295,296,297,298,299,267]
  | 14 => [126,127,128,129,130,131,132,133,134,295,281,282,283,284,285,286,287,288,289,290,291,292,293,294,296,297,298,299,268]
  | 15 => [135,136,137,138,139,140,141,142,143,296,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,297,298,299,269]
  | 16 => [428,429,430,431,432,433,434,435,298,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,299,259,250,251]
  | 17 => [436,437,438,439,440,441,442,443,299,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,260,250,251]
  | 18 => [444,445,446,447,448,449,450,451,300,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,261,250,251]
  | 19 => [452,453,454,455,456,457,458,459,301,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,262,250,251]
  | 20 => [460,461,462,463,464,465,466,467,302,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,276,274,275]
  | 21 => [468,469,470,471,472,473,474,475,476,477,303,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,234]
  | 22 => [478,479,480,481,482,483,484,485,486,487,304,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,235]
  | 23 => [488,489,490,491,492,493,494,495,496,497,305,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,236]
  | 24 => [498,499,500,501,502,503,504,505,506,507,306,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,237]
  | 25 => [508,509,510,511,512,513,514,515,516,517,307,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,238]
  | 26 => [518,519,520,521,522,523,524,525,526,527,308,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,239]
  | 27 => [528,529,530,531,532,533,534,535,536,537,309,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,298,240]
  | 28 => [538,539,540,541,542,543,544,545,546,297,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,258,250,251]
  | 29 => [547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,320,310,311,312,313,314,315,316,317,318,319,250,251,252]
  | 30 => [562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,321,310,311,312,313,314,315,316,317,318,319,251,250,252]
  | 31 => [577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,322,310,311,312,313,314,315,316,317,318,319,252,250,251]
  | 32 => [592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,323,310,311,312,313,314,315,316,317,318,319,253,250,251]
  | 33 => [607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,324,310,311,312,313,314,315,316,317,318,319,254,250,251]
  | 34 => [622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,325,310,311,312,313,314,315,316,317,318,319,255,250,251]
  | 35 => [637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,326,310,311,312,313,314,315,316,317,318,319,256,250,251]
  | 36 => [652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,327,310,311,312,313,314,315,316,317,318,319,257,250,251]
  | 37 => [775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,280,274,275,277,278,279]
  | _ => []


abbrev frameR8 : MidFrames 76 mass := catalogFrames massFits massOverlap (8 : Fin 17)

private theorem unitOK (i : Fin 38) : UnitListOK 798 (start 8) (mass 8) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR8 : UnitBlock (I:=Fin 38) (b:=76) (lab roster (8 : Fin 17)) :=
  listedUnitBlock (lab roster 8) (label_readback 8) unitLabel unitOK

def donor (i : Fin 15) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 15) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (8 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 15) : (spec i).receiverStart = start 8 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 15) : next (donor i) ≠ 8 := by
  fin_cases i <;> decide +kernel

def catalogBankR8 (i : Fin 15) : CatalogBank roster next frameR8 (8 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 8) (label_readback 8) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR8 : CatalogMiddle roster next frameR8 (8 : Fin 17) (Fin 38) (Fin 15) (Fin 53) where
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

theorem mask_forward_eval (s : Fin 53) (i : Fin 15) (h : middleR8.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R8


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R8
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R8
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 38) (j : Fin 29) :
    some (unitBlockR8.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 15) (j : Fin 29) :
    ((catalogBankR8 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR8 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R8.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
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

theorem tagAgreeR8 (s : Fin 53) (j : Fin 29) : R8.rawTag s j = middleR8.tag s j :=
  rawBands.tag_eq_of_readback 8 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR8.tag middleTagValue s j

#print axioms tagAgreeR8
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R8


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R8
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver8 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (8 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR8 tagAgreeR8 maskR8 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver8
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R8
