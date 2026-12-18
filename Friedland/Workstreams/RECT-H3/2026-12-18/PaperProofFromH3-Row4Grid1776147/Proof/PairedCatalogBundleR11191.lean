import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 382]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 423,some 422,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 383]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 424,some 422,some 423,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 384]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 425,some 422,some 423,some 424,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 385]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 426,some 422,some 423,some 424,some 425,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 386]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 427,some 422,some 423,some 424,some 425,some 426,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 387]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 428,some 422,some 423,some 424,some 425,some 426,some 427,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 388]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 429,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 389]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 430,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 390]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 431,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 404]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 432,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 405]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 433,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 406]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 434,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 435,some 436,some 437,some 438,some 439,some 440,some 407]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 435,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 436,some 437,some 438,some 439,some 440,some 408]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 436,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 437,some 438,some 439,some 440,some 409]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 451,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 410]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 452,some 451,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 411]
  | 17 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 453,some 451,some 452,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 412]
  | 18 => [some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 454,some 451,some 452,some 453,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 455,some 451,some 452,some 453,some 454,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 456,some 451,some 452,some 453,some 454,some 455,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 457,some 451,some 452,some 453,some 454,some 455,some 456,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 458,some 451,some 452,some 453,some 454,some 455,some 456,some 457,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 459,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 437,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 397,some 391,some 392]
  | 25 => [some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 438,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 398,some 391,some 392]
  | 26 => [some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 439,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 399,some 391,some 392]
  | 27 => [some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 440,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 400,some 391,some 392]
  | 28 => [some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 441,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 401,some 391,some 392]
  | 29 => [some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 442,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 402,some 391,some 392]
  | 30 => [some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 443,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 403,some 391,some 392]
  | 31 => [some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 444,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 375]
  | 32 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 445,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 376]
  | 33 => [some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 446,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 377]
  | 34 => [some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 447,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 378]
  | 35 => [some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 448,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 379]
  | 36 => [some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 449,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 380]
  | 37 => [some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 563,some 450,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 381]
  | 38 => [some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 466,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,none,none,none,some 396,some 391,some 392]
  | 39 => [some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 468,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 466,none,some 395,some 391,some 392]
  | 40 => [some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 467,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 466,some 394,some 391,some 392]
  | 41 => [some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 460,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 419,some 413,some 414,some 415,some 416,some 417,some 418,none,none,none]
  | 42 => [some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 461,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 421,some 413,some 414,some 415,some 416,some 417,some 418,some 419,none]
  | 43 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 462,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 420,some 413,some 414,some 415,some 416,some 417,some 418,some 419]
  | 44 => [some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 463,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 391,some 392,some 393]
  | 45 => [some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 464,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 392,some 391,some 393]
  | 46 => [some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 465,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 393,some 391,some 392]
  | 47 => [some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 413,none,none,none,none,none,none,none,none,none]
  | 48 => [some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 414,some 413,none,none,none,none,none,none,none,none]
  | 49 => [some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 415,some 413,some 414,none,none,none,none,none,none,none]
  | 50 => [some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 416,some 413,some 414,some 415,none,none,none,none,none,none]
  | 51 => [some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 417,some 413,some 414,some 415,some 416,none,none,none,none,none]
  | 52 => [some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 418,some 413,some 414,some 415,some 416,some 417,none,none,none,none]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,382]
  | 1 => [9,10,11,12,13,14,15,16,17,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,383]
  | 2 => [18,19,20,21,22,23,24,25,26,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,384]
  | 3 => [27,28,29,30,31,32,33,34,35,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,385]
  | 4 => [36,37,38,39,40,41,42,43,44,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,386]
  | 5 => [45,46,47,48,49,50,51,52,53,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,387]
  | 6 => [54,55,56,57,58,59,60,61,62,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,388]
  | 7 => [63,64,65,66,67,68,69,70,71,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,389]
  | 8 => [72,73,74,75,76,77,78,79,80,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,430,390]
  | 9 => [81,82,83,84,85,86,87,88,89,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,431,404]
  | 10 => [90,91,92,93,94,95,96,97,98,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,432,405]
  | 11 => [99,100,101,102,103,104,105,106,107,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,433,406]
  | 12 => [108,109,110,111,112,113,114,115,116,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,434,407]
  | 13 => [117,118,119,120,121,122,123,124,125,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,435,408]
  | 14 => [126,127,128,129,130,131,132,133,134,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,409]
  | 15 => [135,136,137,138,139,140,141,142,143,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,451,410]
  | 16 => [144,145,146,147,148,149,150,151,152,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,411]
  | 17 => [153,154,155,156,157,158,159,160,161,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,412]
  | 18 => [162,163,164,165,166,167,168,169,170,171,454,454,454,454,454,454,454,454,454,454,454,454,454,454,454,454,454,454,454]
  | 19 => [172,173,174,175,176,177,178,179,180,181,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455]
  | 20 => [182,183,184,185,186,187,188,189,190,191,456,456,456,456,456,456,456,456,456,456,456,456,456,456,456,456,456,456,456]
  | 21 => [192,193,194,195,196,197,198,199,200,201,457,457,457,457,457,457,457,457,457,457,457,457,457,457,457,457,457,457,457]
  | 22 => [202,203,204,205,206,207,208,209,210,211,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458]
  | 23 => [212,213,214,215,216,217,218,219,220,221,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459]
  | 24 => [222,223,224,225,226,227,228,229,230,231,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,437,397,397,397]
  | 25 => [232,233,234,235,236,237,238,239,240,241,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,438,398,398,398]
  | 26 => [242,243,244,245,246,247,248,249,250,251,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,439,399,399,399]
  | 27 => [252,253,254,255,256,257,258,259,260,261,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,400,400,400]
  | 28 => [262,263,264,265,266,267,268,269,270,271,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,401,401,401]
  | 29 => [272,273,274,275,276,277,278,279,280,281,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,402,402,402]
  | 30 => [282,283,284,285,286,287,288,289,290,291,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,403,403,403]
  | 31 => [292,293,294,295,296,297,298,299,300,301,302,303,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,375]
  | 32 => [304,305,306,307,308,309,310,311,312,313,314,315,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,376]
  | 33 => [316,317,318,319,320,321,322,323,324,325,326,327,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,446,377]
  | 34 => [328,329,330,331,332,333,334,335,336,337,338,339,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,447,378]
  | 35 => [340,341,342,343,344,345,346,347,348,349,350,351,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,448,379]
  | 36 => [352,353,354,355,356,357,358,359,360,361,362,363,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,449,380]
  | 37 => [364,365,366,367,368,369,370,371,372,373,374,563,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,450,381]
  | 38 => [564,565,566,567,568,569,570,571,572,573,574,575,576,466,466,466,466,466,466,466,466,466,466,466,466,466,396,396,396]
  | 39 => [577,578,579,580,581,582,583,584,585,586,587,588,589,590,468,468,468,468,468,468,468,468,468,468,468,468,395,395,395]
  | 40 => [591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,467,467,467,467,467,467,467,467,467,467,467,394,394,394]
  | 41 => [606,607,608,609,610,611,612,613,614,460,460,460,460,460,460,460,460,460,460,419,419,419,419,419,419,419,419,419,419]
  | 42 => [615,616,617,618,619,620,621,622,623,624,461,461,461,461,461,461,461,461,461,461,421,421,421,421,421,421,421,421,421]
  | 43 => [625,626,627,628,629,630,631,632,633,634,635,462,462,462,462,462,462,462,462,462,462,420,420,420,420,420,420,420,420]
  | 44 => [636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,463,463,463,463,463,463,463,463,463,463,391,391,391]
  | 45 => [652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,464,464,464,464,464,464,464,464,464,464,392,392,392]
  | 46 => [668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,465,465,465,465,465,465,465,465,465,465,393,393,393]
  | 47 => [684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,413,413,413,413,413,413,413,413,413,413]
  | 48 => [703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,414,414,414,414,414,414,414,414,414,414]
  | 49 => [722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,415,415,415,415,415,415,415,415,415,415]
  | 50 => [741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,416,416,416,416,416,416,416,416,416,416]
  | 51 => [760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,417,417,417,417,417,417,417,417,417,417]
  | 52 => [779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,418,418,418,418,418,418,418,418,418,418]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681985071509726094,21379027980039297217329169424,23894207667438983038217299025,25151797623575980187335865555,27666977385915277865926350165,30181850119511591558384805270,31439747029469970767676540440,33954926716869375113587959385,35212516673006372262706525915,37727696435345669941297010525,38985286316542769292061042590,41500466003942169170115954720,42758055960079161852468533345,44015645841257965329746372770,46530825528657365207801284900,1249295230657321650452060517,32677447278760234098598625474,61601803311199706936715630363,11298347186463495909357866226,42738094215933471097800147658,55313991753432092798770632995,664955821,0,0,0,0,0,47788415484794362358010216448,50283945405258541642331093478,51560878099551174718547724840,52818775009509558325885704809,55333954696908958273750612714,56591544578087757283171945260,57849134459266556292593277805,59106724340445355302014610350,60344664454688933717701753839,60364314296582352452223962160,61621904177761151461645294640,62879494058939950471049583729,64137083940118745012631186610,65394673820126326643959479539,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (11 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 11)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 11))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R11


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (11 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (11 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (11 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (11 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R11


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R11

def spec (i : Fin 19) : BankSpec :=
  match i.val with
  | 0 => ⟨422,469,516,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[135,136,137,138,139,140,141,142,143,410],[]⟩
  | 1 => ⟨422,469,516,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,411],[]⟩
  | 2 => ⟨422,469,516,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[153,154,155,156,157,158,159,160,161,412],[]⟩
  | 3 => ⟨422,469,516,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[162,163,164,165,166,167,168,169,170,171],[]⟩
  | 4 => ⟨422,469,516,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[172,173,174,175,176,177,178,179,180,181],[]⟩
  | 5 => ⟨422,469,516,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[182,183,184,185,186,187,188,189,190,191],[]⟩
  | 6 => ⟨422,469,516,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[192,193,194,195,196,197,198,199,200,201],[]⟩
  | 7 => ⟨422,469,516,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[202,203,204,205,206,207,208,209,210,211],[]⟩
  | 8 => ⟨422,469,516,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[212,213,214,215,216,217,218,219,220,221],[]⟩
  | 9 => ⟨422,469,516,29,[44,29,30,31,32,33,34,35,36,37],[15,16,17],[564,565,566,567,568,569,570,571,572,573,574,575,576,396,391,392],[]⟩
  | 10 => ⟨422,469,516,29,[46,29,30,31,32,33,34,35,36,37,44],[17],[577,578,579,580,581,582,583,584,585,586,587,588,589,590,395,391,392],[]⟩
  | 11 => ⟨375,422,516,29,[44,38,39,40,41,42,43],[15,16,17],[606,607,608,609,610,611,612,613,614],[38,29,30,31,32,33,34,35,36,37]⟩
  | 12 => ⟨375,422,516,29,[46,38,39,40,41,42,43,44],[17],[615,616,617,618,619,620,621,622,623,624],[39,29,30,31,32,33,34,35,36,37]⟩
  | 13 => ⟨375,422,516,29,[38],[9,10,11,12,13,14,15,16,17],[684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702],[]⟩
  | 14 => ⟨375,422,516,29,[39,38],[10,11,12,13,14,15,16,17],[703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721],[]⟩
  | 15 => ⟨375,422,516,29,[40,38,39],[11,12,13,14,15,16,17],[722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740],[]⟩
  | 16 => ⟨375,422,516,29,[41,38,39,40],[12,13,14,15,16,17],[741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759],[]⟩
  | 17 => ⟨375,422,516,29,[42,38,39,40,41],[13,14,15,16,17],[760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778],[]⟩
  | 18 => ⟨375,422,516,29,[43,38,39,40,41,42],[14,15,16,17],[779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 19) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 9 => [13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,10,11,12,26,27,28]
  | 10 => [14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,10,11,12,13,26,27,28]
  | 11 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 13 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 14 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 15 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 16 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 17 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 18 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R11.rawLabels i

def donorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 19) : ℕ := (#[9,9,9,9,9,9,9,9,9,9,9,8,8,8,8,8,8,8,8] : Array ℕ)[i.val]!
def offset (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,15,17,15,17,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 19) : ℕ := (#[15,16,17,18,19,20,21,22,23,38,39,41,42,47,48,49,50,51,52] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R11



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R11
noncomputable section

def unitSeat (i : Fin 34) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,24,25,26,27,28,29,30,31,32,33,34,35,36,37,40,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 19) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R11.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,15,17,15,17,9,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 34 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 9,.inr 10,.inl 29,.inr 11,.inr 12,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 34 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,382]
  | 1 => [9,10,11,12,13,14,15,16,17,423,422,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,383]
  | 2 => [18,19,20,21,22,23,24,25,26,424,422,423,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,384]
  | 3 => [27,28,29,30,31,32,33,34,35,425,422,423,424,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,385]
  | 4 => [36,37,38,39,40,41,42,43,44,426,422,423,424,425,427,428,429,430,431,432,433,434,435,436,437,438,439,440,386]
  | 5 => [45,46,47,48,49,50,51,52,53,427,422,423,424,425,426,428,429,430,431,432,433,434,435,436,437,438,439,440,387]
  | 6 => [54,55,56,57,58,59,60,61,62,428,422,423,424,425,426,427,429,430,431,432,433,434,435,436,437,438,439,440,388]
  | 7 => [63,64,65,66,67,68,69,70,71,429,422,423,424,425,426,427,428,430,431,432,433,434,435,436,437,438,439,440,389]
  | 8 => [72,73,74,75,76,77,78,79,80,430,422,423,424,425,426,427,428,429,431,432,433,434,435,436,437,438,439,440,390]
  | 9 => [81,82,83,84,85,86,87,88,89,431,422,423,424,425,426,427,428,429,430,432,433,434,435,436,437,438,439,440,404]
  | 10 => [90,91,92,93,94,95,96,97,98,432,422,423,424,425,426,427,428,429,430,431,433,434,435,436,437,438,439,440,405]
  | 11 => [99,100,101,102,103,104,105,106,107,433,422,423,424,425,426,427,428,429,430,431,432,434,435,436,437,438,439,440,406]
  | 12 => [108,109,110,111,112,113,114,115,116,434,422,423,424,425,426,427,428,429,430,431,432,433,435,436,437,438,439,440,407]
  | 13 => [117,118,119,120,121,122,123,124,125,435,422,423,424,425,426,427,428,429,430,431,432,433,434,436,437,438,439,440,408]
  | 14 => [126,127,128,129,130,131,132,133,134,436,422,423,424,425,426,427,428,429,430,431,432,433,434,435,437,438,439,440,409]
  | 15 => [222,223,224,225,226,227,228,229,230,231,437,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,397,391,392]
  | 16 => [232,233,234,235,236,237,238,239,240,241,438,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,398,391,392]
  | 17 => [242,243,244,245,246,247,248,249,250,251,439,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,399,391,392]
  | 18 => [252,253,254,255,256,257,258,259,260,261,440,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,400,391,392]
  | 19 => [262,263,264,265,266,267,268,269,270,271,441,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,401,391,392]
  | 20 => [272,273,274,275,276,277,278,279,280,281,442,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,402,391,392]
  | 21 => [282,283,284,285,286,287,288,289,290,291,443,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,403,391,392]
  | 22 => [292,293,294,295,296,297,298,299,300,301,302,303,444,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,375]
  | 23 => [304,305,306,307,308,309,310,311,312,313,314,315,445,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,376]
  | 24 => [316,317,318,319,320,321,322,323,324,325,326,327,446,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,377]
  | 25 => [328,329,330,331,332,333,334,335,336,337,338,339,447,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,378]
  | 26 => [340,341,342,343,344,345,346,347,348,349,350,351,448,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,379]
  | 27 => [352,353,354,355,356,357,358,359,360,361,362,363,449,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,380]
  | 28 => [364,365,366,367,368,369,370,371,372,373,374,563,450,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,381]
  | 29 => [591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,467,451,452,453,454,455,456,457,458,459,466,394,391,392]
  | 30 => [625,626,627,628,629,630,631,632,633,634,635,462,451,452,453,454,455,456,457,458,459,420,413,414,415,416,417,418,419]
  | 31 => [636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,463,451,452,453,454,455,456,457,458,459,391,392,393]
  | 32 => [652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,464,451,452,453,454,455,456,457,458,459,392,391,393]
  | 33 => [668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,465,451,452,453,454,455,456,457,458,459,393,391,392]
  | _ => []


abbrev frameR11 : MidFrames 76 mass := catalogFrames massFits massOverlap (11 : Fin 17)

private theorem unitOK (i : Fin 34) : UnitListOK 798 (start 11) (mass 11) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR11 : UnitBlock (I:=Fin 34) (b:=76) (lab roster (11 : Fin 17)) :=
  listedUnitBlock (lab roster 11) (label_readback 11) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (11 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 11 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 11 := by
  fin_cases i <;> decide +kernel

def catalogBankR11 (i : Fin 19) : CatalogBank roster next frameR11 (11 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 11) (label_readback 11) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR11 : CatalogMiddle roster next frameR11 (11 : Fin 17) (Fin 34) (Fin 19) (Fin 53) where
  unit := unitBlockR11
  bank := catalogBankR11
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

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 11 := by
  fin_cases i <;> decide +kernel

def maskR11 (i : Fin 19) : CatalogMaskTrace (middleR11.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR11.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 19) (h : middleR11.decode s = .inr i)
    (k : Fin (middleR11.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR11.bank i).order (.inl (.inr k))).val]! =
      start (middleR11.bank i).donor + coreWidth (middleR11.bank i).donor
        + (maskR11 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR11.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR11.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR11
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R11


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R11
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 29) :
    some (unitBlockR11.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 19) (j : Fin 29) :
    ((catalogBankR11 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR11 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R11.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
    (middleR11.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR11,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR11,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR11 (s : Fin 53) (j : Fin 29) : R11.rawTag s j = middleR11.tag s j :=
  rawBands.tag_eq_of_readback 11 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR11.tag middleTagValue s j

#print axioms tagAgreeR11
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R11


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver11 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (11 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR11 tagAgreeR11 maskR11 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver11
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R11
