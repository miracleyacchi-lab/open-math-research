import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R6
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 147]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 188,some 187,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 148]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 189,some 187,some 188,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 149]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 190,some 187,some 188,some 189,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 150]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 191,some 187,some 188,some 189,some 190,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 151]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 192,some 187,some 188,some 189,some 190,some 191,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 152]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 193,some 187,some 188,some 189,some 190,some 191,some 192,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 153]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 194,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 154]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 195,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 155]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 196,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 156]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 197,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 169]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 198,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 170]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 199,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 200,some 201,some 202,some 203,some 204,some 205,some 171]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 200,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 201,some 202,some 203,some 204,some 205,some 172]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 201,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 202,some 203,some 204,some 205,some 173]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 328,some 329,some 330,some 331,some 202,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 203,some 204,some 205,some 174]
  | 16 => [some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 203,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 204,some 205,some 175]
  | 17 => [some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 216,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 176]
  | 18 => [some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 217,some 216,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 177]
  | 19 => [some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 218,some 216,some 217,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 178]
  | 20 => [some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 219,some 216,some 217,some 218,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 179]
  | 21 => [some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 220,some 216,some 217,some 218,some 219,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 180]
  | 22 => [some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 221,some 216,some 217,some 218,some 219,some 220,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 222,some 216,some 217,some 218,some 219,some 220,some 221,none,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 223,some 216,some 217,some 218,some 219,some 220,some 221,some 222,none,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 224,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,none,none,none,none,none,none,none,none,none,none]
  | 26 => [some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 225,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,none,none,none,none,none,none,none,none,none]
  | 27 => [some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 226,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,none,none,none,none,none,none,none,none]
  | 28 => [some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 204,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 165,some 157]
  | 29 => [some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 205,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 166,some 157]
  | 30 => [some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 206,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 167,some 157]
  | 31 => [some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 207,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 168,some 157]
  | 32 => [some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 208,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 182,some 181]
  | 33 => [some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 209,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 140]
  | 34 => [some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 210,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 141]
  | 35 => [some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 211,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 142]
  | 36 => [some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 212,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 143]
  | 37 => [some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 213,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 144]
  | 38 => [some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 214,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 145]
  | 39 => [some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 215,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 146]
  | 40 => [some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 229,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,none,none,none,none,none,some 164,some 157]
  | 41 => [some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 230,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 229,some 160,some 157]
  | 42 => [some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 231,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 229,some 161,some 157]
  | 43 => [some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 232,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 229,some 162,some 157]
  | 44 => [some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 233,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 229,some 163,some 157]
  | 45 => [some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 227,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 158,some 157]
  | 46 => [some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 228,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 159,some 157]
  | 47 => [some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 181,none,none,none,none,none,none]
  | 48 => [some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 183,some 181,none,none,none,none]
  | 49 => [some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 184,some 181,some 183,none,none,none]
  | 50 => [some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 185,some 181,some 183,some 184,none,none]
  | 51 => [some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 186,some 181,some 183,some 184,some 185,none]
  | 52 => [some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 157,some 158]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,147]
  | 1 => [9,10,11,12,13,14,15,16,17,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,148]
  | 2 => [18,19,20,21,22,23,24,25,26,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,149]
  | 3 => [27,28,29,30,31,32,33,34,35,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,150]
  | 4 => [36,37,38,39,40,41,42,43,44,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,151]
  | 5 => [45,46,47,48,49,50,51,52,53,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,152]
  | 6 => [54,55,56,57,58,59,60,61,62,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,153]
  | 7 => [63,64,65,66,67,68,69,70,71,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,154]
  | 8 => [72,73,74,75,76,77,78,79,80,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,155]
  | 9 => [81,82,83,84,85,86,87,88,89,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,156]
  | 10 => [90,91,92,93,94,95,96,97,98,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,169]
  | 11 => [99,100,101,102,103,104,105,106,107,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,198,170]
  | 12 => [108,109,110,111,112,113,114,115,116,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,199,171]
  | 13 => [117,118,119,120,121,122,123,124,125,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,200,172]
  | 14 => [126,127,128,129,130,131,132,133,134,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,201,173]
  | 15 => [135,136,137,138,139,328,329,330,331,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,174]
  | 16 => [332,333,334,335,336,337,338,339,340,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,203,175]
  | 17 => [341,342,343,344,345,346,347,348,349,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,216,176]
  | 18 => [350,351,352,353,354,355,356,357,358,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,177]
  | 19 => [359,360,361,362,363,364,365,366,367,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,178]
  | 20 => [368,369,370,371,372,373,374,375,376,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,179]
  | 21 => [377,378,379,380,381,382,383,384,385,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,180]
  | 22 => [386,387,388,389,390,391,392,393,394,395,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221]
  | 23 => [396,397,398,399,400,401,402,403,404,405,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222]
  | 24 => [406,407,408,409,410,411,412,413,414,415,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223]
  | 25 => [416,417,418,419,420,421,422,423,424,425,224,224,224,224,224,224,224,224,224,224,224,224,224,224,224,224,224,224,224]
  | 26 => [426,427,428,429,430,431,432,433,434,435,225,225,225,225,225,225,225,225,225,225,225,225,225,225,225,225,225,225,225]
  | 27 => [436,437,438,439,440,441,442,443,444,445,226,226,226,226,226,226,226,226,226,226,226,226,226,226,226,226,226,226,226]
  | 28 => [446,447,448,449,450,451,452,453,454,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,165,165]
  | 29 => [455,456,457,458,459,460,461,462,463,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205,166,166]
  | 30 => [464,465,466,467,468,469,470,471,472,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206,167,167]
  | 31 => [473,474,475,476,477,478,479,480,481,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,168,168]
  | 32 => [482,483,484,485,486,487,488,489,490,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,182,182]
  | 33 => [491,492,493,494,495,496,497,498,499,500,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209,140]
  | 34 => [501,502,503,504,505,506,507,508,509,510,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,141]
  | 35 => [511,512,513,514,515,516,517,518,519,520,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,142]
  | 36 => [521,522,523,524,525,526,527,528,529,530,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,143]
  | 37 => [531,532,533,534,535,536,537,538,539,540,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,213,144]
  | 38 => [541,542,543,544,545,546,547,548,549,550,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,145]
  | 39 => [551,552,553,554,555,556,557,558,559,560,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,215,146]
  | 40 => [561,562,563,564,565,566,567,568,569,570,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,164,164]
  | 41 => [571,572,573,574,575,576,577,578,579,580,581,582,583,584,230,230,230,230,230,230,230,230,230,230,230,230,230,160,160]
  | 42 => [585,586,587,588,589,590,591,592,593,594,595,596,597,598,231,231,231,231,231,231,231,231,231,231,231,231,231,161,161]
  | 43 => [599,600,601,602,603,604,605,606,607,608,609,610,611,612,232,232,232,232,232,232,232,232,232,232,232,232,232,162,162]
  | 44 => [613,614,615,616,617,618,619,620,621,622,623,624,625,626,233,233,233,233,233,233,233,233,233,233,233,233,233,163,163]
  | 45 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,227,227,227,227,227,227,227,227,227,227,227,227,158,158]
  | 46 => [642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,228,228,228,228,228,228,228,228,228,228,228,228,159,159]
  | 47 => [657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,181,181,181,181,181,181,181]
  | 48 => [679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,183,183,183,183,183,183]
  | 49 => [702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,184,184,184,184,184,184]
  | 50 => [725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,185,185,185,185,185,185]
  | 51 => [748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,186,186,186,186,186,186]
  | 52 => [771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,157,157]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,45253272705191513322491011982,57831427532679134114629188005,20101476354721379670929095337,5010397841473035774576374929,38965323747856894521021329797,30162195404145583764445997152,804924537601111705,0,0,0,0,0,20121438023902518992101703680,22636310832438797501840032784,23894207742397181109195056274,26409387504754493255014499604,28924567192154179075902629205,30182157148291176225021195735,32697336910630473903611680345,35212209644226787596070135450,36470106554185171203408381724,38985286316542483349227825054,41500466077729145464954161119,43995995999364546595207387233,45273235722436478396334487779,47788410687469681347577399588,49046005365973161297621707174,51561185127159537540324821543,52818775009509272452862483049,54076364890688357335307037354,55333954771867156414521588459,56591544653045955423959960364,57849134534224754433381297005,59106724415403553442802629614,60364314296582352382413700079,61621597148981566793918385200,61621904177761151461645294705,62879494058939950471049583729,64137083865160551339699940530,64137083940118749480487959795,65394673821297548489909288179,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (6 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 6)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 6))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R6


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R6
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (6 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (6 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (6 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (6 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R6


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R6

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨187,234,281,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[341,342,343,344,345,346,347,348,349,176],[]⟩
  | 1 => ⟨187,234,281,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[350,351,352,353,354,355,356,357,358,177],[]⟩
  | 2 => ⟨187,234,281,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[359,360,361,362,363,364,365,366,367,178],[]⟩
  | 3 => ⟨187,234,281,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[368,369,370,371,372,373,374,375,376,179],[]⟩
  | 4 => ⟨187,234,281,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[377,378,379,380,381,382,383,384,385,180],[]⟩
  | 5 => ⟨187,234,281,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[386,387,388,389,390,391,392,393,394,395],[]⟩
  | 6 => ⟨187,234,281,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[396,397,398,399,400,401,402,403,404,405],[]⟩
  | 7 => ⟨187,234,281,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[406,407,408,409,410,411,412,413,414,415],[]⟩
  | 8 => ⟨187,234,281,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[416,417,418,419,420,421,422,423,424,425],[]⟩
  | 9 => ⟨187,234,281,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16,17],[426,427,428,429,430,431,432,433,434,435],[]⟩
  | 10 => ⟨187,234,281,29,[39,29,30,31,32,33,34,35,36,37,38],[10,11,12,13,14,15,16,17],[436,437,438,439,440,441,442,443,444,445],[]⟩
  | 11 => ⟨187,234,281,29,[42,29,30,31,32,33,34,35,36,37,38,39],[13,14,15,16,17],[561,562,563,564,565,566,567,568,569,570,164,157],[]⟩
  | 12 => ⟨140,187,281,29,[41],[12,13,14,15,16,17],[657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678],[]⟩
  | 13 => ⟨140,187,281,29,[43,41],[14,15,16,17],[679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701],[]⟩
  | 14 => ⟨140,187,281,29,[44,41,43],[15,16,17],[702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724],[]⟩
  | 15 => ⟨140,187,281,29,[45,41,43,44],[16,17],[725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747],[]⟩
  | 16 => ⟨140,187,281,29,[46,41,43,44,45],[17],[748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 17) : List ℕ :=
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
  | 11 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,27,28]
  | 12 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 13 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 14 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 15 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | 16 => [23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R6.rawLabels i

def donorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[4,4,4,4,4,4,4,4,4,4,4,4,3,3,3,3,3] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,13,12,14,15,16,17] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[17,18,19,20,21,22,23,24,25,26,27,40,47,48,49,50,51] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R6



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R6
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R6
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R6.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,13,12,14,15,16,17] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 11,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16,.inl 35] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,147]
  | 1 => [9,10,11,12,13,14,15,16,17,188,187,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,148]
  | 2 => [18,19,20,21,22,23,24,25,26,189,187,188,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,149]
  | 3 => [27,28,29,30,31,32,33,34,35,190,187,188,189,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,150]
  | 4 => [36,37,38,39,40,41,42,43,44,191,187,188,189,190,192,193,194,195,196,197,198,199,200,201,202,203,204,205,151]
  | 5 => [45,46,47,48,49,50,51,52,53,192,187,188,189,190,191,193,194,195,196,197,198,199,200,201,202,203,204,205,152]
  | 6 => [54,55,56,57,58,59,60,61,62,193,187,188,189,190,191,192,194,195,196,197,198,199,200,201,202,203,204,205,153]
  | 7 => [63,64,65,66,67,68,69,70,71,194,187,188,189,190,191,192,193,195,196,197,198,199,200,201,202,203,204,205,154]
  | 8 => [72,73,74,75,76,77,78,79,80,195,187,188,189,190,191,192,193,194,196,197,198,199,200,201,202,203,204,205,155]
  | 9 => [81,82,83,84,85,86,87,88,89,196,187,188,189,190,191,192,193,194,195,197,198,199,200,201,202,203,204,205,156]
  | 10 => [90,91,92,93,94,95,96,97,98,197,187,188,189,190,191,192,193,194,195,196,198,199,200,201,202,203,204,205,169]
  | 11 => [99,100,101,102,103,104,105,106,107,198,187,188,189,190,191,192,193,194,195,196,197,199,200,201,202,203,204,205,170]
  | 12 => [108,109,110,111,112,113,114,115,116,199,187,188,189,190,191,192,193,194,195,196,197,198,200,201,202,203,204,205,171]
  | 13 => [117,118,119,120,121,122,123,124,125,200,187,188,189,190,191,192,193,194,195,196,197,198,199,201,202,203,204,205,172]
  | 14 => [126,127,128,129,130,131,132,133,134,201,187,188,189,190,191,192,193,194,195,196,197,198,199,200,202,203,204,205,173]
  | 15 => [135,136,137,138,139,328,329,330,331,202,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,203,204,205,174]
  | 16 => [332,333,334,335,336,337,338,339,340,203,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,204,205,175]
  | 17 => [446,447,448,449,450,451,452,453,454,204,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,165,157]
  | 18 => [455,456,457,458,459,460,461,462,463,205,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,166,157]
  | 19 => [464,465,466,467,468,469,470,471,472,206,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,167,157]
  | 20 => [473,474,475,476,477,478,479,480,481,207,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,168,157]
  | 21 => [482,483,484,485,486,487,488,489,490,208,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,182,181]
  | 22 => [491,492,493,494,495,496,497,498,499,500,209,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,140]
  | 23 => [501,502,503,504,505,506,507,508,509,510,210,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,141]
  | 24 => [511,512,513,514,515,516,517,518,519,520,211,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,142]
  | 25 => [521,522,523,524,525,526,527,528,529,530,212,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,143]
  | 26 => [531,532,533,534,535,536,537,538,539,540,213,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,144]
  | 27 => [541,542,543,544,545,546,547,548,549,550,214,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,145]
  | 28 => [551,552,553,554,555,556,557,558,559,560,215,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,146]
  | 29 => [571,572,573,574,575,576,577,578,579,580,581,582,583,584,230,216,217,218,219,220,221,222,223,224,225,226,229,160,157]
  | 30 => [585,586,587,588,589,590,591,592,593,594,595,596,597,598,231,216,217,218,219,220,221,222,223,224,225,226,229,161,157]
  | 31 => [599,600,601,602,603,604,605,606,607,608,609,610,611,612,232,216,217,218,219,220,221,222,223,224,225,226,229,162,157]
  | 32 => [613,614,615,616,617,618,619,620,621,622,623,624,625,626,233,216,217,218,219,220,221,222,223,224,225,226,229,163,157]
  | 33 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,227,216,217,218,219,220,221,222,223,224,225,226,158,157]
  | 34 => [642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,228,216,217,218,219,220,221,222,223,224,225,226,159,157]
  | 35 => [771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,157,158]
  | _ => []


abbrev frameR6 : MidFrames 76 mass := catalogFrames massFits massOverlap (6 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 6) (mass 6) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR6 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (6 : Fin 17)) :=
  listedUnitBlock (lab roster 6) (label_readback 6) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (6 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 6 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 6 := by
  fin_cases i <;> decide +kernel

def catalogBankR6 (i : Fin 17) : CatalogBank roster next frameR6 (6 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 6) (label_readback 6) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR6 : CatalogMiddle roster next frameR6 (6 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR6
  bank := catalogBankR6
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 6 := by
  fin_cases i <;> decide +kernel

def maskR6 (i : Fin 17) : CatalogMaskTrace (middleR6.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR6.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R6


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R6
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R6
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 36) (j : Fin 29) :
    some (unitBlockR6.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 17) (j : Fin 29) :
    ((catalogBankR6 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR6 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R6.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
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

theorem tagAgreeR6 (s : Fin 53) (j : Fin 29) : R6.rawTag s j = middleR6.tag s j :=
  rawBands.tag_eq_of_readback 6 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR6.tag middleTagValue s j

#print axioms tagAgreeR6
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R6


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R6
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver6 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (6 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR6 tagAgreeR6 maskR6 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver6
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R6
