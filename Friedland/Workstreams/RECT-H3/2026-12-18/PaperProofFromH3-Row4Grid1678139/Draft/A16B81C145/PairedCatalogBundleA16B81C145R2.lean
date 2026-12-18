import PairedInputA16B81C145
import PairedInputA16B81C145Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R2
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 47) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 743]
  | 1 => [some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 1,some 0,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 751]
  | 2 => [some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 2,some 0,some 1,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 752]
  | 3 => [some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 3,some 0,some 1,some 2,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 753]
  | 4 => [some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 4,some 0,some 1,some 2,some 3,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 754]
  | 5 => [some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 5,some 0,some 1,some 2,some 3,some 4,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 755]
  | 6 => [some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 6,some 0,some 1,some 2,some 3,some 4,some 5,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 756]
  | 7 => [some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 7,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 757]
  | 8 => [some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 8,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 758]
  | 9 => [some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 9,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 759]
  | 10 => [some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 10,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 11,some 12,some 13,some 14,some 15,some 16,some 760]
  | 11 => [some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 11,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 12,some 13,some 14,some 15,some 16]
  | 12 => [some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 12,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 13,some 14,some 15,some 16]
  | 13 => [some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 17,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 18,some 17,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 19,some 17,some 18,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 20,some 17,some 18,some 19,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 21,some 17,some 18,some 19,some 20,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 22,some 17,some 18,some 19,some 20,some 21,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 23,some 17,some 18,some 19,some 20,some 21,some 22,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 24,some 17,some 18,some 19,some 20,some 21,some 22,some 23,none,none,none,none,none,none,none,none,none]
  | 21 => [some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 25,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,none,none,none,none,none,none,none,none]
  | 22 => [some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 26,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,none,none,none,none,none,none,none]
  | 23 => [some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 27,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,none,none,none,none,none,none]
  | 24 => [some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 28,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,none,none,none,none,none]
  | 25 => [some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 29,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,none,none,none,none]
  | 26 => [some 13,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 738,some 47,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46]
  | 27 => [some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 14,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 739]
  | 28 => [some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 15,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 740]
  | 29 => [some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 16,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 741]
  | 30 => [some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 30,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 742]
  | 31 => [some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 38,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | 32 => [some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 745,some 744,some 746,some 747,some 748,some 749,some 750,some 39,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | 33 => [some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 746,some 744,some 745,some 747,some 748,some 749,some 750,some 40,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | 34 => [some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 747,some 744,some 745,some 746,some 748,some 749,some 750,some 41,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 42,some 43,some 44,some 45,some 46,some 47]
  | 35 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 748,some 744,some 745,some 746,some 747,some 749,some 750,some 42,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 43,some 44,some 45,some 46,some 47]
  | 36 => [some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 749,some 744,some 745,some 746,some 747,some 748,some 750,some 43,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 44,some 45,some 46,some 47]
  | 37 => [some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 750,some 744,some 745,some 746,some 747,some 748,some 749,some 44,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 45,some 46,some 47]
  | 38 => [some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 761,none,none,none,none,none,none,some 45,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 46,some 47]
  | 39 => [some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 762,some 761,none,none,none,none,none,some 46,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 47]
  | 40 => [some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 764,some 761,some 762,none,none,none,some 36,some 31,some 32,some 33,some 34,some 35,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | 41 => [some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 765,some 761,some 762,some 764,none,none,some 37,some 31,some 32,some 33,some 34,some 35,some 36,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | 42 => [some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 763,some 761,some 762,some 35,some 31,some 32,some 33,some 34,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | 43 => [some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 734,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | 44 => [some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 735,some 32,some 31,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | 45 => [some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 766,some 767,some 768,some 736,some 33,some 31,some 32,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | 46 => [some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 737,some 34,some 31,some 32,some 33,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47]
  | _ => []

def thirdLabels (i : Fin 47) : List ℕ :=
  match i.val with
  | 0 => [146,147,148,149,150,151,152,153,154,155,156,157,158,159,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,743]
  | 1 => [160,161,162,163,164,165,166,167,168,169,170,171,172,173,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,751]
  | 2 => [174,175,176,177,178,179,180,181,182,183,184,185,186,187,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,752]
  | 3 => [188,189,190,191,192,193,194,195,196,197,198,199,200,201,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,753]
  | 4 => [202,203,204,205,206,207,208,209,210,211,212,213,214,215,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,754]
  | 5 => [216,217,218,219,220,221,222,223,224,225,226,227,228,229,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,755]
  | 6 => [230,231,232,233,234,235,236,237,238,239,240,241,242,243,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,756]
  | 7 => [244,245,246,247,248,249,250,251,252,253,254,255,256,257,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,757]
  | 8 => [258,259,260,261,262,263,264,265,266,267,268,269,270,271,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,758]
  | 9 => [272,273,274,275,276,277,278,279,280,281,282,283,284,285,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,759]
  | 10 => [286,287,288,289,290,291,292,293,294,295,296,297,298,299,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,760]
  | 11 => [300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
  | 12 => [315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12]
  | 13 => [330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17]
  | 14 => [345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18]
  | 15 => [360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19]
  | 16 => [375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20]
  | 17 => [390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21]
  | 18 => [405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22]
  | 19 => [420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23]
  | 20 => [435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24]
  | 21 => [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25]
  | 22 => [465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26]
  | 23 => [480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27]
  | 24 => [495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28]
  | 25 => [510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29]
  | 26 => [13,13,13,13,13,13,13,13,13,13,13,13,13,13,738,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47]
  | 27 => [525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,14,14,14,14,14,14,14,14,14,14,14,14,14,14,739]
  | 28 => [542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,15,15,15,15,15,15,15,15,15,15,15,15,15,15,740]
  | 29 => [559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,16,16,16,16,16,16,16,16,16,16,16,16,16,16,741]
  | 30 => [576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,30,30,30,30,30,30,30,30,30,30,30,30,30,30,742]
  | 31 => [593,594,595,596,597,598,599,600,744,744,744,744,744,744,744,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38]
  | 32 => [601,602,603,604,605,606,607,608,745,745,745,745,745,745,745,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39]
  | 33 => [609,610,611,612,613,614,615,616,746,746,746,746,746,746,746,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40]
  | 34 => [617,618,619,620,621,622,623,624,747,747,747,747,747,747,747,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41]
  | 35 => [625,626,627,628,629,630,631,632,748,748,748,748,748,748,748,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42]
  | 36 => [633,634,635,636,637,638,639,640,749,749,749,749,749,749,749,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43]
  | 37 => [641,642,643,644,645,646,647,648,750,750,750,750,750,750,750,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44]
  | 38 => [649,650,651,652,653,654,655,656,761,761,761,761,761,761,761,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45]
  | 39 => [657,658,659,660,661,662,663,664,762,762,762,762,762,762,762,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46]
  | 40 => [665,666,667,668,669,670,671,672,673,764,764,764,764,764,764,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36]
  | 41 => [674,675,676,677,678,679,680,681,682,765,765,765,765,765,765,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37]
  | 42 => [683,684,685,686,687,688,689,690,691,692,693,694,763,763,763,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  | 43 => [695,696,697,698,699,700,701,702,703,704,705,706,707,708,734,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31]
  | 44 => [709,710,711,712,713,714,715,716,717,718,719,720,721,722,735,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]
  | 45 => [723,724,725,726,727,728,729,730,731,732,733,766,767,768,736,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]
  | 46 => [769,770,771,772,773,774,775,776,777,778,779,780,781,782,737,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[35192492563639823905793515584,53819376928703298697571394397,32952472953010941317893253996,0,0,0,0,0,0,0,2514872733578013351115755585,3772769568578198887475978370,5030359524696895696342364355,6287949405893990579249889540,7545539287072794055437209925,8803129168251593065949061510,10060719049430392075370660295,12575591783008405426486415945,13833488618008590962846638730,15091078572974366267106177739,16348668455306086781134357260,17606258336502900189065171789,18863848217681980673463214990,20121438098860784080931058639,21379027980039583159071867920,22636617861218382169566942289,23894207742397181179005052050,25151797623575980188426646739,26409387504754779197847983380,27666977385933578207269315989,30162507306397757491589772759,31439440000690390567806404120,33954917197178211233509512793,35212209644226787596070401755,36450456712291752538696435484,36470106554185171273218643805,37727696435363970282639976350,40242876197721282358649157598,42758055960078880377491822688,45273235722436478396334487778,47788415484794076415177152868,50303595247151674434019817958,52818775008338336549746154024,54076364890688357335307037354,55333954771867156414521588459,55314918987532907015470238508,1964672287089465092786203565,56590311886979355206890045634,903892727097261788021582765] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 145 mass next (2 : Fin 16) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 47) : thirdData.check start 783 32 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 47) (j : Fin 32) : Fin 783 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 47) (j : Fin 32) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 47) : (thirdLabels i).length=32 := (thirdChecks i).1

theorem third (T : Fin 98 ⊕ Fin 47 ≃ Fin 145) :
    ∃ q : RawVar 783 145 → ℂ,
      (pivotBlock T ((markRows (b:=145) (thirdHead roster next noFixed 2)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 2))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R2


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R2
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 47) : (rawLabels s).length=32 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (2 : Fin 16) 783)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 47) (j : Fin 32) : Option (Fin 783) :=
  rawBands.tag (2 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 81 mass)
    (x : RawVar 783 81 → ℂ) (z : ListOf 783 145) (hx : ChartsAt roster next F x)
    (s : Fin 47) (j : Fin 32) {m : Fin 783} (hm : rawTag s j=some m) :
    box (axis (2 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (2 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R2


namespace RectangularH3.SmallWide.Split186.Pilot16_81_145_R2

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨0,48,97,17,[17],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[330,331,332,333,334,335,336,337,338,339,340,341,342,343,344],[]⟩
  | 1 => ⟨0,48,97,17,[18,17],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[345,346,347,348,349,350,351,352,353,354,355,356,357,358,359],[]⟩
  | 2 => ⟨0,48,97,17,[19,17,18],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[360,361,362,363,364,365,366,367,368,369,370,371,372,373,374],[]⟩
  | 3 => ⟨0,48,97,17,[20,17,18,19],[3,4,5,6,7,8,9,10,11,12,13,14,15],[375,376,377,378,379,380,381,382,383,384,385,386,387,388,389],[]⟩
  | 4 => ⟨0,48,97,17,[21,17,18,19,20],[4,5,6,7,8,9,10,11,12,13,14,15],[390,391,392,393,394,395,396,397,398,399,400,401,402,403,404],[]⟩
  | 5 => ⟨0,48,97,17,[22,17,18,19,20,21],[5,6,7,8,9,10,11,12,13,14,15],[405,406,407,408,409,410,411,412,413,414,415,416,417,418,419],[]⟩
  | 6 => ⟨0,48,97,17,[23,17,18,19,20,21,22],[6,7,8,9,10,11,12,13,14,15],[420,421,422,423,424,425,426,427,428,429,430,431,432,433,434],[]⟩
  | 7 => ⟨0,48,97,17,[24,17,18,19,20,21,22,23],[7,8,9,10,11,12,13,14,15],[435,436,437,438,439,440,441,442,443,444,445,446,447,448,449],[]⟩
  | 8 => ⟨0,48,97,17,[25,17,18,19,20,21,22,23,24],[8,9,10,11,12,13,14,15],[450,451,452,453,454,455,456,457,458,459,460,461,462,463,464],[]⟩
  | 9 => ⟨0,48,97,17,[26,17,18,19,20,21,22,23,24,25],[9,10,11,12,13,14,15],[465,466,467,468,469,470,471,472,473,474,475,476,477,478,479],[]⟩
  | 10 => ⟨0,48,97,17,[27,17,18,19,20,21,22,23,24,25,26],[10,11,12,13,14,15],[480,481,482,483,484,485,486,487,488,489,490,491,492,493,494],[]⟩
  | 11 => ⟨0,48,97,17,[28,17,18,19,20,21,22,23,24,25,26,27],[11,12,13,14,15],[495,496,497,498,499,500,501,502,503,504,505,506,507,508,509],[]⟩
  | 12 => ⟨0,48,97,17,[29,17,18,19,20,21,22,23,24,25,26,27,28],[12,13,14,15],[510,511,512,513,514,515,516,517,518,519,520,521,522,523,524],[]⟩
  | 13 => ⟨734,0,97,17,[27],[10,11,12,13,14,15],[649,650,651,652,653,654,655,656],[45,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47]⟩
  | 14 => ⟨734,0,97,17,[28,27],[11,12,13,14,15],[657,658,659,660,661,662,663,664],[46,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,47]⟩
  | 15 => ⟨734,0,97,17,[30,27,28],[13,14,15],[665,666,667,668,669,670,671,672,673],[36,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47]⟩
  | 16 => ⟨734,0,97,17,[31,27,28,30],[14,15],[674,675,676,677,678,679,680,681,682],[37,31,32,33,34,35,36,38,39,40,41,42,43,44,45,46,47]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 2 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 3 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 4 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 5 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 6 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 7 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 8 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 9 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 10 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 11 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 12 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 13 => [8,9,10,11,12,13,14,0,1,2,3,4,5,6,7,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 14 => [8,9,10,11,12,13,14,0,1,2,3,4,5,6,7,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 15 => [9,10,11,12,13,14,0,1,2,3,4,5,6,7,8,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 16 => [9,10,11,12,13,14,0,1,2,3,4,5,6,7,8,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | _ => []

def rawRow (i : Fin 47) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B81C145.R2.rawLabels i

def donorMass (i : Fin 17) : ℕ := (#[48,48,48,48,48,48,48,48,48,48,48,48,48,49,49,49,49] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49,48,48,48,48] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,15,15,15,15] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,10,11,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[13,14,15,16,17,18,19,20,21,22,23,24,25,38,39,40,41] : Array ℕ)[i.val]!

def rawTag (i : Fin 17) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 17) : BankOK 783 81 (donorMass i) (successorMass i) 49
    (donorMass i-(81-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 17) : (receipt i).length=32 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 17) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 17) : (receipt i).all (fun j => j<32)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 17) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_81_145_R2



namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R2
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R2
noncomputable section

def unitSeat (i : Fin 30) : Fin 47 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,26,27,28,29,30,31,32,33,34,35,36,37,42,43,44,45,46] : Array (Fin 47))[i.val]!
def bankSeat (i : Fin 17) : Fin 47 := ⟨RectangularH3.SmallWide.Split186.Pilot16_81_145_R2.seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,10,11,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 47) : Fin 30 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inr 13,.inr 14,.inr 15,.inr 16,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29] : Array (Fin 30 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 47) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 30) : List ℕ :=
  match i.val with
  | 0 => [146,147,148,149,150,151,152,153,154,155,156,157,158,159,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,743]
  | 1 => [160,161,162,163,164,165,166,167,168,169,170,171,172,173,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,751]
  | 2 => [174,175,176,177,178,179,180,181,182,183,184,185,186,187,2,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,752]
  | 3 => [188,189,190,191,192,193,194,195,196,197,198,199,200,201,3,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,753]
  | 4 => [202,203,204,205,206,207,208,209,210,211,212,213,214,215,4,0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,754]
  | 5 => [216,217,218,219,220,221,222,223,224,225,226,227,228,229,5,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,755]
  | 6 => [230,231,232,233,234,235,236,237,238,239,240,241,242,243,6,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,756]
  | 7 => [244,245,246,247,248,249,250,251,252,253,254,255,256,257,7,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,757]
  | 8 => [258,259,260,261,262,263,264,265,266,267,268,269,270,271,8,0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,758]
  | 9 => [272,273,274,275,276,277,278,279,280,281,282,283,284,285,9,0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,759]
  | 10 => [286,287,288,289,290,291,292,293,294,295,296,297,298,299,10,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,760]
  | 11 => [300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,11,0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16]
  | 12 => [315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,12,0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16]
  | 13 => [13,0,1,2,3,4,5,6,7,8,9,10,11,12,738,47,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46]
  | 14 => [525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,14,0,1,2,3,4,5,6,7,8,9,10,11,12,739]
  | 15 => [542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,15,0,1,2,3,4,5,6,7,8,9,10,11,12,740]
  | 16 => [559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,16,0,1,2,3,4,5,6,7,8,9,10,11,12,741]
  | 17 => [576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,30,17,18,19,20,21,22,23,24,25,26,27,28,29,742]
  | 18 => [593,594,595,596,597,598,599,600,744,745,746,747,748,749,750,38,31,32,33,34,35,36,37,39,40,41,42,43,44,45,46,47]
  | 19 => [601,602,603,604,605,606,607,608,745,744,746,747,748,749,750,39,31,32,33,34,35,36,37,38,40,41,42,43,44,45,46,47]
  | 20 => [609,610,611,612,613,614,615,616,746,744,745,747,748,749,750,40,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,47]
  | 21 => [617,618,619,620,621,622,623,624,747,744,745,746,748,749,750,41,31,32,33,34,35,36,37,38,39,40,42,43,44,45,46,47]
  | 22 => [625,626,627,628,629,630,631,632,748,744,745,746,747,749,750,42,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47]
  | 23 => [633,634,635,636,637,638,639,640,749,744,745,746,747,748,750,43,31,32,33,34,35,36,37,38,39,40,41,42,44,45,46,47]
  | 24 => [641,642,643,644,645,646,647,648,750,744,745,746,747,748,749,44,31,32,33,34,35,36,37,38,39,40,41,42,43,45,46,47]
  | 25 => [683,684,685,686,687,688,689,690,691,692,693,694,763,761,762,35,31,32,33,34,36,37,38,39,40,41,42,43,44,45,46,47]
  | 26 => [695,696,697,698,699,700,701,702,703,704,705,706,707,708,734,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
  | 27 => [709,710,711,712,713,714,715,716,717,718,719,720,721,722,735,32,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
  | 28 => [723,724,725,726,727,728,729,730,731,732,733,766,767,768,736,33,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
  | 29 => [769,770,771,772,773,774,775,776,777,778,779,780,781,782,737,34,31,32,33,35,36,37,38,39,40,41,42,43,44,45,46,47]
  | _ => []


abbrev frameR2 : MidFrames 81 mass := catalogFrames massFits massOverlap (2 : Fin 16)

private theorem unitOK (i : Fin 30) : UnitListOK 783 (start 2) (mass 2) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR2 : UnitBlock (I:=Fin 30) (b:=81) (lab roster (2 : Fin 16)) :=
  listedUnitBlock (lab roster 2) (label_readback 2) unitLabel unitOK

def donor (i : Fin 17) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=783) (b:=81) (M:=mass) (next:=next) (donor i) (2 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 783 81 (mass (donor i)) (mass (next (donor i))) 49
    (mass (donor i)-(81-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 2 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 2 := by
  fin_cases i <;> decide +kernel

def catalogBankR2 (i : Fin 17) : CatalogBank roster next frameR2 (2 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 2) (label_readback 2) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR2 : CatalogMiddle roster next frameR2 (2 : Fin 16) (Fin 30) (Fin 17) (Fin 47) where
  unit := unitBlockR2
  bank := catalogBankR2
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 2 := by
  fin_cases i <;> decide +kernel

def maskR2 (i : Fin 17) : CatalogMaskTrace (middleR2.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 47) (i : Fin 17) (h : middleR2.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R2


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R2
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R2
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 30) (j : Fin 32) :
    some (unitBlockR2.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 17) (j : Fin 32) :
    ((catalogBankR2 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR2 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_81_145_R2.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 47) (j : Fin 32) :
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

theorem tagAgreeR2 (s : Fin 47) (j : Fin 32) : R2.rawTag s j = middleR2.tag s j :=
  rawBands.tag_eq_of_readback 2 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR2.tag middleTagValue s j

#print axioms tagAgreeR2
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R2


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R2
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1681145_receiver2 :
    Nonempty (PairedReceiptCertificate (b:=81) (c:=145) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (2 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR2 tagAgreeR2 maskR2 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1681145_receiver2
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R2
