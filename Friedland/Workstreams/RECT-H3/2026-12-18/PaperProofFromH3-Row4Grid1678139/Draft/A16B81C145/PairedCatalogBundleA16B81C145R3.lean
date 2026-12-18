import PairedInputA16B81C145
import PairedInputA16B81C145Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R3
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 47) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 22]
  | 1 => [some 44,some 45,some 46,some 47,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 49,some 48,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 23]
  | 2 => [some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 50,some 48,some 49,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 24]
  | 3 => [some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 51,some 48,some 49,some 50,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 25]
  | 4 => [some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 52,some 48,some 49,some 50,some 51,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 26]
  | 5 => [some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 53,some 48,some 49,some 50,some 51,some 52,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 27]
  | 6 => [some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 54,some 48,some 49,some 50,some 51,some 52,some 53,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 28]
  | 7 => [some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 55,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 29]
  | 8 => [some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 56,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65]
  | 9 => [some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 57,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65]
  | 10 => [some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 58,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 59,some 60,some 61,some 62,some 63,some 64,some 65]
  | 11 => [some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 59,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 60,some 61,some 62,some 63,some 64,some 65]
  | 12 => [some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 60,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 61,some 62,some 63,some 64,some 65]
  | 13 => [some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 61,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 62,some 63,some 64,some 65]
  | 14 => [some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 66,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 67,some 66,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 68,some 66,some 67,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 69,some 66,some 67,some 68,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 70,some 66,some 67,some 68,some 69,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 71,some 66,some 67,some 68,some 69,some 70,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 72,some 66,some 67,some 68,some 69,some 70,some 71,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 73,some 66,some 67,some 68,some 69,some 70,some 71,some 72,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 74,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,none,none,none,none,none,none,none,none,none]
  | 23 => [some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 75,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,none,none,none,none,none,none,none,none]
  | 24 => [some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 63,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 64,some 65,some 21]
  | 25 => [some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 64,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 63,some 19]
  | 26 => [some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 65,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 63,some 20]
  | 27 => [some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 62,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 18]
  | 28 => [some 566,some 567,some 76,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 11,some 95,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 96]
  | 29 => [some 568,some 569,some 77,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 12,some 96,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95]
  | 30 => [some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 78,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 17]
  | 31 => [some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 13,some 14,some 15,some 16,some 90,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 91,some 92,some 93,some 94,some 95,some 96]
  | 32 => [some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 14,some 13,some 15,some 16,some 91,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 92,some 93,some 94,some 95,some 96]
  | 33 => [some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 15,some 13,some 14,some 16,some 92,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 93,some 94,some 95,some 96]
  | 34 => [some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 16,some 13,some 14,some 15,some 93,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 94,some 95,some 96]
  | 35 => [some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 30,none,none,none,some 94,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 95,some 96]
  | 36 => [some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 0,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 37 => [some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 1,some 80,some 79,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 38 => [some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 2,some 81,some 79,some 80,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 39 => [some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 3,some 82,some 79,some 80,some 81,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 40 => [some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 4,some 83,some 79,some 80,some 81,some 82,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 41 => [some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 5,some 84,some 79,some 80,some 81,some 82,some 83,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 42 => [some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 6,some 85,some 79,some 80,some 81,some 82,some 83,some 84,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 43 => [some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 7,some 86,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 44 => [some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 8,some 87,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 45 => [some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 9,some 88,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | 46 => [some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 10,some 89,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 90,some 91,some 92,some 93,some 94,some 95,some 96]
  | _ => []

def thirdLabels (i : Fin 47) : List ℕ :=
  match i.val with
  | 0 => [31,32,33,34,35,36,37,38,39,40,41,42,43,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,22]
  | 1 => [44,45,46,47,195,196,197,198,199,200,201,202,203,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,23]
  | 2 => [204,205,206,207,208,209,210,211,212,213,214,215,216,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,24]
  | 3 => [217,218,219,220,221,222,223,224,225,226,227,228,229,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,25]
  | 4 => [230,231,232,233,234,235,236,237,238,239,240,241,242,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,26]
  | 5 => [243,244,245,246,247,248,249,250,251,252,253,254,255,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,27]
  | 6 => [256,257,258,259,260,261,262,263,264,265,266,267,268,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,28]
  | 7 => [269,270,271,272,273,274,275,276,277,278,279,280,281,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,29]
  | 8 => [282,283,284,285,286,287,288,289,290,291,292,293,294,295,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56]
  | 9 => [296,297,298,299,300,301,302,303,304,305,306,307,308,309,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57]
  | 10 => [310,311,312,313,314,315,316,317,318,319,320,321,322,323,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58]
  | 11 => [324,325,326,327,328,329,330,331,332,333,334,335,336,337,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59]
  | 12 => [338,339,340,341,342,343,344,345,346,347,348,349,350,351,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60]
  | 13 => [352,353,354,355,356,357,358,359,360,361,362,363,364,365,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61]
  | 14 => [366,367,368,369,370,371,372,373,374,375,376,377,378,379,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66]
  | 15 => [380,381,382,383,384,385,386,387,388,389,390,391,392,393,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67]
  | 16 => [394,395,396,397,398,399,400,401,402,403,404,405,406,407,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68]
  | 17 => [408,409,410,411,412,413,414,415,416,417,418,419,420,421,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69]
  | 18 => [422,423,424,425,426,427,428,429,430,431,432,433,434,435,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70]
  | 19 => [436,437,438,439,440,441,442,443,444,445,446,447,448,449,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71]
  | 20 => [450,451,452,453,454,455,456,457,458,459,460,461,462,463,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72]
  | 21 => [464,465,466,467,468,469,470,471,472,473,474,475,476,477,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73]
  | 22 => [478,479,480,481,482,483,484,485,486,487,488,489,490,491,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74]
  | 23 => [492,493,494,495,496,497,498,499,500,501,502,503,504,505,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75]
  | 24 => [506,507,508,509,510,511,512,513,514,515,516,517,518,519,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,21]
  | 25 => [520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,19]
  | 26 => [535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,20]
  | 27 => [550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,18]
  | 28 => [566,567,76,76,76,76,76,76,76,76,76,76,76,11,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95]
  | 29 => [568,569,77,77,77,77,77,77,77,77,77,77,77,12,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96]
  | 30 => [570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,78,78,78,78,78,78,78,78,78,78,78,17]
  | 31 => [590,591,592,593,594,595,596,597,598,599,13,13,13,13,90,90,90,90,90,90,90,90,90,90,90,90,90,90,90,90,90,90]
  | 32 => [600,601,602,603,604,605,606,607,608,609,14,14,14,14,91,91,91,91,91,91,91,91,91,91,91,91,91,91,91,91,91,91]
  | 33 => [610,611,612,613,614,615,616,617,618,619,15,15,15,15,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92]
  | 34 => [620,621,622,623,624,625,626,627,628,629,16,16,16,16,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93]
  | 35 => [630,631,632,633,634,635,636,637,638,639,30,30,30,30,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94]
  | 36 => [640,641,642,643,644,645,646,647,648,649,650,651,652,0,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79]
  | 37 => [653,654,655,656,657,658,659,660,661,662,663,664,665,1,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80]
  | 38 => [666,667,668,669,670,671,672,673,674,675,676,677,678,2,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81]
  | 39 => [679,680,681,682,683,684,685,686,687,688,689,690,691,3,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82]
  | 40 => [692,693,694,695,696,697,698,699,700,701,702,703,704,4,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83]
  | 41 => [705,706,707,708,709,710,711,712,713,714,715,716,717,5,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84]
  | 42 => [718,719,720,721,722,723,724,725,726,727,728,729,730,6,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85]
  | 43 => [731,732,733,734,735,736,737,738,739,740,741,742,743,7,86,86,86,86,86,86,86,86,86,86,86,86,86,86,86,86,86,86]
  | 44 => [744,745,746,747,748,749,750,751,752,753,754,755,756,8,87,87,87,87,87,87,87,87,87,87,87,87,87,87,87,87,87,87]
  | 45 => [757,758,759,760,761,762,763,764,765,766,767,768,769,9,88,88,88,88,88,88,88,88,88,88,88,88,88,88,88,88,88,88]
  | 46 => [770,771,772,773,774,775,776,777,778,779,780,781,782,10,89,89,89,89,89,89,89,89,89,89,89,89,89,89,89,89,89,89]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[41480499559683206151145417060,679142786968593219121952674,1257589806220600868633313280,30236803397584555261379223616,45155024468991182881033086617,35349753664300832379090663845,29,0,0,0,0,0,2515179687399399878054641664,3772769643536111085430513794,5030359524715196036594544835,6287949405893995047106658564,8803124370926912055516094854,10060719049412091734027694535,11318308930609186616935219720,12575898811787990093122540105,13833488692966789103634391690,15091078574145588113055990475,17605951307723601464171746125,18863848142723787000531968910,20121438098842483809398354895,21379027980039578692305880080,22636617861218382168493200465,23894207742397181179005052050,25151797623575980188426650835,27666670357153993539542406485,28924567192154179075902629270,30182157148272875884769015255,31439747029469970767676540440,32697336910648774175144384089,33954926791827573253285193370,37727696435345665472349451995,38984979287763184624334399390,40242876197721563833625868255,42758055885120968179537287200,44015645841257965328655853730,46530820806290882338156071204,47788415484776062016667670885,49046005365973161297621707174,50303595247151960376853035495,52818467980729973727969057384,54076364889517135559167486634,55333954771867151946681858795,56591544653045955423942921004,903892727097261788021582701] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 145 mass next (3 : Fin 16) :=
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
      (pivotBlock T ((markRows (b:=145) (thirdHead roster next noFixed 3)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 3))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R3


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R3
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 47) : (rawLabels s).length=32 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (3 : Fin 16) 783)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 47) (j : Fin 32) : Option (Fin 783) :=
  rawBands.tag (3 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 81 mass)
    (x : RawVar 783 81 → ℂ) (z : ListOf 783 145) (hx : ChartsAt roster next F x)
    (s : Fin 47) (j : Fin 32) {m : Fin 783} (hm : rawTag s j=some m) :
    box (axis (3 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (3 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R3


namespace RectangularH3.SmallWide.Split186.Pilot16_81_145_R3

def spec (i : Fin 11) : BankSpec :=
  match i.val with
  | 0 => ⟨48,97,146,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[366,367,368,369,370,371,372,373,374,375,376,377,378,379],[]⟩
  | 1 => ⟨48,97,146,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[380,381,382,383,384,385,386,387,388,389,390,391,392,393],[]⟩
  | 2 => ⟨48,97,146,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[394,395,396,397,398,399,400,401,402,403,404,405,406,407],[]⟩
  | 3 => ⟨48,97,146,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[408,409,410,411,412,413,414,415,416,417,418,419,420,421],[]⟩
  | 4 => ⟨48,97,146,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15,16],[422,423,424,425,426,427,428,429,430,431,432,433,434,435],[]⟩
  | 5 => ⟨48,97,146,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15,16],[436,437,438,439,440,441,442,443,444,445,446,447,448,449],[]⟩
  | 6 => ⟨48,97,146,18,[24,18,19,20,21,22,23],[6,7,8,9,10,11,12,13,14,15,16],[450,451,452,453,454,455,456,457,458,459,460,461,462,463],[]⟩
  | 7 => ⟨48,97,146,18,[25,18,19,20,21,22,23,24],[7,8,9,10,11,12,13,14,15,16],[464,465,466,467,468,469,470,471,472,473,474,475,476,477],[]⟩
  | 8 => ⟨48,97,146,18,[26,18,19,20,21,22,23,24,25],[8,9,10,11,12,13,14,15,16],[478,479,480,481,482,483,484,485,486,487,488,489,490,491],[]⟩
  | 9 => ⟨48,97,146,18,[27,18,19,20,21,22,23,24,25,26],[9,10,11,12,13,14,15,16],[492,493,494,495,496,497,498,499,500,501,502,503,504,505],[]⟩
  | 10 => ⟨0,48,146,17,[30],[13,14,15],[630,631,632,633,634,635,636,637,638,639],[46,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,47,48]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 11) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 6 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 7 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 8 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 9 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 10 => [10,11,12,13,0,1,2,3,4,5,6,7,8,9,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | _ => []

def rawRow (i : Fin 47) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B81C145.R3.rawLabels i

def donorMass (i : Fin 11) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,48] : Array ℕ)[i.val]!
def successorMass (i : Fin 11) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def owner (i : Fin 11) : ℕ := (#[1,1,1,1,1,1,1,1,1,1,0] : Array ℕ)[i.val]!
def offset (i : Fin 11) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,13] : Array ℕ)[i.val]!
def seat (i : Fin 11) : ℕ := (#[14,15,16,17,18,19,20,21,22,23,35] : Array ℕ)[i.val]!

def rawTag (i : Fin 11) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 11) : BankOK 783 81 (donorMass i) (successorMass i) 49
    (donorMass i-(81-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 11) : (receipt i).length=32 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 11) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 11) : (receipt i).all (fun j => j<32)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 11) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_81_145_R3



namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R3
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R3
noncomputable section

def unitSeat (i : Fin 36) : Fin 47 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,41,42,43,44,45,46] : Array (Fin 47))[i.val]!
def bankSeat (i : Fin 11) : Fin 47 := ⟨RectangularH3.SmallWide.Split186.Pilot16_81_145_R3.seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩
def maskedTailNat (i : Fin 11) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,13] : Array ℕ)[i.val]!
def middleDecode (s : Fin 47) : Fin 36 ⊕ Fin 11 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inr 10,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35] : Array (Fin 36 ⊕ Fin 11))[s.val]!

theorem seat_readback (s : Fin 47) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [31,32,33,34,35,36,37,38,39,40,41,42,43,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,22]
  | 1 => [44,45,46,47,195,196,197,198,199,200,201,202,203,49,48,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,23]
  | 2 => [204,205,206,207,208,209,210,211,212,213,214,215,216,50,48,49,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,24]
  | 3 => [217,218,219,220,221,222,223,224,225,226,227,228,229,51,48,49,50,52,53,54,55,56,57,58,59,60,61,62,63,64,65,25]
  | 4 => [230,231,232,233,234,235,236,237,238,239,240,241,242,52,48,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64,65,26]
  | 5 => [243,244,245,246,247,248,249,250,251,252,253,254,255,53,48,49,50,51,52,54,55,56,57,58,59,60,61,62,63,64,65,27]
  | 6 => [256,257,258,259,260,261,262,263,264,265,266,267,268,54,48,49,50,51,52,53,55,56,57,58,59,60,61,62,63,64,65,28]
  | 7 => [269,270,271,272,273,274,275,276,277,278,279,280,281,55,48,49,50,51,52,53,54,56,57,58,59,60,61,62,63,64,65,29]
  | 8 => [282,283,284,285,286,287,288,289,290,291,292,293,294,295,56,48,49,50,51,52,53,54,55,57,58,59,60,61,62,63,64,65]
  | 9 => [296,297,298,299,300,301,302,303,304,305,306,307,308,309,57,48,49,50,51,52,53,54,55,56,58,59,60,61,62,63,64,65]
  | 10 => [310,311,312,313,314,315,316,317,318,319,320,321,322,323,58,48,49,50,51,52,53,54,55,56,57,59,60,61,62,63,64,65]
  | 11 => [324,325,326,327,328,329,330,331,332,333,334,335,336,337,59,48,49,50,51,52,53,54,55,56,57,58,60,61,62,63,64,65]
  | 12 => [338,339,340,341,342,343,344,345,346,347,348,349,350,351,60,48,49,50,51,52,53,54,55,56,57,58,59,61,62,63,64,65]
  | 13 => [352,353,354,355,356,357,358,359,360,361,362,363,364,365,61,48,49,50,51,52,53,54,55,56,57,58,59,60,62,63,64,65]
  | 14 => [506,507,508,509,510,511,512,513,514,515,516,517,518,519,63,48,49,50,51,52,53,54,55,56,57,58,59,60,61,64,65,21]
  | 15 => [520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,64,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,19]
  | 16 => [535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,65,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,20]
  | 17 => [550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,62,48,49,50,51,52,53,54,55,56,57,58,59,60,61,18]
  | 18 => [566,567,76,66,67,68,69,70,71,72,73,74,75,11,95,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,96]
  | 19 => [568,569,77,66,67,68,69,70,71,72,73,74,75,12,96,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95]
  | 20 => [570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,78,66,67,68,69,70,71,72,73,74,75,17]
  | 21 => [590,591,592,593,594,595,596,597,598,599,13,14,15,16,90,79,80,81,82,83,84,85,86,87,88,89,91,92,93,94,95,96]
  | 22 => [600,601,602,603,604,605,606,607,608,609,14,13,15,16,91,79,80,81,82,83,84,85,86,87,88,89,90,92,93,94,95,96]
  | 23 => [610,611,612,613,614,615,616,617,618,619,15,13,14,16,92,79,80,81,82,83,84,85,86,87,88,89,90,91,93,94,95,96]
  | 24 => [620,621,622,623,624,625,626,627,628,629,16,13,14,15,93,79,80,81,82,83,84,85,86,87,88,89,90,91,92,94,95,96]
  | 25 => [640,641,642,643,644,645,646,647,648,649,650,651,652,0,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96]
  | 26 => [653,654,655,656,657,658,659,660,661,662,663,664,665,1,80,79,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96]
  | 27 => [666,667,668,669,670,671,672,673,674,675,676,677,678,2,81,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96]
  | 28 => [679,680,681,682,683,684,685,686,687,688,689,690,691,3,82,79,80,81,83,84,85,86,87,88,89,90,91,92,93,94,95,96]
  | 29 => [692,693,694,695,696,697,698,699,700,701,702,703,704,4,83,79,80,81,82,84,85,86,87,88,89,90,91,92,93,94,95,96]
  | 30 => [705,706,707,708,709,710,711,712,713,714,715,716,717,5,84,79,80,81,82,83,85,86,87,88,89,90,91,92,93,94,95,96]
  | 31 => [718,719,720,721,722,723,724,725,726,727,728,729,730,6,85,79,80,81,82,83,84,86,87,88,89,90,91,92,93,94,95,96]
  | 32 => [731,732,733,734,735,736,737,738,739,740,741,742,743,7,86,79,80,81,82,83,84,85,87,88,89,90,91,92,93,94,95,96]
  | 33 => [744,745,746,747,748,749,750,751,752,753,754,755,756,8,87,79,80,81,82,83,84,85,86,88,89,90,91,92,93,94,95,96]
  | 34 => [757,758,759,760,761,762,763,764,765,766,767,768,769,9,88,79,80,81,82,83,84,85,86,87,89,90,91,92,93,94,95,96]
  | 35 => [770,771,772,773,774,775,776,777,778,779,780,781,782,10,89,79,80,81,82,83,84,85,86,87,88,90,91,92,93,94,95,96]
  | _ => []


abbrev frameR3 : MidFrames 81 mass := catalogFrames massFits massOverlap (3 : Fin 16)

private theorem unitOK (i : Fin 36) : UnitListOK 783 (start 3) (mass 3) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR3 : UnitBlock (I:=Fin 36) (b:=81) (lab roster (3 : Fin 16)) :=
  listedUnitBlock (lab roster 3) (label_readback 3) unitLabel unitOK

def donor (i : Fin 11) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 11) :
    CatalogBankOK (r:=783) (b:=81) (M:=mass) (next:=next) (donor i) (3 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 783 81 (mass (donor i)) (mass (next (donor i))) 49
    (mass (donor i)-(81-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 11) : (spec i).receiverStart = start 3 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 11) : next (donor i) ≠ 3 := by
  fin_cases i <;> decide +kernel

def catalogBankR3 (i : Fin 11) : CatalogBank roster next frameR3 (3 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 3) (label_readback 3) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR3 : CatalogMiddle roster next frameR3 (3 : Fin 16) (Fin 36) (Fin 11) (Fin 47) where
  unit := unitBlockR3
  bank := catalogBankR3
  decode := middleDecode

private theorem bankCutoff (i : Fin 11) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 11) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 11) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 11) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 11) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 11) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 3 := by
  fin_cases i <;> decide +kernel

def maskR3 (i : Fin 11) : CatalogMaskTrace (middleR3.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR3.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 11) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 47) (i : Fin 11) (h : middleR3.decode s = .inr i)
    (k : Fin (middleR3.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR3.bank i).order (.inl (.inr k))).val]! =
      start (middleR3.bank i).donor + coreWidth (middleR3.bank i).donor
        + (maskR3 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR3.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR3.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR3
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R3


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R3
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R3
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 36) (j : Fin 32) :
    some (unitBlockR3.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 11) (j : Fin 32) :
    ((catalogBankR3 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR3 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_81_145_R3.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 47) (j : Fin 32) :
    (middleR3.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR3,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR3,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR3 (s : Fin 47) (j : Fin 32) : R3.rawTag s j = middleR3.tag s j :=
  rawBands.tag_eq_of_readback 3 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR3.tag middleTagValue s j

#print axioms tagAgreeR3
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R3


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R3
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1681145_receiver3 :
    Nonempty (PairedReceiptCertificate (b:=81) (c:=145) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (3 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR3 tagAgreeR3 maskR3 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1681145_receiver3
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R3
