import PairedInputA16B78C139
import PairedInputA16B78C139Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R6
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 45) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 164]
  | 1 => [some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 188,some 187,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 165]
  | 2 => [some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 189,some 187,some 188,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 166]
  | 3 => [some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 190,some 187,some 188,some 189,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 167]
  | 4 => [some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 191,some 187,some 188,some 189,some 190,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203]
  | 5 => [some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 192,some 187,some 188,some 189,some 190,some 191,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203]
  | 6 => [some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 193,some 187,some 188,some 189,some 190,some 191,some 192,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203]
  | 7 => [some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 194,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203]
  | 8 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 195,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203]
  | 9 => [some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 196,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 197,some 198,some 199,some 200,some 201,some 202,some 203]
  | 10 => [some 136,some 137,some 138,some 139,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 197,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 198,some 199,some 200,some 201,some 202,some 203]
  | 11 => [some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 205,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 206,some 205,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 207,some 205,some 206,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 208,some 205,some 206,some 207,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 209,some 205,some 206,some 207,some 208,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 210,some 205,some 206,some 207,some 208,some 209,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 211,some 205,some 206,some 207,some 208,some 209,some 210,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 212,some 205,some 206,some 207,some 208,some 209,some 210,some 211,none,none,none,none,none,none,none,none,none]
  | 19 => [some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 214,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,none,none,none,none,none,none,none,some 163]
  | 20 => [some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 198,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 149]
  | 21 => [some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 199,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 150]
  | 22 => [some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 200,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 158]
  | 23 => [some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 201,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 159]
  | 24 => [some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 202,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 160]
  | 25 => [some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 203,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 161]
  | 26 => [some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 204,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 162]
  | 27 => [some 573,some 574,some 575,some 215,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 214,some 147,some 233,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232]
  | 28 => [some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 216,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 214,some 148]
  | 29 => [some 596,some 597,some 598,some 599,some 213,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 146,some 232,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 233]
  | 30 => [some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 168,none,none,none,none,none,none,some 230,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 231,some 232,some 233]
  | 31 => [some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 169,some 168,none,none,none,none,none,some 231,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 232,some 233]
  | 32 => [some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 151,some 152,some 153,some 154,some 155,some 156,some 226,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | 33 => [some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 152,some 151,some 153,some 154,some 155,some 156,some 227,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 228,some 229,some 230,some 231,some 232,some 233]
  | 34 => [some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 153,some 151,some 152,some 154,some 155,some 156,some 228,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 229,some 230,some 231,some 232,some 233]
  | 35 => [some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 154,some 151,some 152,some 153,some 155,some 156,some 229,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 230,some 231,some 232,some 233]
  | 36 => [some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 155,some 151,some 152,some 153,some 154,some 223,some 217,some 218,some 219,some 220,some 221,some 222,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | 37 => [some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 156,some 151,some 152,some 153,some 154,some 224,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | 38 => [some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 157,some 151,some 152,some 153,some 154,some 225,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | 39 => [some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 140,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | 40 => [some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 141,some 218,some 217,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | 41 => [some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 142,some 219,some 217,some 218,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | 42 => [some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 143,some 220,some 217,some 218,some 219,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | 43 => [some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 144,some 221,some 217,some 218,some 219,some 220,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | 44 => [some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 145,some 222,some 217,some 218,some 219,some 220,some 221,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233]
  | _ => []

def thirdLabels (i : Fin 45) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,164]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,165]
  | 2 => [26,27,28,29,30,31,32,33,34,35,36,37,38,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,189,166]
  | 3 => [39,40,41,42,43,44,45,46,47,48,49,50,51,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,167]
  | 4 => [52,53,54,55,56,57,58,59,60,61,62,63,64,65,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191]
  | 5 => [66,67,68,69,70,71,72,73,74,75,76,77,78,79,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192,192]
  | 6 => [80,81,82,83,84,85,86,87,88,89,90,91,92,93,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193,193]
  | 7 => [94,95,96,97,98,99,100,101,102,103,104,105,106,107,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194]
  | 8 => [108,109,110,111,112,113,114,115,116,117,118,119,120,121,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195]
  | 9 => [122,123,124,125,126,127,128,129,130,131,132,133,134,135,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196,196]
  | 10 => [136,137,138,139,170,171,172,173,174,175,176,177,178,179,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197]
  | 11 => [180,181,182,183,184,185,186,328,329,330,331,332,333,334,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205,205]
  | 12 => [335,336,337,338,339,340,341,342,343,344,345,346,347,348,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206,206]
  | 13 => [349,350,351,352,353,354,355,356,357,358,359,360,361,362,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207]
  | 14 => [363,364,365,366,367,368,369,370,371,372,373,374,375,376,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208]
  | 15 => [377,378,379,380,381,382,383,384,385,386,387,388,389,390,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209,209]
  | 16 => [391,392,393,394,395,396,397,398,399,400,401,402,403,404,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210,210]
  | 17 => [405,406,407,408,409,410,411,412,413,414,415,416,417,418,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211,211]
  | 18 => [419,420,421,422,423,424,425,426,427,428,429,430,431,432,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212,212]
  | 19 => [433,434,435,436,437,438,439,440,441,442,443,444,445,446,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,214,163]
  | 20 => [447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,198,198,198,198,198,198,198,198,198,198,198,198,149]
  | 21 => [465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,199,199,199,199,199,199,199,199,199,199,199,199,150]
  | 22 => [483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,200,200,200,200,200,200,200,200,200,200,200,200,158]
  | 23 => [501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,201,201,201,201,201,201,201,201,201,201,201,201,159]
  | 24 => [519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,202,202,202,202,202,202,202,202,202,202,202,202,160]
  | 25 => [537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,203,203,203,203,203,203,203,203,203,203,203,203,161]
  | 26 => [555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,204,204,204,204,204,204,204,204,204,204,204,204,162]
  | 27 => [573,574,575,215,215,215,215,215,215,215,215,215,215,147,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233,233]
  | 28 => [576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,216,216,216,216,216,216,216,216,216,216,148]
  | 29 => [596,597,598,599,213,213,213,213,213,213,213,213,213,146,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232,232]
  | 30 => [600,601,602,603,604,605,606,168,168,168,168,168,168,168,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230,230]
  | 31 => [607,608,609,610,611,612,613,169,169,169,169,169,169,169,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231,231]
  | 32 => [614,615,616,617,618,619,620,621,151,151,151,151,151,151,226,226,226,226,226,226,226,226,226,226,226,226,226,226,226,226,226]
  | 33 => [622,623,624,625,626,627,628,629,152,152,152,152,152,152,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227,227]
  | 34 => [630,631,632,633,634,635,636,637,153,153,153,153,153,153,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228,228]
  | 35 => [638,639,640,641,642,643,644,645,154,154,154,154,154,154,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229,229]
  | 36 => [646,647,648,649,650,651,652,653,654,155,155,155,155,155,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223]
  | 37 => [655,656,657,658,659,660,661,662,663,156,156,156,156,156,224,224,224,224,224,224,224,224,224,224,224,224,224,224,224,224,224]
  | 38 => [664,665,666,667,668,669,670,671,672,157,157,157,157,157,225,225,225,225,225,225,225,225,225,225,225,225,225,225,225,225,225]
  | 39 => [673,674,675,676,677,678,679,680,681,682,683,684,685,140,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217,217]
  | 40 => [686,687,688,689,690,691,692,693,694,695,696,697,698,141,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218,218]
  | 41 => [699,700,701,702,703,704,705,706,707,708,709,710,711,142,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219,219]
  | 42 => [712,713,714,715,716,717,718,719,720,721,722,723,724,143,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220,220]
  | 43 => [725,726,727,728,729,730,731,732,733,734,735,736,737,144,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221,221]
  | 44 => [738,739,740,741,742,743,744,745,746,747,748,749,750,145,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257585083854117998988099584,2515179762339297677499699265,3772769643536396958453735554,5030359524715196037685063875,6287949405893995047106662660,8802822139472008398222418310,10060718974472193934582641095,11318308930590890743449027080,52798811167724123432304284233,28909825012219620647727127339,12575898812171890616536245848,5010397794642753789662634634,16328783468373588057220215173,45430122555328977822317609934,494689973266942373,0,0,0,0,0,15071428732252120232109277184,16348663657999706112044090124,17606258335331964285948842829,18863848217681699198486504334,20121438098860784080931058639,21379027980039583160145609744,22636617861218382169583981649,25132147781682561453904442578,25151797623575980188426650900,26409387504754779197847983444,27666977385933578207269311829,28924567267112377216673605014,30182157148291176156301718999,31439747029469689292699829784,32697336909477552399004833369,33954921994502892243942745754,35212516673006372263797311260,38965636474649346089682061084,41500159050120782642086279135,44015338812478380660928944225,46511175761722144612976310499,47788415484794357890153863525,50303288218372375709126392294,51561185127159537540324821544,52818775009509553927839193705,54076364890688357405100255914,864593043310424318977166059] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 139 mass next (6 : Fin 16) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 45) : thirdData.check start 751 31 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 45) (j : Fin 31) : Fin 751 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 45) (j : Fin 31) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 45) : (thirdLabels i).length=31 := (thirdChecks i).1

theorem third (T : Fin 94 ⊕ Fin 45 ≃ Fin 139) :
    ∃ q : RawVar 751 139 → ℂ,
      (pivotBlock T ((markRows (b:=139) (thirdHead roster next noFixed 6)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 6))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R6


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R6
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 45) : (rawLabels s).length=31 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (6 : Fin 16) 751)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 45) (j : Fin 31) : Option (Fin 751) :=
  rawBands.tag (6 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 78 mass)
    (x : RawVar 751 78 → ℂ) (z : ListOf 751 139) (hx : ChartsAt roster next F x)
    (s : Fin 45) (j : Fin 31) {m : Fin 751} (hm : rawTag s j=some m) :
    box (axis (6 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (6 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R6


namespace RectangularH3.SmallWide.Split186.Pilot16_78_139_R6

def spec (i : Fin 11) : BankSpec :=
  match i.val with
  | 0 => ⟨187,234,281,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[180,181,182,183,184,185,186,328,329,330,331,332,333,334],[]⟩
  | 1 => ⟨187,234,281,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[335,336,337,338,339,340,341,342,343,344,345,346,347,348],[]⟩
  | 2 => ⟨187,234,281,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[349,350,351,352,353,354,355,356,357,358,359,360,361,362],[]⟩
  | 3 => ⟨187,234,281,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15],[363,364,365,366,367,368,369,370,371,372,373,374,375,376],[]⟩
  | 4 => ⟨187,234,281,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15],[377,378,379,380,381,382,383,384,385,386,387,388,389,390],[]⟩
  | 5 => ⟨187,234,281,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15],[391,392,393,394,395,396,397,398,399,400,401,402,403,404],[]⟩
  | 6 => ⟨187,234,281,18,[24,18,19,20,21,22,23],[6,7,8,9,10,11,12,13,14,15],[405,406,407,408,409,410,411,412,413,414,415,416,417,418],[]⟩
  | 7 => ⟨187,234,281,18,[25,18,19,20,21,22,23,24],[7,8,9,10,11,12,13,14,15],[419,420,421,422,423,424,425,426,427,428,429,430,431,432],[]⟩
  | 8 => ⟨187,234,281,18,[27,18,19,20,21,22,23,24,25],[9,10,11,12,13,14,15],[433,434,435,436,437,438,439,440,441,442,443,444,445,446,163],[]⟩
  | 9 => ⟨140,187,281,18,[28],[10,11,12,13,14,15],[600,601,602,603,604,605,606],[43,30,31,32,33,34,35,36,37,38,39,40,41,42,44,45,46]⟩
  | 10 => ⟨140,187,281,18,[29,28],[11,12,13,14,15],[607,608,609,610,611,612,613],[44,30,31,32,33,34,35,36,37,38,39,40,41,42,43,45,46]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 11) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 6 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 7 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 8 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,30]
  | 9 => [7,8,9,10,11,12,13,0,1,2,3,4,5,6,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | 10 => [7,8,9,10,11,12,13,0,1,2,3,4,5,6,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | _ => []

def rawRow (i : Fin 45) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B78C139.R6.rawLabels i

def donorMass (i : Fin 11) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 11) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 11) : ℕ := (#[4,4,4,4,4,4,4,4,4,3,3] : Array ℕ)[i.val]!
def offset (i : Fin 11) : ℕ := (#[0,1,2,3,4,5,6,7,9,10,11] : Array ℕ)[i.val]!
def seat (i : Fin 11) : ℕ := (#[11,12,13,14,15,16,17,18,19,30,31] : Array ℕ)[i.val]!

def rawTag (i : Fin 11) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 45,Nat.mod_lt _ (by decide : 0 < 45)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 11) : BankOK 751 78 (donorMass i) (successorMass i) 47
    (donorMass i-(78-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 11) : (receipt i).length=31 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 11) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 11) : (receipt i).all (fun j => j<31)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 11) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_78_139_R6



namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R6
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R6
noncomputable section

def unitSeat (i : Fin 34) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,10,20,21,22,23,24,25,26,27,28,29,32,33,34,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def bankSeat (i : Fin 11) : Fin 45 := ⟨RectangularH3.SmallWide.Split186.Pilot16_78_139_R6.seat i % 45,Nat.mod_lt _ (by decide : 0 < 45)⟩
def maskedTailNat (i : Fin 11) : ℕ := (#[0,1,2,3,4,5,6,7,9,10,11] : Array ℕ)[i.val]!
def middleDecode (s : Fin 45) : Fin 34 ⊕ Fin 11 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inr 9,.inr 10,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33] : Array (Fin 34 ⊕ Fin 11))[s.val]!

theorem seat_readback (s : Fin 45) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,164]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,188,187,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,165]
  | 2 => [26,27,28,29,30,31,32,33,34,35,36,37,38,189,187,188,190,191,192,193,194,195,196,197,198,199,200,201,202,203,166]
  | 3 => [39,40,41,42,43,44,45,46,47,48,49,50,51,190,187,188,189,191,192,193,194,195,196,197,198,199,200,201,202,203,167]
  | 4 => [52,53,54,55,56,57,58,59,60,61,62,63,64,65,191,187,188,189,190,192,193,194,195,196,197,198,199,200,201,202,203]
  | 5 => [66,67,68,69,70,71,72,73,74,75,76,77,78,79,192,187,188,189,190,191,193,194,195,196,197,198,199,200,201,202,203]
  | 6 => [80,81,82,83,84,85,86,87,88,89,90,91,92,93,193,187,188,189,190,191,192,194,195,196,197,198,199,200,201,202,203]
  | 7 => [94,95,96,97,98,99,100,101,102,103,104,105,106,107,194,187,188,189,190,191,192,193,195,196,197,198,199,200,201,202,203]
  | 8 => [108,109,110,111,112,113,114,115,116,117,118,119,120,121,195,187,188,189,190,191,192,193,194,196,197,198,199,200,201,202,203]
  | 9 => [122,123,124,125,126,127,128,129,130,131,132,133,134,135,196,187,188,189,190,191,192,193,194,195,197,198,199,200,201,202,203]
  | 10 => [136,137,138,139,170,171,172,173,174,175,176,177,178,179,197,187,188,189,190,191,192,193,194,195,196,198,199,200,201,202,203]
  | 11 => [447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,198,187,188,189,190,191,192,193,194,195,196,197,149]
  | 12 => [465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,199,187,188,189,190,191,192,193,194,195,196,197,150]
  | 13 => [483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,200,187,188,189,190,191,192,193,194,195,196,197,158]
  | 14 => [501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,201,187,188,189,190,191,192,193,194,195,196,197,159]
  | 15 => [519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,202,187,188,189,190,191,192,193,194,195,196,197,160]
  | 16 => [537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,203,187,188,189,190,191,192,193,194,195,196,197,161]
  | 17 => [555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,204,187,188,189,190,191,192,193,194,195,196,197,162]
  | 18 => [573,574,575,215,205,206,207,208,209,210,211,212,214,147,233,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232]
  | 19 => [576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,216,205,206,207,208,209,210,211,212,214,148]
  | 20 => [596,597,598,599,213,205,206,207,208,209,210,211,212,146,232,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,233]
  | 21 => [614,615,616,617,618,619,620,621,151,152,153,154,155,156,226,217,218,219,220,221,222,223,224,225,227,228,229,230,231,232,233]
  | 22 => [622,623,624,625,626,627,628,629,152,151,153,154,155,156,227,217,218,219,220,221,222,223,224,225,226,228,229,230,231,232,233]
  | 23 => [630,631,632,633,634,635,636,637,153,151,152,154,155,156,228,217,218,219,220,221,222,223,224,225,226,227,229,230,231,232,233]
  | 24 => [638,639,640,641,642,643,644,645,154,151,152,153,155,156,229,217,218,219,220,221,222,223,224,225,226,227,228,230,231,232,233]
  | 25 => [646,647,648,649,650,651,652,653,654,155,151,152,153,154,223,217,218,219,220,221,222,224,225,226,227,228,229,230,231,232,233]
  | 26 => [655,656,657,658,659,660,661,662,663,156,151,152,153,154,224,217,218,219,220,221,222,223,225,226,227,228,229,230,231,232,233]
  | 27 => [664,665,666,667,668,669,670,671,672,157,151,152,153,154,225,217,218,219,220,221,222,223,224,226,227,228,229,230,231,232,233]
  | 28 => [673,674,675,676,677,678,679,680,681,682,683,684,685,140,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233]
  | 29 => [686,687,688,689,690,691,692,693,694,695,696,697,698,141,218,217,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233]
  | 30 => [699,700,701,702,703,704,705,706,707,708,709,710,711,142,219,217,218,220,221,222,223,224,225,226,227,228,229,230,231,232,233]
  | 31 => [712,713,714,715,716,717,718,719,720,721,722,723,724,143,220,217,218,219,221,222,223,224,225,226,227,228,229,230,231,232,233]
  | 32 => [725,726,727,728,729,730,731,732,733,734,735,736,737,144,221,217,218,219,220,222,223,224,225,226,227,228,229,230,231,232,233]
  | 33 => [738,739,740,741,742,743,744,745,746,747,748,749,750,145,222,217,218,219,220,221,223,224,225,226,227,228,229,230,231,232,233]
  | _ => []


abbrev frameR6 : MidFrames 78 mass := catalogFrames massFits massOverlap (6 : Fin 16)

private theorem unitOK (i : Fin 34) : UnitListOK 751 (start 6) (mass 6) 31 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR6 : UnitBlock (I:=Fin 34) (b:=78) (lab roster (6 : Fin 16)) :=
  listedUnitBlock (lab roster 6) (label_readback 6) unitLabel unitOK

def donor (i : Fin 11) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 11) :
    CatalogBankOK (r:=751) (b:=78) (M:=mass) (next:=next) (donor i) (6 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 751 78 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(78-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 11) : (spec i).receiverStart = start 6 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 11) : next (donor i) ≠ 6 := by
  fin_cases i <;> decide +kernel

def catalogBankR6 (i : Fin 11) : CatalogBank roster next frameR6 (6 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 6) (label_readback 6) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR6 : CatalogMiddle roster next frameR6 (6 : Fin 16) (Fin 34) (Fin 11) (Fin 45) where
  unit := unitBlockR6
  bank := catalogBankR6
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

private theorem maskPaint (i : Fin 11) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 6 := by
  fin_cases i <;> decide +kernel

def maskR6 (i : Fin 11) : CatalogMaskTrace (middleR6.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 11) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 45) (i : Fin 11) (h : middleR6.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R6


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R6
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R6
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 31) :
    some (unitBlockR6.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 31, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 11) (j : Fin 31) :
    ((catalogBankR6 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR6 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_78_139_R6.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 45) (j : Fin 31) :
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

theorem tagAgreeR6 (s : Fin 45) (j : Fin 31) : R6.rawTag s j = middleR6.tag s j :=
  rawBands.tag_eq_of_readback 6 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR6.tag middleTagValue s j

#print axioms tagAgreeR6
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R6


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R6
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1678139_receiver6 :
    Nonempty (PairedReceiptCertificate (b:=78) (c:=139) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (6 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR6 tagAgreeR6 maskR6 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1678139_receiver6
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R6
