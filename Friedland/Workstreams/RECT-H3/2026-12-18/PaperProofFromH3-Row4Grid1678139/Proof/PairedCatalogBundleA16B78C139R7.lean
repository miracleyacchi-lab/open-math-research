import PairedInputA16B78C139
import PairedInputA16B78C139Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R7
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 45) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 210]
  | 1 => [some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 235,some 234,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 211]
  | 2 => [some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 236,some 234,some 235,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 212]
  | 3 => [some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 237,some 234,some 235,some 236,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 4 => [some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 238,some 234,some 235,some 236,some 237,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 5 => [some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 239,some 234,some 235,some 236,some 237,some 238,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 6 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 240,some 234,some 235,some 236,some 237,some 238,some 239,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 7 => [some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 241,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 8 => [some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 242,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 9 => [some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 243,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 244,some 245,some 246,some 247,some 248,some 249,some 250]
  | 10 => [some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 252,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 253,some 252,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 254,some 252,some 253,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 217,some 218,some 219,some 220,some 221,some 222,some 255,some 252,some 253,some 254,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 375,some 376,some 377,some 256,some 252,some 253,some 254,some 255,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 257,some 252,some 253,some 254,some 255,some 256,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 258,some 252,some 253,some 254,some 255,some 256,some 257,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 259,some 252,some 253,some 254,some 255,some 256,some 257,some 258,none,none,none,none,none,none,none,none,none]
  | 18 => [some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 263,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,none,none,none,none,none,some 209]
  | 19 => [some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 249,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 250,some 206]
  | 20 => [some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 250,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 249,some 207]
  | 21 => [some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 251,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 249,some 208]
  | 22 => [some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 244,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 194]
  | 23 => [some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 245,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 195]
  | 24 => [some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 246,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 196]
  | 25 => [some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 247,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 197]
  | 26 => [some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 248,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 205]
  | 27 => [some 585,some 586,some 587,some 588,some 260,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 191,some 279,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 280]
  | 28 => [some 589,some 590,some 591,some 592,some 261,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 192,some 280,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279]
  | 29 => [some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 262,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 193]
  | 30 => [some 614,some 615,some 616,some 617,some 618,some 213,none,none,none,none,none,none,none,none,some 278,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 279,some 280]
  | 31 => [some 619,some 620,some 621,some 622,some 623,some 624,some 215,some 213,none,none,none,none,none,none,some 276,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 277,some 278,some 279,some 280]
  | 32 => [some 625,some 626,some 627,some 628,some 629,some 630,some 216,some 213,some 215,none,none,none,none,none,some 277,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 278,some 279,some 280]
  | 33 => [some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 198,some 199,some 200,some 201,some 202,some 203,some 269,some 264,some 265,some 266,some 267,some 268,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | 34 => [some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 199,some 198,some 200,some 201,some 202,some 203,some 270,some 264,some 265,some 266,some 267,some 268,some 269,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | 35 => [some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 200,some 198,some 199,some 201,some 202,some 203,some 271,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | 36 => [some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 201,some 198,some 199,some 200,some 202,some 203,some 272,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | 37 => [some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 202,some 198,some 199,some 200,some 201,some 203,some 273,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | 38 => [some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 203,some 198,some 199,some 200,some 201,some 202,some 274,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 275,some 276,some 277,some 278,some 279,some 280]
  | 39 => [some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 204,some 198,some 199,some 200,some 201,some 202,some 275,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 276,some 277,some 278,some 279,some 280]
  | 40 => [some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 214,some 213,some 268,some 264,some 265,some 266,some 267,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | 41 => [some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 187,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | 42 => [some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 188,some 265,some 264,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | 43 => [some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 189,some 266,some 264,some 265,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | 44 => [some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 190,some 267,some 264,some 265,some 266,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280]
  | _ => []

def thirdLabels (i : Fin 45) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,210]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,211]
  | 2 => [26,27,28,29,30,31,32,33,34,35,36,37,38,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,212]
  | 3 => [39,40,41,42,43,44,45,46,47,48,49,50,51,52,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237]
  | 4 => [53,54,55,56,57,58,59,60,61,62,63,64,65,66,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238]
  | 5 => [67,68,69,70,71,72,73,74,75,76,77,78,79,80,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239]
  | 6 => [81,82,83,84,85,86,87,88,89,90,91,92,93,94,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240]
  | 7 => [95,96,97,98,99,100,101,102,103,104,105,106,107,108,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241]
  | 8 => [109,110,111,112,113,114,115,116,117,118,119,120,121,122,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242]
  | 9 => [123,124,125,126,127,128,129,130,131,132,133,134,135,136,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243]
  | 10 => [137,138,139,140,141,142,143,144,145,146,147,148,149,150,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252]
  | 11 => [151,152,153,154,155,156,157,158,159,160,161,162,163,164,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253]
  | 12 => [165,166,167,168,169,170,171,172,173,174,175,176,177,178,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254]
  | 13 => [179,180,181,182,183,184,185,186,217,218,219,220,221,222,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255]
  | 14 => [223,224,225,226,227,228,229,230,231,232,233,375,376,377,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256]
  | 15 => [378,379,380,381,382,383,384,385,386,387,388,389,390,391,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257]
  | 16 => [392,393,394,395,396,397,398,399,400,401,402,403,404,405,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258]
  | 17 => [406,407,408,409,410,411,412,413,414,415,416,417,418,419,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259]
  | 18 => [420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,263,263,263,263,263,263,263,263,263,263,263,263,263,263,209]
  | 19 => [436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,249,249,249,249,249,249,249,249,249,249,249,249,206]
  | 20 => [454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,250,250,250,250,250,250,250,250,250,250,250,250,207]
  | 21 => [472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,251,251,251,251,251,251,251,251,251,251,251,251,208]
  | 22 => [490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,244,244,244,244,244,244,244,244,244,244,244,194]
  | 23 => [509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,245,245,245,245,245,245,245,245,245,245,245,195]
  | 24 => [528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,246,246,246,246,246,246,246,246,246,246,246,196]
  | 25 => [547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,247,247,247,247,247,247,247,247,247,247,247,197]
  | 26 => [566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,248,248,248,248,248,248,248,248,248,248,248,205]
  | 27 => [585,586,587,588,260,260,260,260,260,260,260,260,260,191,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279]
  | 28 => [589,590,591,592,261,261,261,261,261,261,261,261,261,192,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280]
  | 29 => [593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,262,262,262,262,262,262,262,262,262,193]
  | 30 => [614,615,616,617,618,213,213,213,213,213,213,213,213,213,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278]
  | 31 => [619,620,621,622,623,624,215,215,215,215,215,215,215,215,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276]
  | 32 => [625,626,627,628,629,630,216,216,216,216,216,216,216,216,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277]
  | 33 => [631,632,633,634,635,636,637,638,198,198,198,198,198,198,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269]
  | 34 => [639,640,641,642,643,644,645,646,199,199,199,199,199,199,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270]
  | 35 => [647,648,649,650,651,652,653,654,200,200,200,200,200,200,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271]
  | 36 => [655,656,657,658,659,660,661,662,201,201,201,201,201,201,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272]
  | 37 => [663,664,665,666,667,668,669,670,202,202,202,202,202,202,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273]
  | 38 => [671,672,673,674,675,676,677,678,203,203,203,203,203,203,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274]
  | 39 => [679,680,681,682,683,684,685,686,204,204,204,204,204,204,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275]
  | 40 => [687,688,689,690,691,692,693,694,695,696,697,698,214,214,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268]
  | 41 => [699,700,701,702,703,704,705,706,707,708,709,710,711,187,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264]
  | 42 => [712,713,714,715,716,717,718,719,720,721,722,723,724,188,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265]
  | 43 => [725,726,727,728,729,730,731,732,733,734,735,736,737,189,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266]
  | 44 => [738,739,740,741,742,743,744,745,746,747,748,749,750,190,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257585083854117998988099584,2515179762339297677499699265,3772769643536396958453735554,5030359524715196037668286659,6287949405893995047106658564,8783479326358174331427119493,10060714252105711064937427399,11318308929437969238842180104,12575898811787704151379841609,13833488692966789033824395914,15091078574145588113038947019,34288662170159016235710595852,25134359272212496446299924316,17586608494615196460262884501,6267987662023095426488001422,16328707610679357132226462150,43995722850500611439652570062,8002143078213988,0,0,0,0,0,18863848217663683822633353216,20121438098860779682884547535,21379027980039583159071867920,22636617861218382169583719505,23894207742397181179005052050,25151797623575980187335865555,26409387504754774729991210260,27666977385915277865926350165,28924562469787696206257415574,28924567267112377216690648535,30182157148291176226111981080,31439747029469975235533309464,32697336910648774243863860825,35212511875681405310530594458,36470106554185171273218643804,38985286315371547445020710749,42738406118185747515992836127,45253585880543345534835501218,47768765642900943553678166308,50283945405258541572520831398,51561185127159537540324821544,52818775009509553927839193705,54076364890688357405100255914,864593043310424318977166059] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 139 mass next (7 : Fin 16) :=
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
      (pivotBlock T ((markRows (b:=139) (thirdHead roster next noFixed 7)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 7))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R7


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R7
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 45) : (rawLabels s).length=31 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (7 : Fin 16) 751)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 45) (j : Fin 31) : Option (Fin 751) :=
  rawBands.tag (7 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 78 mass)
    (x : RawVar 751 78 → ℂ) (z : ListOf 751 139) (hx : ChartsAt roster next F x)
    (s : Fin 45) (j : Fin 31) {m : Fin 751} (hm : rawTag s j=some m) :
    box (axis (7 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (7 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R7


namespace RectangularH3.SmallWide.Split186.Pilot16_78_139_R7

def spec (i : Fin 12) : BankSpec :=
  match i.val with
  | 0 => ⟨234,281,328,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[137,138,139,140,141,142,143,144,145,146,147,148,149,150],[]⟩
  | 1 => ⟨234,281,328,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[151,152,153,154,155,156,157,158,159,160,161,162,163,164],[]⟩
  | 2 => ⟨234,281,328,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[165,166,167,168,169,170,171,172,173,174,175,176,177,178],[]⟩
  | 3 => ⟨234,281,328,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15],[179,180,181,182,183,184,185,186,217,218,219,220,221,222],[]⟩
  | 4 => ⟨234,281,328,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15],[223,224,225,226,227,228,229,230,231,232,233,375,376,377],[]⟩
  | 5 => ⟨234,281,328,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15],[378,379,380,381,382,383,384,385,386,387,388,389,390,391],[]⟩
  | 6 => ⟨234,281,328,18,[24,18,19,20,21,22,23],[6,7,8,9,10,11,12,13,14,15],[392,393,394,395,396,397,398,399,400,401,402,403,404,405],[]⟩
  | 7 => ⟨234,281,328,18,[25,18,19,20,21,22,23,24],[7,8,9,10,11,12,13,14,15],[406,407,408,409,410,411,412,413,414,415,416,417,418,419],[]⟩
  | 8 => ⟨234,281,328,18,[29,18,19,20,21,22,23,24,25],[11,12,13,14,15],[420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,209],[]⟩
  | 9 => ⟨187,234,328,18,[26],[8,9,10,11,12,13,14,15],[614,615,616,617,618],[44,30,31,32,33,34,35,36,37,38,39,40,41,42,43,45,46]⟩
  | 10 => ⟨187,234,328,18,[28,26],[10,11,12,13,14,15],[619,620,621,622,623,624],[42,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46]⟩
  | 11 => ⟨187,234,328,18,[29,26,28],[11,12,13,14,15],[625,626,627,628,629,630],[43,30,31,32,33,34,35,36,37,38,39,40,41,42,44,45,46]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 12) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 6 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 7 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 8 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,30]
  | 9 => [5,6,7,8,9,10,11,12,13,0,1,2,3,4,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | 10 => [6,7,8,9,10,11,12,13,0,1,2,3,4,5,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | 11 => [6,7,8,9,10,11,12,13,0,1,2,3,4,5,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | _ => []

def rawRow (i : Fin 45) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B78C139.R7.rawLabels i

def donorMass (i : Fin 12) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 12) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 12) : ℕ := (#[5,5,5,5,5,5,5,5,5,4,4,4] : Array ℕ)[i.val]!
def offset (i : Fin 12) : ℕ := (#[0,1,2,3,4,5,6,7,11,8,10,11] : Array ℕ)[i.val]!
def seat (i : Fin 12) : ℕ := (#[10,11,12,13,14,15,16,17,18,30,31,32] : Array ℕ)[i.val]!

def rawTag (i : Fin 12) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 45,Nat.mod_lt _ (by decide : 0 < 45)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 12) : BankOK 751 78 (donorMass i) (successorMass i) 47
    (donorMass i-(78-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 12) : (receipt i).length=31 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 12) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 12) : (receipt i).all (fun j => j<31)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 12) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_78_139_R7



namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R7
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R7
noncomputable section

def unitSeat (i : Fin 33) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,9,19,20,21,22,23,24,25,26,27,28,29,33,34,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def bankSeat (i : Fin 12) : Fin 45 := ⟨RectangularH3.SmallWide.Split186.Pilot16_78_139_R7.seat i % 45,Nat.mod_lt _ (by decide : 0 < 45)⟩
def maskedTailNat (i : Fin 12) : ℕ := (#[0,1,2,3,4,5,6,7,11,8,10,11] : Array ℕ)[i.val]!
def middleDecode (s : Fin 45) : Fin 33 ⊕ Fin 12 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inr 9,.inr 10,.inr 11,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32] : Array (Fin 33 ⊕ Fin 12))[s.val]!

theorem seat_readback (s : Fin 45) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 33) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,210]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,235,234,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,211]
  | 2 => [26,27,28,29,30,31,32,33,34,35,36,37,38,236,234,235,237,238,239,240,241,242,243,244,245,246,247,248,249,250,212]
  | 3 => [39,40,41,42,43,44,45,46,47,48,49,50,51,52,237,234,235,236,238,239,240,241,242,243,244,245,246,247,248,249,250]
  | 4 => [53,54,55,56,57,58,59,60,61,62,63,64,65,66,238,234,235,236,237,239,240,241,242,243,244,245,246,247,248,249,250]
  | 5 => [67,68,69,70,71,72,73,74,75,76,77,78,79,80,239,234,235,236,237,238,240,241,242,243,244,245,246,247,248,249,250]
  | 6 => [81,82,83,84,85,86,87,88,89,90,91,92,93,94,240,234,235,236,237,238,239,241,242,243,244,245,246,247,248,249,250]
  | 7 => [95,96,97,98,99,100,101,102,103,104,105,106,107,108,241,234,235,236,237,238,239,240,242,243,244,245,246,247,248,249,250]
  | 8 => [109,110,111,112,113,114,115,116,117,118,119,120,121,122,242,234,235,236,237,238,239,240,241,243,244,245,246,247,248,249,250]
  | 9 => [123,124,125,126,127,128,129,130,131,132,133,134,135,136,243,234,235,236,237,238,239,240,241,242,244,245,246,247,248,249,250]
  | 10 => [436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,249,234,235,236,237,238,239,240,241,242,243,250,206]
  | 11 => [454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,250,234,235,236,237,238,239,240,241,242,243,249,207]
  | 12 => [472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,251,234,235,236,237,238,239,240,241,242,243,249,208]
  | 13 => [490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,244,234,235,236,237,238,239,240,241,242,243,194]
  | 14 => [509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,245,234,235,236,237,238,239,240,241,242,243,195]
  | 15 => [528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,246,234,235,236,237,238,239,240,241,242,243,196]
  | 16 => [547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,247,234,235,236,237,238,239,240,241,242,243,197]
  | 17 => [566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,248,234,235,236,237,238,239,240,241,242,243,205]
  | 18 => [585,586,587,588,260,252,253,254,255,256,257,258,259,191,279,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,280]
  | 19 => [589,590,591,592,261,252,253,254,255,256,257,258,259,192,280,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279]
  | 20 => [593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,262,252,253,254,255,256,257,258,259,193]
  | 21 => [631,632,633,634,635,636,637,638,198,199,200,201,202,203,269,264,265,266,267,268,270,271,272,273,274,275,276,277,278,279,280]
  | 22 => [639,640,641,642,643,644,645,646,199,198,200,201,202,203,270,264,265,266,267,268,269,271,272,273,274,275,276,277,278,279,280]
  | 23 => [647,648,649,650,651,652,653,654,200,198,199,201,202,203,271,264,265,266,267,268,269,270,272,273,274,275,276,277,278,279,280]
  | 24 => [655,656,657,658,659,660,661,662,201,198,199,200,202,203,272,264,265,266,267,268,269,270,271,273,274,275,276,277,278,279,280]
  | 25 => [663,664,665,666,667,668,669,670,202,198,199,200,201,203,273,264,265,266,267,268,269,270,271,272,274,275,276,277,278,279,280]
  | 26 => [671,672,673,674,675,676,677,678,203,198,199,200,201,202,274,264,265,266,267,268,269,270,271,272,273,275,276,277,278,279,280]
  | 27 => [679,680,681,682,683,684,685,686,204,198,199,200,201,202,275,264,265,266,267,268,269,270,271,272,273,274,276,277,278,279,280]
  | 28 => [687,688,689,690,691,692,693,694,695,696,697,698,214,213,268,264,265,266,267,269,270,271,272,273,274,275,276,277,278,279,280]
  | 29 => [699,700,701,702,703,704,705,706,707,708,709,710,711,187,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280]
  | 30 => [712,713,714,715,716,717,718,719,720,721,722,723,724,188,265,264,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280]
  | 31 => [725,726,727,728,729,730,731,732,733,734,735,736,737,189,266,264,265,267,268,269,270,271,272,273,274,275,276,277,278,279,280]
  | 32 => [738,739,740,741,742,743,744,745,746,747,748,749,750,190,267,264,265,266,268,269,270,271,272,273,274,275,276,277,278,279,280]
  | _ => []


abbrev frameR7 : MidFrames 78 mass := catalogFrames massFits massOverlap (7 : Fin 16)

private theorem unitOK (i : Fin 33) : UnitListOK 751 (start 7) (mass 7) 31 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR7 : UnitBlock (I:=Fin 33) (b:=78) (lab roster (7 : Fin 16)) :=
  listedUnitBlock (lab roster 7) (label_readback 7) unitLabel unitOK

def donor (i : Fin 12) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 12) :
    CatalogBankOK (r:=751) (b:=78) (M:=mass) (next:=next) (donor i) (7 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 751 78 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(78-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 12) : (spec i).receiverStart = start 7 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 12) : next (donor i) ≠ 7 := by
  fin_cases i <;> decide +kernel

def catalogBankR7 (i : Fin 12) : CatalogBank roster next frameR7 (7 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 7) (label_readback 7) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR7 : CatalogMiddle roster next frameR7 (7 : Fin 16) (Fin 33) (Fin 12) (Fin 45) where
  unit := unitBlockR7
  bank := catalogBankR7
  decode := middleDecode

private theorem bankCutoff (i : Fin 12) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 12) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 12) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 12) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 12) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 12) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 7 := by
  fin_cases i <;> decide +kernel

def maskR7 (i : Fin 12) : CatalogMaskTrace (middleR7.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR7.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 12) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 45) (i : Fin 12) (h : middleR7.decode s = .inr i)
    (k : Fin (middleR7.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR7.bank i).order (.inl (.inr k))).val]! =
      start (middleR7.bank i).donor + coreWidth (middleR7.bank i).donor
        + (maskR7 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR7.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR7.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR7
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R7


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R7
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R7
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 33) (j : Fin 31) :
    some (unitBlockR7.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 31, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 12) (j : Fin 31) :
    ((catalogBankR7 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR7 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_78_139_R7.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 45) (j : Fin 31) :
    (middleR7.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR7,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR7,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR7 (s : Fin 45) (j : Fin 31) : R7.rawTag s j = middleR7.tag s j :=
  rawBands.tag_eq_of_readback 7 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR7.tag middleTagValue s j

#print axioms tagAgreeR7
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R7


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R7
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1678139_receiver7 :
    Nonempty (PairedReceiptCertificate (b:=78) (c:=139) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (7 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR7 tagAgreeR7 maskR7 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1678139_receiver7
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R7
