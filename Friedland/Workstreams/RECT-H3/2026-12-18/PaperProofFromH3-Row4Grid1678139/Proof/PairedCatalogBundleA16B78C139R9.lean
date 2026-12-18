import PairedInputA16B78C139
import PairedInputA16B78C139Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R9
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 45) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 305]
  | 1 => [some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 329,some 328,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344]
  | 2 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 330,some 328,some 329,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344]
  | 3 => [some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 331,some 328,some 329,some 330,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344]
  | 4 => [some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 332,some 328,some 329,some 330,some 331,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344]
  | 5 => [some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 333,some 328,some 329,some 330,some 331,some 332,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344]
  | 6 => [some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 334,some 328,some 329,some 330,some 331,some 332,some 333,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344]
  | 7 => [some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 335,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344]
  | 8 => [some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 336,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344]
  | 9 => [some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 346,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 10 => [some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 347,some 346,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 348,some 346,some 347,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 349,some 346,some 347,some 348,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 350,some 346,some 347,some 348,some 349,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 351,some 346,some 347,some 348,some 349,some 350,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 352,some 346,some 347,some 348,some 349,some 350,some 351,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 357,some 346,some 347,some 348,some 349,some 350,some 351,some 352,none,none,none,none,none,some 304]
  | 17 => [some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 343,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 344,some 301]
  | 18 => [some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 344,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 343,some 302]
  | 19 => [some 278,some 279,some 280,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 345,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 343,some 303]
  | 20 => [some 327,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 337,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 287]
  | 21 => [some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 338,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 288]
  | 22 => [some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 339,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 289]
  | 23 => [some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 340,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 290]
  | 24 => [some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 341,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 299]
  | 25 => [some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 342,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 300]
  | 26 => [some 588,some 589,some 590,some 591,some 592,some 353,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 283,some 369,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 370,some 371,some 372,some 373,some 374]
  | 27 => [some 593,some 594,some 595,some 596,some 597,some 354,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 284,some 370,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 371,some 372,some 373,some 374]
  | 28 => [some 598,some 599,some 600,some 601,some 602,some 355,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 285,some 371,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 372,some 373,some 374]
  | 29 => [some 603,some 604,some 605,some 606,some 607,some 356,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 286,some 372,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 373,some 374]
  | 30 => [some 608,some 609,some 610,some 611,some 306,none,none,none,none,none,none,none,none,none,some 374,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373]
  | 31 => [some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 307,some 306,none,none,none,none,none,none,none,none]
  | 32 => [some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 308,some 306,some 307,none,none,none,none,none,none,none]
  | 33 => [some 654,some 655,some 656,some 657,some 658,some 310,some 306,some 307,some 308,none,none,none,none,none,some 373,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 374]
  | 34 => [some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 361,some 358,some 359,some 360,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | 35 => [some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 292,some 291,some 293,some 294,some 295,some 296,some 297,some 362,some 358,some 359,some 360,some 361,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | 36 => [some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 293,some 291,some 292,some 294,some 295,some 296,some 297,some 363,some 358,some 359,some 360,some 361,some 362,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | 37 => [some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 294,some 291,some 292,some 293,some 295,some 296,some 297,some 364,some 358,some 359,some 360,some 361,some 362,some 363,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | 38 => [some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 295,some 291,some 292,some 293,some 294,some 296,some 297,some 365,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | 39 => [some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 296,some 291,some 292,some 293,some 294,some 295,some 297,some 366,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | 40 => [some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 297,some 291,some 292,some 293,some 294,some 295,some 296,some 367,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | 41 => [some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 298,some 291,some 292,some 293,some 294,some 295,some 296,some 368,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 369,some 370,some 371,some 372,some 373,some 374]
  | 42 => [some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 309,some 306,some 307,some 308,some 360,some 358,some 359,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | 43 => [some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 281,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | 44 => [some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 282,some 359,some 358,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374]
  | _ => []

def thirdLabels (i : Fin 45) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,328,305]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,26,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329,329]
  | 2 => [27,28,29,30,31,32,33,34,35,36,37,38,39,40,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330,330]
  | 3 => [41,42,43,44,45,46,47,48,49,50,51,52,53,54,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331,331]
  | 4 => [55,56,57,58,59,60,61,62,63,64,65,66,67,68,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332,332]
  | 5 => [69,70,71,72,73,74,75,76,77,78,79,80,81,82,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333,333]
  | 6 => [83,84,85,86,87,88,89,90,91,92,93,94,95,96,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334,334]
  | 7 => [97,98,99,100,101,102,103,104,105,106,107,108,109,110,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335,335]
  | 8 => [111,112,113,114,115,116,117,118,119,120,121,122,123,124,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336,336]
  | 9 => [125,126,127,128,129,130,131,132,133,134,135,136,137,138,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346,346]
  | 10 => [139,140,141,142,143,144,145,146,147,148,149,150,151,152,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347,347]
  | 11 => [153,154,155,156,157,158,159,160,161,162,163,164,165,166,348,348,348,348,348,348,348,348,348,348,348,348,348,348,348,348,348]
  | 12 => [167,168,169,170,171,172,173,174,175,176,177,178,179,180,349,349,349,349,349,349,349,349,349,349,349,349,349,349,349,349,349]
  | 13 => [181,182,183,184,185,186,187,188,189,190,191,192,193,194,350,350,350,350,350,350,350,350,350,350,350,350,350,350,350,350,350]
  | 14 => [195,196,197,198,199,200,201,202,203,204,205,206,207,208,351,351,351,351,351,351,351,351,351,351,351,351,351,351,351,351,351]
  | 15 => [209,210,211,212,213,214,215,216,217,218,219,220,221,222,352,352,352,352,352,352,352,352,352,352,352,352,352,352,352,352,352]
  | 16 => [223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,357,357,357,357,357,357,357,357,357,357,357,357,357,304]
  | 17 => [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,343,343,343,343,343,343,343,343,343,343,343,301]
  | 18 => [259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,344,344,344,344,344,344,344,344,344,344,344,302]
  | 19 => [278,279,280,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,345,345,345,345,345,345,345,345,345,345,345,303]
  | 20 => [327,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,337,337,337,337,337,337,337,337,337,337,287]
  | 21 => [488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,338,338,338,338,338,338,338,338,338,338,288]
  | 22 => [508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,339,339,339,339,339,339,339,339,339,339,289]
  | 23 => [528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,340,340,340,340,340,340,340,340,340,340,290]
  | 24 => [548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,341,341,341,341,341,341,341,341,341,341,299]
  | 25 => [568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,342,342,342,342,342,342,342,342,342,342,300]
  | 26 => [588,589,590,591,592,353,353,353,353,353,353,353,353,283,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369,369]
  | 27 => [593,594,595,596,597,354,354,354,354,354,354,354,354,284,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370,370]
  | 28 => [598,599,600,601,602,355,355,355,355,355,355,355,355,285,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371,371]
  | 29 => [603,604,605,606,607,356,356,356,356,356,356,356,356,286,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372,372]
  | 30 => [608,609,610,611,306,306,306,306,306,306,306,306,306,306,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374,374]
  | 31 => [612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,307,307,307,307,307,307,307,307,307,307]
  | 32 => [633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,308,308,308,308,308,308,308,308,308,308]
  | 33 => [654,655,656,657,658,310,310,310,310,310,310,310,310,310,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373,373]
  | 34 => [659,660,661,662,663,664,665,291,291,291,291,291,291,291,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361]
  | 35 => [666,667,668,669,670,671,672,292,292,292,292,292,292,292,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362,362]
  | 36 => [673,674,675,676,677,678,679,293,293,293,293,293,293,293,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363,363]
  | 37 => [680,681,682,683,684,685,686,294,294,294,294,294,294,294,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364,364]
  | 38 => [687,688,689,690,691,692,693,295,295,295,295,295,295,295,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365,365]
  | 39 => [694,695,696,697,698,699,700,296,296,296,296,296,296,296,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366,366]
  | 40 => [701,702,703,704,705,706,707,297,297,297,297,297,297,297,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367,367]
  | 41 => [708,709,710,711,712,713,714,298,298,298,298,298,298,298,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368,368]
  | 42 => [715,716,717,718,719,720,721,722,723,724,309,309,309,309,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360]
  | 43 => [725,726,727,728,729,730,731,732,733,734,735,736,737,281,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358,358]
  | 44 => [738,739,740,741,742,743,744,745,746,747,748,749,750,282,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359,359]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257585083854117998988099584,2515179761186376172892852289,3772769643536111085430513794,5030359524715195967875068099,6287949405893995047089619204,7545539287072794056527991109,10041069207536973340848452038,11318304133284510074358759944,12575898810616768248263512649,13833488692966503160801174154,15091078574145588043245728459,16348668455324387122460279564,17606258336503186131898651469,20101788256967365416219112398,20121438098860784150741320720,21379027980039583160162653265,22636617861218382169583981649,25328334320611115236837631122,23874289195255608277629236629,23894207742397182165995347984,8783167424105991669677896915,17586296592558795292591871240,50283633503008852015431399055,2097511773865,0,0,0,0,0,25151797623575980188085780480,26409387504754774729991210260,27666977310975380066481296725,27666977385933578207269315990,28924567267112377216690648535,30182157148291176226111714775,31439747029469970767676540440,32697336835690576104166626905,36470106553013949426178045658,38985286316542769292061042590,40242876197721282358649157599,41500159050120782643177064480,44015645841239664988403669089,47768765642900939155631655203,50303590449827279365329283494,52818775008338336549745887784,54076364890688357405100255914,864593043310424318977166059] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 139 mass next (9 : Fin 16) :=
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
      (pivotBlock T ((markRows (b:=139) (thirdHead roster next noFixed 9)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 9))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R9


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R9
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 45) : (rawLabels s).length=31 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (9 : Fin 16) 751)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 45) (j : Fin 31) : Option (Fin 751) :=
  rawBands.tag (9 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 78 mass)
    (x : RawVar 751 78 → ℂ) (z : ListOf 751 139) (hx : ChartsAt roster next F x)
    (s : Fin 45) (j : Fin 31) {m : Fin 751} (hm : rawTag s j=some m) :
    box (axis (9 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (9 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R9


namespace RectangularH3.SmallWide.Split186.Pilot16_78_139_R9

def spec (i : Fin 12) : BankSpec :=
  match i.val with
  | 0 => ⟨328,375,422,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[125,126,127,128,129,130,131,132,133,134,135,136,137,138],[]⟩
  | 1 => ⟨328,375,422,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[139,140,141,142,143,144,145,146,147,148,149,150,151,152],[]⟩
  | 2 => ⟨328,375,422,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[153,154,155,156,157,158,159,160,161,162,163,164,165,166],[]⟩
  | 3 => ⟨328,375,422,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15],[167,168,169,170,171,172,173,174,175,176,177,178,179,180],[]⟩
  | 4 => ⟨328,375,422,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15],[181,182,183,184,185,186,187,188,189,190,191,192,193,194],[]⟩
  | 5 => ⟨328,375,422,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15],[195,196,197,198,199,200,201,202,203,204,205,206,207,208],[]⟩
  | 6 => ⟨328,375,422,18,[24,18,19,20,21,22,23],[6,7,8,9,10,11,12,13,14,15],[209,210,211,212,213,214,215,216,217,218,219,220,221,222],[]⟩
  | 7 => ⟨328,375,422,18,[29,18,19,20,21,22,23,24],[11,12,13,14,15],[223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,304],[]⟩
  | 8 => ⟨281,328,422,18,[25],[7,8,9,10,11,12,13,14,15],[608,609,610,611],[46,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]⟩
  | 9 => ⟨281,328,422,18,[26,25],[8,9,10,11,12,13,14,15],[612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632],[]⟩
  | 10 => ⟨281,328,422,18,[27,25,26],[9,10,11,12,13,14,15],[633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653],[]⟩
  | 11 => ⟨281,328,422,18,[29,25,26,27],[11,12,13,14,15],[654,655,656,657,658],[45,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46]⟩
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
  | 7 => [17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,30]
  | 8 => [4,5,6,7,8,9,10,11,12,13,0,1,2,3,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | 9 => [21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 10 => [21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 11 => [5,6,7,8,9,10,11,12,13,0,1,2,3,4,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | _ => []

def rawRow (i : Fin 45) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B78C139.R9.rawLabels i

def donorMass (i : Fin 12) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 12) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 12) : ℕ := (#[7,7,7,7,7,7,7,7,6,6,6,6] : Array ℕ)[i.val]!
def offset (i : Fin 12) : ℕ := (#[0,1,2,3,4,5,6,11,7,8,9,11] : Array ℕ)[i.val]!
def seat (i : Fin 12) : ℕ := (#[9,10,11,12,13,14,15,16,30,31,32,33] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot16_78_139_R9



namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R9
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R9
noncomputable section

def unitSeat (i : Fin 33) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,17,18,19,20,21,22,23,24,25,26,27,28,29,34,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def bankSeat (i : Fin 12) : Fin 45 := ⟨RectangularH3.SmallWide.Split186.Pilot16_78_139_R9.seat i % 45,Nat.mod_lt _ (by decide : 0 < 45)⟩
def maskedTailNat (i : Fin 12) : ℕ := (#[0,1,2,3,4,5,6,11,7,8,9,11] : Array ℕ)[i.val]!
def middleDecode (s : Fin 45) : Fin 33 ⊕ Fin 12 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inr 8,.inr 9,.inr 10,.inr 11,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32] : Array (Fin 33 ⊕ Fin 12))[s.val]!

theorem seat_readback (s : Fin 45) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 33) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,305]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,26,329,328,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344]
  | 2 => [27,28,29,30,31,32,33,34,35,36,37,38,39,40,330,328,329,331,332,333,334,335,336,337,338,339,340,341,342,343,344]
  | 3 => [41,42,43,44,45,46,47,48,49,50,51,52,53,54,331,328,329,330,332,333,334,335,336,337,338,339,340,341,342,343,344]
  | 4 => [55,56,57,58,59,60,61,62,63,64,65,66,67,68,332,328,329,330,331,333,334,335,336,337,338,339,340,341,342,343,344]
  | 5 => [69,70,71,72,73,74,75,76,77,78,79,80,81,82,333,328,329,330,331,332,334,335,336,337,338,339,340,341,342,343,344]
  | 6 => [83,84,85,86,87,88,89,90,91,92,93,94,95,96,334,328,329,330,331,332,333,335,336,337,338,339,340,341,342,343,344]
  | 7 => [97,98,99,100,101,102,103,104,105,106,107,108,109,110,335,328,329,330,331,332,333,334,336,337,338,339,340,341,342,343,344]
  | 8 => [111,112,113,114,115,116,117,118,119,120,121,122,123,124,336,328,329,330,331,332,333,334,335,337,338,339,340,341,342,343,344]
  | 9 => [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,343,328,329,330,331,332,333,334,335,336,344,301]
  | 10 => [259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,344,328,329,330,331,332,333,334,335,336,343,302]
  | 11 => [278,279,280,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,345,328,329,330,331,332,333,334,335,336,343,303]
  | 12 => [327,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,337,328,329,330,331,332,333,334,335,336,287]
  | 13 => [488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,338,328,329,330,331,332,333,334,335,336,288]
  | 14 => [508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,339,328,329,330,331,332,333,334,335,336,289]
  | 15 => [528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,340,328,329,330,331,332,333,334,335,336,290]
  | 16 => [548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,341,328,329,330,331,332,333,334,335,336,299]
  | 17 => [568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,342,328,329,330,331,332,333,334,335,336,300]
  | 18 => [588,589,590,591,592,353,346,347,348,349,350,351,352,283,369,358,359,360,361,362,363,364,365,366,367,368,370,371,372,373,374]
  | 19 => [593,594,595,596,597,354,346,347,348,349,350,351,352,284,370,358,359,360,361,362,363,364,365,366,367,368,369,371,372,373,374]
  | 20 => [598,599,600,601,602,355,346,347,348,349,350,351,352,285,371,358,359,360,361,362,363,364,365,366,367,368,369,370,372,373,374]
  | 21 => [603,604,605,606,607,356,346,347,348,349,350,351,352,286,372,358,359,360,361,362,363,364,365,366,367,368,369,370,371,373,374]
  | 22 => [659,660,661,662,663,664,665,291,292,293,294,295,296,297,361,358,359,360,362,363,364,365,366,367,368,369,370,371,372,373,374]
  | 23 => [666,667,668,669,670,671,672,292,291,293,294,295,296,297,362,358,359,360,361,363,364,365,366,367,368,369,370,371,372,373,374]
  | 24 => [673,674,675,676,677,678,679,293,291,292,294,295,296,297,363,358,359,360,361,362,364,365,366,367,368,369,370,371,372,373,374]
  | 25 => [680,681,682,683,684,685,686,294,291,292,293,295,296,297,364,358,359,360,361,362,363,365,366,367,368,369,370,371,372,373,374]
  | 26 => [687,688,689,690,691,692,693,295,291,292,293,294,296,297,365,358,359,360,361,362,363,364,366,367,368,369,370,371,372,373,374]
  | 27 => [694,695,696,697,698,699,700,296,291,292,293,294,295,297,366,358,359,360,361,362,363,364,365,367,368,369,370,371,372,373,374]
  | 28 => [701,702,703,704,705,706,707,297,291,292,293,294,295,296,367,358,359,360,361,362,363,364,365,366,368,369,370,371,372,373,374]
  | 29 => [708,709,710,711,712,713,714,298,291,292,293,294,295,296,368,358,359,360,361,362,363,364,365,366,367,369,370,371,372,373,374]
  | 30 => [715,716,717,718,719,720,721,722,723,724,309,306,307,308,360,358,359,361,362,363,364,365,366,367,368,369,370,371,372,373,374]
  | 31 => [725,726,727,728,729,730,731,732,733,734,735,736,737,281,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374]
  | 32 => [738,739,740,741,742,743,744,745,746,747,748,749,750,282,359,358,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374]
  | _ => []


abbrev frameR9 : MidFrames 78 mass := catalogFrames massFits massOverlap (9 : Fin 16)

private theorem unitOK (i : Fin 33) : UnitListOK 751 (start 9) (mass 9) 31 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR9 : UnitBlock (I:=Fin 33) (b:=78) (lab roster (9 : Fin 16)) :=
  listedUnitBlock (lab roster 9) (label_readback 9) unitLabel unitOK

def donor (i : Fin 12) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 12) :
    CatalogBankOK (r:=751) (b:=78) (M:=mass) (next:=next) (donor i) (9 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 751 78 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(78-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 12) : (spec i).receiverStart = start 9 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 12) : next (donor i) ≠ 9 := by
  fin_cases i <;> decide +kernel

def catalogBankR9 (i : Fin 12) : CatalogBank roster next frameR9 (9 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 9) (label_readback 9) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR9 : CatalogMiddle roster next frameR9 (9 : Fin 16) (Fin 33) (Fin 12) (Fin 45) where
  unit := unitBlockR9
  bank := catalogBankR9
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

private theorem maskPaint (i : Fin 12) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 9 := by
  fin_cases i <;> decide +kernel

def maskR9 (i : Fin 12) : CatalogMaskTrace (middleR9.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 12) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 45) (i : Fin 12) (h : middleR9.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R9


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R9
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R9
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 33) (j : Fin 31) :
    some (unitBlockR9.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 31, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 12) (j : Fin 31) :
    ((catalogBankR9 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR9 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_78_139_R9.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 45) (j : Fin 31) :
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

theorem tagAgreeR9 (s : Fin 45) (j : Fin 31) : R9.rawTag s j = middleR9.tag s j :=
  rawBands.tag_eq_of_readback 9 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR9.tag middleTagValue s j

#print axioms tagAgreeR9
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R9


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R9
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1678139_receiver9 :
    Nonempty (PairedReceiptCertificate (b:=78) (c:=139) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (9 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR9 tagAgreeR9 maskR9 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1678139_receiver9
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R9
