import PairedInputA16B81C145
import PairedInputA16B81C145Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R13
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 47) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 1 => [some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 539,some 538,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 2 => [some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 540,some 538,some 539,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 3 => [some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 541,some 538,some 539,some 540,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 4 => [some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 542,some 538,some 539,some 540,some 541,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 5 => [some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 543,some 538,some 539,some 540,some 541,some 542,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 6 => [some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 544,some 538,some 539,some 540,some 541,some 542,some 543,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 7 => [some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 545,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 8 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 556,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 9 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 557,some 556,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 10 => [some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 558,some 556,some 557,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 559,some 556,some 557,some 558,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 560,some 556,some 557,some 558,some 559,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 562,some 556,some 557,some 558,some 559,some 560,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 197,some 198,some 199,some 200,some 546,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 495,some 583,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 584,some 585,some 586]
  | 15 => [some 201,some 202,some 203,some 204,some 547,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 496,some 584,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 585,some 586]
  | 16 => [some 205,some 206,some 207,some 208,some 548,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 507,some 585,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 586]
  | 17 => [some 209,some 210,some 211,some 212,some 549,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 508,some 586,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585]
  | 18 => [some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 550,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 509]
  | 19 => [some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 551,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 510]
  | 20 => [some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 552,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 511]
  | 21 => [some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 553,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 512]
  | 22 => [some 301,some 302,some 303,some 304,some 305,some 554,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 575,some 569,some 570,some 571,some 572,some 573,some 574,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 23 => [some 306,some 307,some 308,some 309,some 310,some 555,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 576,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 24 => [some 311,some 312,some 313,some 314,some 315,some 316,some 563,some 556,some 557,some 558,some 559,some 560,some 562,some 489,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 25 => [some 317,some 318,some 319,some 320,some 321,some 322,some 564,some 556,some 557,some 558,some 559,some 560,some 562,some 490,some 570,some 569,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 26 => [some 323,some 324,some 325,some 326,some 327,some 328,some 565,some 556,some 557,some 558,some 559,some 560,some 562,some 491,some 571,some 569,some 570,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 27 => [some 329,some 330,some 331,some 332,some 333,some 334,some 566,some 556,some 557,some 558,some 559,some 560,some 562,some 492,some 572,some 569,some 570,some 571,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 28 => [some 335,some 336,some 337,some 338,some 339,some 340,some 567,some 556,some 557,some 558,some 559,some 560,some 562,some 493,some 573,some 569,some 570,some 571,some 572,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 29 => [some 341,some 342,some 343,some 344,some 345,some 346,some 568,some 556,some 557,some 558,some 559,some 560,some 562,some 494,some 574,some 569,some 570,some 571,some 572,some 573,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 30 => [some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 561,some 556,some 557,some 558,some 559,some 560,some 500,some 497,some 498,some 499]
  | 31 => [some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 513,none,none,none,none,none,none,none,none,none,none,none]
  | 32 => [some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 514,some 513,none,none,none,none,none,none,none,none,none,none]
  | 33 => [some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 515,some 513,some 514,none,none,none,none,none,none,none,none,none]
  | 34 => [some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 516,some 513,some 514,some 515,none,none,none,none,none,none,none,none]
  | 35 => [some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 517,some 513,some 514,some 515,some 516,none,none,none,none,none,none,none]
  | 36 => [some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 518,some 513,some 514,some 515,some 516,some 517,none,none,none,none,none,none]
  | 37 => [some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 685,some 686,some 519,some 513,some 514,some 515,some 516,some 517,some 518,none,none,none,none,none]
  | 38 => [some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506]
  | 39 => [some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 498,some 497,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506]
  | 40 => [some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 499,some 497,some 498,some 500,some 501,some 502,some 503,some 504,some 505,some 506]
  | 41 => [some 753,some 754,some 755,some 756,some 757,some 501,some 497,some 498,some 499,some 502,some 503,some 504,some 505,some 506,some 577,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 42 => [some 758,some 759,some 760,some 761,some 762,some 502,some 497,some 498,some 499,some 501,some 503,some 504,some 505,some 506,some 578,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 43 => [some 763,some 764,some 765,some 766,some 767,some 503,some 497,some 498,some 499,some 501,some 502,some 504,some 505,some 506,some 579,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 580,some 581,some 582,some 583,some 584,some 585,some 586]
  | 44 => [some 768,some 769,some 770,some 771,some 772,some 504,some 497,some 498,some 499,some 501,some 502,some 503,some 505,some 506,some 580,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 581,some 582,some 583,some 584,some 585,some 586]
  | 45 => [some 773,some 774,some 775,some 776,some 777,some 505,some 497,some 498,some 499,some 501,some 502,some 503,some 504,some 506,some 581,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 582,some 583,some 584,some 585,some 586]
  | 46 => [some 778,some 779,some 780,some 781,some 782,some 506,some 497,some 498,some 499,some 501,some 502,some 503,some 504,some 505,some 582,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 583,some 584,some 585,some 586]
  | _ => []

def thirdLabels (i : Fin 47) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,538,538,538,538,538,538,538,538,538,538,538,538,538,538,538,538,538,538]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,539,539,539,539,539,539,539,539,539,539,539,539,539,539,539,539,539,539]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,540,540,540,540,540,540,540,540,540,540,540,540,540,540,540,540,540,540]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,541,541,541,541,541,541,541,541,541,541,541,541,541,541,541,541,541,541]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542,542]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543,543]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544,544]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545,545]
  | 8 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556,556]
  | 9 => [126,127,128,129,130,131,132,133,134,135,136,137,138,139,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557,557]
  | 10 => [140,141,142,143,144,145,146,147,148,149,150,151,152,153,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558,558]
  | 11 => [154,155,156,157,158,159,160,161,162,163,164,165,166,167,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559,559]
  | 12 => [168,169,170,171,172,173,174,175,176,177,178,179,180,181,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560,560]
  | 13 => [182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562,562]
  | 14 => [197,198,199,200,546,546,546,546,546,546,546,546,546,495,583,583,583,583,583,583,583,583,583,583,583,583,583,583,583,583,583,583]
  | 15 => [201,202,203,204,547,547,547,547,547,547,547,547,547,496,584,584,584,584,584,584,584,584,584,584,584,584,584,584,584,584,584,584]
  | 16 => [205,206,207,208,548,548,548,548,548,548,548,548,548,507,585,585,585,585,585,585,585,585,585,585,585,585,585,585,585,585,585,585]
  | 17 => [209,210,211,212,549,549,549,549,549,549,549,549,549,508,586,586,586,586,586,586,586,586,586,586,586,586,586,586,586,586,586,586]
  | 18 => [213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,550,550,550,550,550,550,550,550,550,509]
  | 19 => [235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,551,551,551,551,551,551,551,551,551,510]
  | 20 => [257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,552,552,552,552,552,552,552,552,552,511]
  | 21 => [279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,553,553,553,553,553,553,553,553,553,512]
  | 22 => [301,302,303,304,305,554,554,554,554,554,554,554,554,554,575,575,575,575,575,575,575,575,575,575,575,575,575,575,575,575,575,575]
  | 23 => [306,307,308,309,310,555,555,555,555,555,555,555,555,555,576,576,576,576,576,576,576,576,576,576,576,576,576,576,576,576,576,576]
  | 24 => [311,312,313,314,315,316,563,563,563,563,563,563,563,489,569,569,569,569,569,569,569,569,569,569,569,569,569,569,569,569,569,569]
  | 25 => [317,318,319,320,321,322,564,564,564,564,564,564,564,490,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570]
  | 26 => [323,324,325,326,327,328,565,565,565,565,565,565,565,491,571,571,571,571,571,571,571,571,571,571,571,571,571,571,571,571,571,571]
  | 27 => [329,330,331,332,333,334,566,566,566,566,566,566,566,492,572,572,572,572,572,572,572,572,572,572,572,572,572,572,572,572,572,572]
  | 28 => [335,336,337,338,339,340,567,567,567,567,567,567,567,493,573,573,573,573,573,573,573,573,573,573,573,573,573,573,573,573,573,573]
  | 29 => [341,342,343,344,345,346,568,568,568,568,568,568,568,494,574,574,574,574,574,574,574,574,574,574,574,574,574,574,574,574,574,574]
  | 30 => [347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,561,561,561,561,561,561,500,500,500,500]
  | 31 => [369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,513,513,513,513,513,513,513,513,513,513,513,513]
  | 32 => [389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,514,514,514,514,514,514,514,514,514,514,514,514]
  | 33 => [409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,515,515,515,515,515,515,515,515,515,515,515,515]
  | 34 => [429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,516,516,516,516,516,516,516,516,516,516,516,516]
  | 35 => [449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,517,517,517,517,517,517,517,517,517,517,517,517]
  | 36 => [469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,518,518,518,518,518,518,518,518,518,518,518,518]
  | 37 => [520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,685,686,519,519,519,519,519,519,519,519,519,519,519,519]
  | 38 => [687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,497,497,497,497,497,497,497,497,497,497]
  | 39 => [709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,498,498,498,498,498,498,498,498,498,498]
  | 40 => [731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,499,499,499,499,499,499,499,499,499,499]
  | 41 => [753,754,755,756,757,501,501,501,501,501,501,501,501,501,577,577,577,577,577,577,577,577,577,577,577,577,577,577,577,577,577,577]
  | 42 => [758,759,760,761,762,502,502,502,502,502,502,502,502,502,578,578,578,578,578,578,578,578,578,578,578,578,578,578,578,578,578,578]
  | 43 => [763,764,765,766,767,503,503,503,503,503,503,503,503,503,579,579,579,579,579,579,579,579,579,579,579,579,579,579,579,579,579,579]
  | 44 => [768,769,770,771,772,504,504,504,504,504,504,504,504,504,580,580,580,580,580,580,580,580,580,580,580,580,580,580,580,580,580,580]
  | 45 => [773,774,775,776,777,505,505,505,505,505,505,505,505,505,581,581,581,581,581,581,581,581,581,581,581,581,581,581,581,581,581,581]
  | 46 => [778,779,780,781,782,506,506,506,506,506,506,506,506,506,582,582,582,582,582,582,582,582,582,582,582,582,582,582,582,582,582,582]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257282852399214341694423040,2515179687399399878054645825,3772769643518096686921031810,5030359524715191569828556995,6287949405893995046015877380,7545539287072794056527728965,8803129168251593065949327750,11318001901829606417065083400,12575898736829791953425306185,13833488692948488762291692170,15091078574145583645199217355,16348668455324387121386537740,20121433301535817197457560397,22636617861218382169566942288,23894207741225959333055505554,23894207742397181179005318355,25151797623575980188426650899,26409387504754779128037721364,27666972588608897196836083029,31439742232145294155289818518,35192866831112667586441614937,37727696434192748436673120028,37727696435363970282639976350,38985286316542769292061308894,40242876197721568301465597919,41500466078900081368070490144,42758051162754485309892073569,42758055960079166320325306530,44015645841257965329746639074,45273235722436764339150928099,17900694062655912457492646180,25131835915738162190331574671,46530825603615563277670942677,6267987662444003277376215397,13813528148152264133871198662,27804214376936948518076077964,19892182861933881943,0,0,0,0,0,47768588141887746237458808832,47788415484794362358010636710,49046005365973161367414925734,50303595245980738530903488999,50303595247151960376853301800,54076364889517135558076701288,903892727078961446661573420] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 145 mass next (13 : Fin 16) :=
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
      (pivotBlock T ((markRows (b:=145) (thirdHead roster next noFixed 13)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 13))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R13


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R13
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 47) : (rawLabels s).length=32 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (13 : Fin 16) 783)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 47) (j : Fin 32) : Option (Fin 783) :=
  rawBands.tag (13 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 81 mass)
    (x : RawVar 783 81 → ℂ) (z : ListOf 783 145) (hx : ChartsAt roster next F x)
    (s : Fin 47) (j : Fin 32) {m : Fin 783} (hm : rawTag s j=some m) :
    box (axis (13 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (13 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R13


namespace RectangularH3.SmallWide.Split186.Pilot16_81_145_R13

def spec (i : Fin 13) : BankSpec :=
  match i.val with
  | 0 => ⟨538,587,636,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[112,113,114,115,116,117,118,119,120,121,122,123,124,125],[]⟩
  | 1 => ⟨538,587,636,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[126,127,128,129,130,131,132,133,134,135,136,137,138,139],[]⟩
  | 2 => ⟨538,587,636,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[140,141,142,143,144,145,146,147,148,149,150,151,152,153],[]⟩
  | 3 => ⟨538,587,636,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[154,155,156,157,158,159,160,161,162,163,164,165,166,167],[]⟩
  | 4 => ⟨538,587,636,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15,16],[168,169,170,171,172,173,174,175,176,177,178,179,180,181],[]⟩
  | 5 => ⟨538,587,636,18,[24,18,19,20,21,22],[6,7,8,9,10,11,12,13,14,15,16],[182,183,184,185,186,187,188,189,190,191,192,193,194,195,196],[]⟩
  | 6 => ⟨489,538,636,18,[24],[6,7,8,9,10,11,12,13,14,15,16],[369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388],[]⟩
  | 7 => ⟨489,538,636,18,[25,24],[7,8,9,10,11,12,13,14,15,16],[389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408],[]⟩
  | 8 => ⟨489,538,636,18,[26,24,25],[8,9,10,11,12,13,14,15,16],[409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428],[]⟩
  | 9 => ⟨489,538,636,18,[27,24,25,26],[9,10,11,12,13,14,15,16],[429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448],[]⟩
  | 10 => ⟨489,538,636,18,[28,24,25,26,27],[10,11,12,13,14,15,16],[449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468],[]⟩
  | 11 => ⟨489,538,636,18,[29,24,25,26,27,28],[11,12,13,14,15,16],[469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488],[]⟩
  | 12 => ⟨489,538,636,18,[31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,30,24,25,26,27,28,29],[12,13,14,15,16],[685,686],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 13) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 6 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 7 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 8 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 9 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 10 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 11 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 12 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,20,21,22,23,24,25,26,27,28,29,30,31,18,19]
  | _ => []

def rawRow (i : Fin 47) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B81C145.R13.rawLabels i

def donorMass (i : Fin 13) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def successorMass (i : Fin 13) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def owner (i : Fin 13) : ℕ := (#[11,11,11,11,11,11,10,10,10,10,10,10,10] : Array ℕ)[i.val]!
def offset (i : Fin 13) : ℕ := (#[0,1,2,3,4,6,6,7,8,9,10,11,12] : Array ℕ)[i.val]!
def seat (i : Fin 13) : ℕ := (#[8,9,10,11,12,13,31,32,33,34,35,36,37] : Array ℕ)[i.val]!

def rawTag (i : Fin 13) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 13) : BankOK 783 81 (donorMass i) (successorMass i) 49
    (donorMass i-(81-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 13) : (receipt i).length=32 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 13) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 13) : (receipt i).all (fun j => j<32)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 13) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_81_145_R13



namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R13
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R13
noncomputable section

def unitSeat (i : Fin 34) : Fin 47 := (#[0,1,2,3,4,5,6,7,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,38,39,40,41,42,43,44,45,46] : Array (Fin 47))[i.val]!
def bankSeat (i : Fin 13) : Fin 47 := ⟨RectangularH3.SmallWide.Split186.Pilot16_81_145_R13.seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩
def maskedTailNat (i : Fin 13) : ℕ := (#[0,1,2,3,4,6,6,7,8,9,10,11,12] : Array ℕ)[i.val]!
def middleDecode (s : Fin 47) : Fin 34 ⊕ Fin 13 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33] : Array (Fin 34 ⊕ Fin 13))[s.val]!

theorem seat_readback (s : Fin 47) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,539,538,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,540,538,539,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,541,538,539,540,542,543,544,545,546,547,548,549,550,551,552,553,554,555]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,542,538,539,540,541,543,544,545,546,547,548,549,550,551,552,553,554,555]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,543,538,539,540,541,542,544,545,546,547,548,549,550,551,552,553,554,555]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,544,538,539,540,541,542,543,545,546,547,548,549,550,551,552,553,554,555]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,545,538,539,540,541,542,543,544,546,547,548,549,550,551,552,553,554,555]
  | 8 => [197,198,199,200,546,538,539,540,541,542,543,544,545,495,583,569,570,571,572,573,574,575,576,577,578,579,580,581,582,584,585,586]
  | 9 => [201,202,203,204,547,538,539,540,541,542,543,544,545,496,584,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,585,586]
  | 10 => [205,206,207,208,548,538,539,540,541,542,543,544,545,507,585,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,586]
  | 11 => [209,210,211,212,549,538,539,540,541,542,543,544,545,508,586,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585]
  | 12 => [213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,550,538,539,540,541,542,543,544,545,509]
  | 13 => [235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,551,538,539,540,541,542,543,544,545,510]
  | 14 => [257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,552,538,539,540,541,542,543,544,545,511]
  | 15 => [279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,553,538,539,540,541,542,543,544,545,512]
  | 16 => [301,302,303,304,305,554,538,539,540,541,542,543,544,545,575,569,570,571,572,573,574,576,577,578,579,580,581,582,583,584,585,586]
  | 17 => [306,307,308,309,310,555,538,539,540,541,542,543,544,545,576,569,570,571,572,573,574,575,577,578,579,580,581,582,583,584,585,586]
  | 18 => [311,312,313,314,315,316,563,556,557,558,559,560,562,489,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586]
  | 19 => [317,318,319,320,321,322,564,556,557,558,559,560,562,490,570,569,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586]
  | 20 => [323,324,325,326,327,328,565,556,557,558,559,560,562,491,571,569,570,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586]
  | 21 => [329,330,331,332,333,334,566,556,557,558,559,560,562,492,572,569,570,571,573,574,575,576,577,578,579,580,581,582,583,584,585,586]
  | 22 => [335,336,337,338,339,340,567,556,557,558,559,560,562,493,573,569,570,571,572,574,575,576,577,578,579,580,581,582,583,584,585,586]
  | 23 => [341,342,343,344,345,346,568,556,557,558,559,560,562,494,574,569,570,571,572,573,575,576,577,578,579,580,581,582,583,584,585,586]
  | 24 => [347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,561,556,557,558,559,560,500,497,498,499]
  | 25 => [687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,497,498,499,500,501,502,503,504,505,506]
  | 26 => [709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,498,497,499,500,501,502,503,504,505,506]
  | 27 => [731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,499,497,498,500,501,502,503,504,505,506]
  | 28 => [753,754,755,756,757,501,497,498,499,502,503,504,505,506,577,569,570,571,572,573,574,575,576,578,579,580,581,582,583,584,585,586]
  | 29 => [758,759,760,761,762,502,497,498,499,501,503,504,505,506,578,569,570,571,572,573,574,575,576,577,579,580,581,582,583,584,585,586]
  | 30 => [763,764,765,766,767,503,497,498,499,501,502,504,505,506,579,569,570,571,572,573,574,575,576,577,578,580,581,582,583,584,585,586]
  | 31 => [768,769,770,771,772,504,497,498,499,501,502,503,505,506,580,569,570,571,572,573,574,575,576,577,578,579,581,582,583,584,585,586]
  | 32 => [773,774,775,776,777,505,497,498,499,501,502,503,504,506,581,569,570,571,572,573,574,575,576,577,578,579,580,582,583,584,585,586]
  | 33 => [778,779,780,781,782,506,497,498,499,501,502,503,504,505,582,569,570,571,572,573,574,575,576,577,578,579,580,581,583,584,585,586]
  | _ => []


abbrev frameR13 : MidFrames 81 mass := catalogFrames massFits massOverlap (13 : Fin 16)

private theorem unitOK (i : Fin 34) : UnitListOK 783 (start 13) (mass 13) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR13 : UnitBlock (I:=Fin 34) (b:=81) (lab roster (13 : Fin 16)) :=
  listedUnitBlock (lab roster 13) (label_readback 13) unitLabel unitOK

def donor (i : Fin 13) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 13) :
    CatalogBankOK (r:=783) (b:=81) (M:=mass) (next:=next) (donor i) (13 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 783 81 (mass (donor i)) (mass (next (donor i))) 49
    (mass (donor i)-(81-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 13) : (spec i).receiverStart = start 13 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 13) : next (donor i) ≠ 13 := by
  fin_cases i <;> decide +kernel

def catalogBankR13 (i : Fin 13) : CatalogBank roster next frameR13 (13 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 13) (label_readback 13) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR13 : CatalogMiddle roster next frameR13 (13 : Fin 16) (Fin 34) (Fin 13) (Fin 47) where
  unit := unitBlockR13
  bank := catalogBankR13
  decode := middleDecode

private theorem bankCutoff (i : Fin 13) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 13) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 13) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 13) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 13) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 13) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 13 := by
  fin_cases i <;> decide +kernel

def maskR13 (i : Fin 13) : CatalogMaskTrace (middleR13.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 13) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 47) (i : Fin 13) (h : middleR13.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R13


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R13
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R13
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 32) :
    some (unitBlockR13.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 13) (j : Fin 32) :
    ((catalogBankR13 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR13 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_81_145_R13.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 47) (j : Fin 32) :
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

theorem tagAgreeR13 (s : Fin 47) (j : Fin 32) : R13.rawTag s j = middleR13.tag s j :=
  rawBands.tag_eq_of_readback 13 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR13.tag middleTagValue s j

#print axioms tagAgreeR13
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R13


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R13
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1681145_receiver13 :
    Nonempty (PairedReceiptCertificate (b:=81) (c:=145) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (13 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR13 tagAgreeR13 maskR13 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1681145_receiver13
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R13
