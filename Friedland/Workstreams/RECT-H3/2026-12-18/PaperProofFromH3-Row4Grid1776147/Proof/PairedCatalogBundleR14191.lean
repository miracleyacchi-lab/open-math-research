import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R14
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 522]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 564,some 563,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 523]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 565,some 563,some 564,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 524]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 566,some 563,some 564,some 565,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 525]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 567,some 563,some 564,some 565,some 566,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 526]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 568,some 563,some 564,some 565,some 566,some 567,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 527]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 569,some 563,some 564,some 565,some 566,some 567,some 568,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 528]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 570,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 529]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 571,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 545]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 572,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 546]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 573,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 547]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 574,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 548]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 575,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 576,some 577,some 578,some 579,some 580,some 581,some 549]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 576,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 577,some 578,some 579,some 580,some 581,some 550]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 592,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 551]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 593,some 592,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 552]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 594,some 592,some 593,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 595,some 592,some 593,some 594,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 596,some 592,some 593,some 594,some 595,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 597,some 592,some 593,some 594,some 595,some 596,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 598,some 592,some 593,some 594,some 595,some 596,some 597,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 599,some 592,some 593,some 594,some 595,some 596,some 597,some 598,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 577,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 537,some 530,some 531,some 532,some 533]
  | 23 => [some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 578,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 538,some 530,some 531,some 532,some 533]
  | 24 => [some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 579,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 539,some 530,some 531,some 532,some 533]
  | 25 => [some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 580,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 540,some 530,some 531,some 532,some 533]
  | 26 => [some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 581,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 541,some 530,some 531,some 532,some 533]
  | 27 => [some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 582,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 542,some 530,some 531,some 532,some 533]
  | 28 => [some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 583,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 543,some 530,some 531,some 532,some 533]
  | 29 => [some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 584,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 544,some 530,some 531,some 532,some 533]
  | 30 => [some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 585,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 554,some 553]
  | 31 => [some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 586,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 516]
  | 32 => [some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 587,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 517]
  | 33 => [some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 588,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 518]
  | 34 => [some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 589,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 519]
  | 35 => [some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 590,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 520]
  | 36 => [some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 591,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 521]
  | 37 => [some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 608,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,none,none,some 535,some 530,some 531,some 532,some 533]
  | 38 => [some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 609,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 608,none,some 536,some 530,some 531,some 532,some 533]
  | 39 => [some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 600,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 560,some 553,some 555,some 556,some 557,some 558,some 559,none,none,none]
  | 40 => [some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 601,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 561,some 553,some 555,some 556,some 557,some 558,some 559,some 560,none,none]
  | 41 => [some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 602,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 562,some 553,some 555,some 556,some 557,some 558,some 559,some 560,some 561,none]
  | 42 => [some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 603,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 530,some 531,some 532,some 533,some 534]
  | 43 => [some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 604,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 531,some 530,some 532,some 533,some 534]
  | 44 => [some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 605,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 532,some 530,some 531,some 533,some 534]
  | 45 => [some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 606,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 533,some 530,some 531,some 532,some 534]
  | 46 => [some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 607,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 534,some 530,some 531,some 532,some 533]
  | 47 => [some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 553,none,none,none,none,none,none,none,none,none,none]
  | 48 => [some 515,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 555,some 553,none,none,none,none,none,none,none,none]
  | 49 => [some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 556,some 553,some 555,none,none,none,none,none,none,none]
  | 50 => [some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 557,some 553,some 555,some 556,none,none,none,none,none,none]
  | 51 => [some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 558,some 553,some 555,some 556,some 557,none,none,none,none,none]
  | 52 => [some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 559,some 553,some 555,some 556,some 557,some 558,none,none,none,none]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,563,522]
  | 1 => [9,10,11,12,13,14,15,16,17,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,564,523]
  | 2 => [18,19,20,21,22,23,24,25,26,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,565,524]
  | 3 => [27,28,29,30,31,32,33,34,35,566,566,566,566,566,566,566,566,566,566,566,566,566,566,566,566,566,566,566,525]
  | 4 => [36,37,38,39,40,41,42,43,44,567,567,567,567,567,567,567,567,567,567,567,567,567,567,567,567,567,567,567,526]
  | 5 => [45,46,47,48,49,50,51,52,53,568,568,568,568,568,568,568,568,568,568,568,568,568,568,568,568,568,568,568,527]
  | 6 => [54,55,56,57,58,59,60,61,62,569,569,569,569,569,569,569,569,569,569,569,569,569,569,569,569,569,569,569,528]
  | 7 => [63,64,65,66,67,68,69,70,71,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,529]
  | 8 => [72,73,74,75,76,77,78,79,80,571,571,571,571,571,571,571,571,571,571,571,571,571,571,571,571,571,571,571,545]
  | 9 => [81,82,83,84,85,86,87,88,89,572,572,572,572,572,572,572,572,572,572,572,572,572,572,572,572,572,572,572,546]
  | 10 => [90,91,92,93,94,95,96,97,98,573,573,573,573,573,573,573,573,573,573,573,573,573,573,573,573,573,573,573,547]
  | 11 => [99,100,101,102,103,104,105,106,107,574,574,574,574,574,574,574,574,574,574,574,574,574,574,574,574,574,574,574,548]
  | 12 => [108,109,110,111,112,113,114,115,116,575,575,575,575,575,575,575,575,575,575,575,575,575,575,575,575,575,575,575,549]
  | 13 => [117,118,119,120,121,122,123,124,125,576,576,576,576,576,576,576,576,576,576,576,576,576,576,576,576,576,576,576,550]
  | 14 => [126,127,128,129,130,131,132,133,134,592,592,592,592,592,592,592,592,592,592,592,592,592,592,592,592,592,592,592,551]
  | 15 => [135,136,137,138,139,140,141,142,143,593,593,593,593,593,593,593,593,593,593,593,593,593,593,593,593,593,593,593,552]
  | 16 => [144,145,146,147,148,149,150,151,152,153,594,594,594,594,594,594,594,594,594,594,594,594,594,594,594,594,594,594,594]
  | 17 => [154,155,156,157,158,159,160,161,162,163,595,595,595,595,595,595,595,595,595,595,595,595,595,595,595,595,595,595,595]
  | 18 => [164,165,166,167,168,169,170,171,172,173,596,596,596,596,596,596,596,596,596,596,596,596,596,596,596,596,596,596,596]
  | 19 => [174,175,176,177,178,179,180,181,182,183,597,597,597,597,597,597,597,597,597,597,597,597,597,597,597,597,597,597,597]
  | 20 => [184,185,186,187,188,189,190,191,192,193,598,598,598,598,598,598,598,598,598,598,598,598,598,598,598,598,598,598,598]
  | 21 => [194,195,196,197,198,199,200,201,202,203,599,599,599,599,599,599,599,599,599,599,599,599,599,599,599,599,599,599,599]
  | 22 => [204,205,206,207,208,209,210,211,212,577,577,577,577,577,577,577,577,577,577,577,577,577,577,577,537,537,537,537,537]
  | 23 => [213,214,215,216,217,218,219,220,221,578,578,578,578,578,578,578,578,578,578,578,578,578,578,578,538,538,538,538,538]
  | 24 => [222,223,224,225,226,227,228,229,230,579,579,579,579,579,579,579,579,579,579,579,579,579,579,579,539,539,539,539,539]
  | 25 => [231,232,233,234,235,236,237,238,239,580,580,580,580,580,580,580,580,580,580,580,580,580,580,580,540,540,540,540,540]
  | 26 => [240,241,242,243,244,245,246,247,248,581,581,581,581,581,581,581,581,581,581,581,581,581,581,581,541,541,541,541,541]
  | 27 => [249,250,251,252,253,254,255,256,257,582,582,582,582,582,582,582,582,582,582,582,582,582,582,582,542,542,542,542,542]
  | 28 => [258,259,260,261,262,263,264,265,266,583,583,583,583,583,583,583,583,583,583,583,583,583,583,583,543,543,543,543,543]
  | 29 => [267,268,269,270,271,272,273,274,275,584,584,584,584,584,584,584,584,584,584,584,584,584,584,584,544,544,544,544,544]
  | 30 => [276,277,278,279,280,281,282,283,284,285,286,287,585,585,585,585,585,585,585,585,585,585,585,585,585,585,585,554,554]
  | 31 => [288,289,290,291,292,293,294,295,296,297,298,299,300,586,586,586,586,586,586,586,586,586,586,586,586,586,586,586,516]
  | 32 => [301,302,303,304,305,306,307,308,309,310,311,312,313,587,587,587,587,587,587,587,587,587,587,587,587,587,587,587,517]
  | 33 => [314,315,316,317,318,319,320,321,322,323,324,325,326,588,588,588,588,588,588,588,588,588,588,588,588,588,588,588,518]
  | 34 => [327,328,329,330,331,332,333,334,335,336,337,338,339,589,589,589,589,589,589,589,589,589,589,589,589,589,589,589,519]
  | 35 => [340,341,342,343,344,345,346,347,348,349,350,351,352,590,590,590,590,590,590,590,590,590,590,590,590,590,590,590,520]
  | 36 => [353,354,355,356,357,358,359,360,361,362,363,364,365,591,591,591,591,591,591,591,591,591,591,591,591,591,591,591,521]
  | 37 => [366,367,368,369,370,371,372,373,374,375,376,377,378,608,608,608,608,608,608,608,608,608,608,608,535,535,535,535,535]
  | 38 => [379,380,381,382,383,384,385,386,387,388,389,390,391,609,609,609,609,609,609,609,609,609,609,609,536,536,536,536,536]
  | 39 => [392,393,394,395,396,397,398,399,400,401,600,600,600,600,600,600,600,600,600,560,560,560,560,560,560,560,560,560,560]
  | 40 => [402,403,404,405,406,407,408,409,410,411,601,601,601,601,601,601,601,601,601,561,561,561,561,561,561,561,561,561,561]
  | 41 => [412,413,414,415,416,417,418,419,420,421,602,602,602,602,602,602,602,602,602,562,562,562,562,562,562,562,562,562,562]
  | 42 => [422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,603,603,603,603,603,603,603,603,603,530,530,530,530,530]
  | 43 => [437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,604,604,604,604,604,604,604,604,604,531,531,531,531,531]
  | 44 => [452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,605,605,605,605,605,605,605,605,605,532,532,532,532,532]
  | 45 => [467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,606,606,606,606,606,606,606,606,606,533,533,533,533,533]
  | 46 => [482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,607,607,607,607,607,607,607,607,607,534,534,534,534,534]
  | 47 => [497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,553,553,553,553,553,553,553,553,553,553,553]
  | 48 => [515,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,555,555,555,555,555,555,555,555,555,555]
  | 49 => [722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,556,556,556,556,556,556,556,556,556,556]
  | 50 => [741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,557,557,557,557,557,557,557,557,557,557]
  | 51 => [760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,558,558,558,558,558,558,558,558,558,558]
  | 52 => [779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,559,559,559,559,559,559,559,559,559,559]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681985071509726094,21379027980021282818819687440,23893900713617596511278142545,25151797623575975720569877715,27666977310975380066481296660,30181850119511591558368028054,31439747029469975165723051544,33954926791827287311542494874,36470106553013949427268830939,37727696435363970282639710045,40242871400396887291049408479,41500466078882066969561008160,42758055960079166250515044449,44015645841257965329746372770,46530518574835978680862394659,47788415483623140512060823909,49046005365973156899575196070,51561185053372561245486615015,52818775009509558394605181545,54076364890688357405100255914,55333954771867156414538365675,56591544653045955423959960364,57849134534224754433381297005,59106724415403553442802629614,6267987662425412454429424623,35192554928865538767697387974,65374712057561623802726093341,15071116829999892890684398119,45253273978291069116796204429,57829172790078983257444385742,2469,0,0,0,0,0,60364314296582352452223962160,61621904177761151461645294640,62879494058939950471049583729,64137083940118745012631186610,65394673820126326643959479539,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (14 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 14)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 14))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R14


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R14
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (14 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (14 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (14 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (14 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R14


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R14

def spec (i : Fin 19) : BankSpec :=
  match i.val with
  | 0 => ⟨563,610,657,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[126,127,128,129,130,131,132,133,134,551],[]⟩
  | 1 => ⟨563,610,657,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[135,136,137,138,139,140,141,142,143,552],[]⟩
  | 2 => ⟨563,610,657,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,153],[]⟩
  | 3 => ⟨563,610,657,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[154,155,156,157,158,159,160,161,162,163],[]⟩
  | 4 => ⟨563,610,657,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[164,165,166,167,168,169,170,171,172,173],[]⟩
  | 5 => ⟨563,610,657,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[174,175,176,177,178,179,180,181,182,183],[]⟩
  | 6 => ⟨563,610,657,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[184,185,186,187,188,189,190,191,192,193],[]⟩
  | 7 => ⟨563,610,657,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[194,195,196,197,198,199,200,201,202,203],[]⟩
  | 8 => ⟨563,610,657,29,[45,29,30,31,32,33,34,35,36],[16,17],[366,367,368,369,370,371,372,373,374,375,376,377,378,535,530,531,532,533],[]⟩
  | 9 => ⟨563,610,657,29,[46,29,30,31,32,33,34,35,36,45],[17],[379,380,381,382,383,384,385,386,387,388,389,390,391,536,530,531,532,533],[]⟩
  | 10 => ⟨516,563,657,29,[44,37,39,40,41,42,43],[15,16,17],[392,393,394,395,396,397,398,399,400,401],[37,29,30,31,32,33,34,35,36]⟩
  | 11 => ⟨516,563,657,29,[45,37,39,40,41,42,43,44],[16,17],[402,403,404,405,406,407,408,409,410,411],[38,29,30,31,32,33,34,35,36]⟩
  | 12 => ⟨516,563,657,29,[46,37,39,40,41,42,43,44,45],[17],[412,413,414,415,416,417,418,419,420,421],[39,29,30,31,32,33,34,35,36]⟩
  | 13 => ⟨516,563,657,29,[37],[8,9,10,11,12,13,14,15,16,17],[497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514],[]⟩
  | 14 => ⟨516,563,657,29,[39,37],[10,11,12,13,14,15,16,17],[515,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721],[]⟩
  | 15 => ⟨516,563,657,29,[40,37,39],[11,12,13,14,15,16,17],[722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740],[]⟩
  | 16 => ⟨516,563,657,29,[41,37,39,40],[12,13,14,15,16,17],[741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759],[]⟩
  | 17 => ⟨516,563,657,29,[42,37,39,40,41],[13,14,15,16,17],[760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778],[]⟩
  | 18 => ⟨516,563,657,29,[43,37,39,40,41,42],[14,15,16,17],[779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 19) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [13,14,15,16,17,18,19,20,21,22,23,0,1,2,3,4,5,6,7,8,9,10,11,12,24,25,26,27,28]
  | 9 => [13,14,15,16,17,18,19,20,21,22,23,0,1,2,3,4,5,6,7,8,9,10,11,12,24,25,26,27,28]
  | 10 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 11 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 13 => [18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 14 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 15 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 16 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 17 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 18 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R14.rawLabels i

def donorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 19) : ℕ := (#[12,12,12,12,12,12,12,12,12,12,11,11,11,11,11,11,11,11,11] : Array ℕ)[i.val]!
def offset (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,16,17,15,16,17,8,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 19) : ℕ := (#[14,15,16,17,18,19,20,21,37,38,39,40,41,47,48,49,50,51,52] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R14



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R14
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R14
noncomputable section

def unitSeat (i : Fin 34) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,42,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 19) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R14.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,16,17,15,16,17,8,10,11,12,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 34 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 34 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,522]
  | 1 => [9,10,11,12,13,14,15,16,17,564,563,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,523]
  | 2 => [18,19,20,21,22,23,24,25,26,565,563,564,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,524]
  | 3 => [27,28,29,30,31,32,33,34,35,566,563,564,565,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,525]
  | 4 => [36,37,38,39,40,41,42,43,44,567,563,564,565,566,568,569,570,571,572,573,574,575,576,577,578,579,580,581,526]
  | 5 => [45,46,47,48,49,50,51,52,53,568,563,564,565,566,567,569,570,571,572,573,574,575,576,577,578,579,580,581,527]
  | 6 => [54,55,56,57,58,59,60,61,62,569,563,564,565,566,567,568,570,571,572,573,574,575,576,577,578,579,580,581,528]
  | 7 => [63,64,65,66,67,68,69,70,71,570,563,564,565,566,567,568,569,571,572,573,574,575,576,577,578,579,580,581,529]
  | 8 => [72,73,74,75,76,77,78,79,80,571,563,564,565,566,567,568,569,570,572,573,574,575,576,577,578,579,580,581,545]
  | 9 => [81,82,83,84,85,86,87,88,89,572,563,564,565,566,567,568,569,570,571,573,574,575,576,577,578,579,580,581,546]
  | 10 => [90,91,92,93,94,95,96,97,98,573,563,564,565,566,567,568,569,570,571,572,574,575,576,577,578,579,580,581,547]
  | 11 => [99,100,101,102,103,104,105,106,107,574,563,564,565,566,567,568,569,570,571,572,573,575,576,577,578,579,580,581,548]
  | 12 => [108,109,110,111,112,113,114,115,116,575,563,564,565,566,567,568,569,570,571,572,573,574,576,577,578,579,580,581,549]
  | 13 => [117,118,119,120,121,122,123,124,125,576,563,564,565,566,567,568,569,570,571,572,573,574,575,577,578,579,580,581,550]
  | 14 => [204,205,206,207,208,209,210,211,212,577,563,564,565,566,567,568,569,570,571,572,573,574,575,576,537,530,531,532,533]
  | 15 => [213,214,215,216,217,218,219,220,221,578,563,564,565,566,567,568,569,570,571,572,573,574,575,576,538,530,531,532,533]
  | 16 => [222,223,224,225,226,227,228,229,230,579,563,564,565,566,567,568,569,570,571,572,573,574,575,576,539,530,531,532,533]
  | 17 => [231,232,233,234,235,236,237,238,239,580,563,564,565,566,567,568,569,570,571,572,573,574,575,576,540,530,531,532,533]
  | 18 => [240,241,242,243,244,245,246,247,248,581,563,564,565,566,567,568,569,570,571,572,573,574,575,576,541,530,531,532,533]
  | 19 => [249,250,251,252,253,254,255,256,257,582,563,564,565,566,567,568,569,570,571,572,573,574,575,576,542,530,531,532,533]
  | 20 => [258,259,260,261,262,263,264,265,266,583,563,564,565,566,567,568,569,570,571,572,573,574,575,576,543,530,531,532,533]
  | 21 => [267,268,269,270,271,272,273,274,275,584,563,564,565,566,567,568,569,570,571,572,573,574,575,576,544,530,531,532,533]
  | 22 => [276,277,278,279,280,281,282,283,284,285,286,287,585,563,564,565,566,567,568,569,570,571,572,573,574,575,576,554,553]
  | 23 => [288,289,290,291,292,293,294,295,296,297,298,299,300,586,563,564,565,566,567,568,569,570,571,572,573,574,575,576,516]
  | 24 => [301,302,303,304,305,306,307,308,309,310,311,312,313,587,563,564,565,566,567,568,569,570,571,572,573,574,575,576,517]
  | 25 => [314,315,316,317,318,319,320,321,322,323,324,325,326,588,563,564,565,566,567,568,569,570,571,572,573,574,575,576,518]
  | 26 => [327,328,329,330,331,332,333,334,335,336,337,338,339,589,563,564,565,566,567,568,569,570,571,572,573,574,575,576,519]
  | 27 => [340,341,342,343,344,345,346,347,348,349,350,351,352,590,563,564,565,566,567,568,569,570,571,572,573,574,575,576,520]
  | 28 => [353,354,355,356,357,358,359,360,361,362,363,364,365,591,563,564,565,566,567,568,569,570,571,572,573,574,575,576,521]
  | 29 => [422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,603,592,593,594,595,596,597,598,599,530,531,532,533,534]
  | 30 => [437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,604,592,593,594,595,596,597,598,599,531,530,532,533,534]
  | 31 => [452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,605,592,593,594,595,596,597,598,599,532,530,531,533,534]
  | 32 => [467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,606,592,593,594,595,596,597,598,599,533,530,531,532,534]
  | 33 => [482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,607,592,593,594,595,596,597,598,599,534,530,531,532,533]
  | _ => []


abbrev frameR14 : MidFrames 76 mass := catalogFrames massFits massOverlap (14 : Fin 17)

private theorem unitOK (i : Fin 34) : UnitListOK 798 (start 14) (mass 14) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR14 : UnitBlock (I:=Fin 34) (b:=76) (lab roster (14 : Fin 17)) :=
  listedUnitBlock (lab roster 14) (label_readback 14) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (14 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 14 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 14 := by
  fin_cases i <;> decide +kernel

def catalogBankR14 (i : Fin 19) : CatalogBank roster next frameR14 (14 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 14) (label_readback 14) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR14 : CatalogMiddle roster next frameR14 (14 : Fin 17) (Fin 34) (Fin 19) (Fin 53) where
  unit := unitBlockR14
  bank := catalogBankR14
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

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 14 := by
  fin_cases i <;> decide +kernel

def maskR14 (i : Fin 19) : CatalogMaskTrace (middleR14.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR14.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 19) (h : middleR14.decode s = .inr i)
    (k : Fin (middleR14.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR14.bank i).order (.inl (.inr k))).val]! =
      start (middleR14.bank i).donor + coreWidth (middleR14.bank i).donor
        + (maskR14 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR14.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR14.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR14
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R14


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R14
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R14
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 29) :
    some (unitBlockR14.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 19) (j : Fin 29) :
    ((catalogBankR14 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR14 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R14.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
    (middleR14.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR14,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR14,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR14 (s : Fin 53) (j : Fin 29) : R14.rawTag s j = middleR14.tag s j :=
  rawBands.tag_eq_of_readback 14 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR14.tag middleTagValue s j

#print axioms tagAgreeR14
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R14


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R14
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver14 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (14 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR14 tagAgreeR14 maskR14 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver14
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R14
