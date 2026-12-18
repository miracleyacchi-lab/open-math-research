import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R2
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 768,some 767]
  | 1 => [some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 1,some 0,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 769,some 767]
  | 2 => [some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 2,some 0,some 1,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 770,some 767]
  | 3 => [some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 3,some 0,some 1,some 2,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 771,some 767]
  | 4 => [some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 4,some 0,some 1,some 2,some 3,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 772,some 767]
  | 5 => [some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 5,some 0,some 1,some 2,some 3,some 4,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 773,some 767]
  | 6 => [some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 6,some 0,some 1,some 2,some 3,some 4,some 5,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 774,some 767]
  | 7 => [some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 7,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 775,some 767]
  | 8 => [some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 8,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 776,some 767]
  | 9 => [some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 9,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 777,some 767]
  | 10 => [some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 10,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 778,some 767]
  | 11 => [some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 11,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 12,some 13,some 14,some 15,some 16,some 17,some 779,some 767]
  | 12 => [some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 12,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 13,some 14,some 15,some 16,some 17,some 780,some 767]
  | 13 => [some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 13,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 14,some 15,some 16,some 17,some 792,some 791]
  | 14 => [some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 14,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 15,some 16,some 17,some 751]
  | 15 => [some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 15,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 16,some 17,some 752]
  | 16 => [some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 16,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 17,some 753]
  | 17 => [some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 17,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 754]
  | 18 => [some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 18,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 755]
  | 19 => [some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 19,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 756]
  | 20 => [some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 20,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 757]
  | 21 => [some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 21,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 758]
  | 22 => [some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 22,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 759]
  | 23 => [some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 23,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 760]
  | 24 => [some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 24,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 761]
  | 25 => [some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 25,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 762]
  | 26 => [some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 26,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 763]
  | 27 => [some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 27,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 764]
  | 28 => [some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 28,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 765]
  | 29 => [some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 29,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 766]
  | 30 => [some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 30,some 29,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 781]
  | 31 => [some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 31,some 29,some 30,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 782]
  | 32 => [some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 32,some 29,some 30,some 31,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 783]
  | 33 => [some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 33,some 29,some 30,some 31,some 32,none,none,none,none,none,none,none,none,none,none,none,none,none,some 784]
  | 34 => [some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 34,some 29,some 30,some 31,some 32,some 33,none,none,none,none,none,none,none,none,none,none,none,none,some 785]
  | 35 => [some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 35,some 29,some 30,some 31,some 32,some 33,some 34,none,none,none,none,none,none,none,none,none,none,none,some 786]
  | 36 => [some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 36,some 29,some 30,some 31,some 32,some 33,some 34,some 35,none,none,none,none,none,none,none,none,none,none,some 787]
  | 37 => [some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 37,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,none,none,none,none,none,none,none,none,none,some 788]
  | 38 => [some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 38,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,none,none,none,none,none,none,none,none,some 789]
  | 39 => [some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 39,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,none,none,none,none,none,none,none,some 790]
  | 40 => [some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 40,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,none,none,none,none,none,none]
  | 41 => [some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 41,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,none,none,none,none,none]
  | 42 => [some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 42,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,none,none,none,none]
  | 43 => [some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 43,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,none,none,none]
  | 44 => [some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 44,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,none,none]
  | 45 => [some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 45,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,none]
  | 46 => [some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 791,none,none,none,none,none,none,none]
  | 47 => [some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 793,some 791,none,none,none,none,none]
  | 48 => [some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 794,some 791,some 793,none,none,none,none]
  | 49 => [some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 795,some 791,some 793,some 794,none,none,none]
  | 50 => [some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 796,some 791,some 793,some 794,some 795,none,none]
  | 51 => [some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 797,some 791,some 793,some 794,some 795,some 796]
  | 52 => [some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 767,some 768]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [140,141,142,143,144,145,146,147,148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,768,768]
  | 1 => [149,150,151,152,153,154,155,156,157,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,769,769]
  | 2 => [158,159,160,161,162,163,164,165,166,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,770,770]
  | 3 => [167,168,169,170,171,172,173,174,175,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,771,771]
  | 4 => [176,177,178,179,180,181,182,183,184,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,772,772]
  | 5 => [185,186,187,188,189,190,191,192,193,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,773,773]
  | 6 => [194,195,196,197,198,199,200,201,202,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,774,774]
  | 7 => [203,204,205,206,207,208,209,210,211,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,775,775]
  | 8 => [212,213,214,215,216,217,218,219,220,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,776,776]
  | 9 => [221,222,223,224,225,226,227,228,229,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,777,777]
  | 10 => [230,231,232,233,234,235,236,237,238,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,778,778]
  | 11 => [239,240,241,242,243,244,245,246,247,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,779,779]
  | 12 => [248,249,250,251,252,253,254,255,256,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,780,780]
  | 13 => [257,258,259,260,261,262,263,264,265,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,792,792]
  | 14 => [266,267,268,269,270,271,272,273,274,275,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,751]
  | 15 => [276,277,278,279,280,281,282,283,284,285,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,752]
  | 16 => [286,287,288,289,290,291,292,293,294,295,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,753]
  | 17 => [296,297,298,299,300,301,302,303,304,305,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,754]
  | 18 => [306,307,308,309,310,311,312,313,314,315,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,755]
  | 19 => [316,317,318,319,320,321,322,323,324,325,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,756]
  | 20 => [326,327,328,329,330,331,332,333,334,335,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,757]
  | 21 => [336,337,338,339,340,341,342,343,344,345,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,758]
  | 22 => [346,347,348,349,350,351,352,353,354,355,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,759]
  | 23 => [356,357,358,359,360,361,362,363,364,365,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,760]
  | 24 => [366,367,368,369,370,371,372,373,374,375,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,761]
  | 25 => [376,377,378,379,380,381,382,383,384,385,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,762]
  | 26 => [386,387,388,389,390,391,392,393,394,395,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,763]
  | 27 => [396,397,398,399,400,401,402,403,404,405,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,764]
  | 28 => [406,407,408,409,410,411,412,413,414,415,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,765]
  | 29 => [416,417,418,419,420,421,422,423,424,425,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,766]
  | 30 => [426,427,428,429,430,431,432,433,434,435,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,781]
  | 31 => [436,437,438,439,440,441,442,443,444,445,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,782]
  | 32 => [446,447,448,449,450,451,452,453,454,455,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,783]
  | 33 => [456,457,458,459,460,461,462,463,464,465,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,784]
  | 34 => [466,467,468,469,470,471,472,473,474,475,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,785]
  | 35 => [476,477,478,479,480,481,482,483,484,485,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,786]
  | 36 => [486,487,488,489,490,491,492,493,494,495,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,787]
  | 37 => [496,497,498,499,500,501,502,503,504,505,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,788]
  | 38 => [506,507,508,509,510,511,512,513,514,515,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,789]
  | 39 => [516,517,518,519,520,521,522,523,524,525,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,790]
  | 40 => [526,527,528,529,530,531,532,533,534,535,536,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40]
  | 41 => [537,538,539,540,541,542,543,544,545,546,547,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41]
  | 42 => [548,549,550,551,552,553,554,555,556,557,558,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42]
  | 43 => [559,560,561,562,563,564,565,566,567,568,569,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43]
  | 44 => [570,571,572,573,574,575,576,577,578,579,580,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44]
  | 45 => [581,582,583,584,585,586,587,588,589,590,591,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45]
  | 46 => [592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,791,791,791,791,791,791,791,791]
  | 47 => [613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,793,793,793,793,793,793,793]
  | 48 => [635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,794,794,794,794,794,794,794]
  | 49 => [657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,795,795,795,795,795,795,795]
  | 50 => [679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,796,796,796,796,796,796,796]
  | 51 => [701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,797,797,797,797,797,797]
  | 52 => [724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,767,767]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[18843886473536289918948220992,38965324572397074069689541712,13811421608618227588278368,0,0,0,0,0,0,2514872733578013351098712064,3772769643536396958453735554,6287949405893709104273178884,8803129167080371219999514949,11318304133284510074358493639,13813838851073370368021664329,15091078574145583645199217355,17606258336484885790555689804,20121131070081199483014144910,21379027980039578692305880080,23894207667438983038217299025,25151797623575980187335865555,27666977385915277865926350165,30181850119511591558384805270,31439747029469970767676540440,33954926716869375113587959385,35212516673006372262706525915,37727696435345669941297010525,40242569168941983633755465630,41500466078900362843047200800,44015645766299767188958619745,45273235722436764338077186275,47788415484776062016667670885,50303288218372375709126125990,51561185128330473443441150504,54056715048794938670594824809,55333954771848856073195666155,56591544653045955423942921004,57849134534224754433381297070,59106724415403553442785586094,60364314295411130606274149359,60364314296582352452223962160,61621904177761151461645294704,62879494058939950401256365169,64137079142794068470054726834,64137083940118749480487959795,65394673821297548489909026035,18352952328453098043742571828,64942415555496641108048942095,40222832899056295901745913920,15653594276841608713484449] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (2 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 2)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 2))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R2


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R2
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (2 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (2 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (2 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (2 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R2


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R2

def spec (i : Fin 22) : BankSpec :=
  match i.val with
  | 0 => ⟨0,46,93,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[416,417,418,419,420,421,422,423,424,425,766],[]⟩
  | 1 => ⟨0,46,93,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[426,427,428,429,430,431,432,433,434,435,781],[]⟩
  | 2 => ⟨0,46,93,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[436,437,438,439,440,441,442,443,444,445,782],[]⟩
  | 3 => ⟨0,46,93,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[446,447,448,449,450,451,452,453,454,455,783],[]⟩
  | 4 => ⟨0,46,93,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16],[456,457,458,459,460,461,462,463,464,465,784],[]⟩
  | 5 => ⟨0,46,93,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16],[466,467,468,469,470,471,472,473,474,475,785],[]⟩
  | 6 => ⟨0,46,93,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16],[476,477,478,479,480,481,482,483,484,485,786],[]⟩
  | 7 => ⟨0,46,93,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16],[486,487,488,489,490,491,492,493,494,495,787],[]⟩
  | 8 => ⟨0,46,93,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16],[496,497,498,499,500,501,502,503,504,505,788],[]⟩
  | 9 => ⟨0,46,93,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16],[506,507,508,509,510,511,512,513,514,515,789],[]⟩
  | 10 => ⟨0,46,93,29,[39,29,30,31,32,33,34,35,36,37,38],[10,11,12,13,14,15,16],[516,517,518,519,520,521,522,523,524,525,790],[]⟩
  | 11 => ⟨0,46,93,29,[40,29,30,31,32,33,34,35,36,37,38,39],[11,12,13,14,15,16],[526,527,528,529,530,531,532,533,534,535,536],[]⟩
  | 12 => ⟨0,46,93,29,[41,29,30,31,32,33,34,35,36,37,38,39,40],[12,13,14,15,16],[537,538,539,540,541,542,543,544,545,546,547],[]⟩
  | 13 => ⟨0,46,93,29,[42,29,30,31,32,33,34,35,36,37,38,39,40,41],[13,14,15,16],[548,549,550,551,552,553,554,555,556,557,558],[]⟩
  | 14 => ⟨0,46,93,29,[43,29,30,31,32,33,34,35,36,37,38,39,40,41,42],[14,15,16],[559,560,561,562,563,564,565,566,567,568,569],[]⟩
  | 15 => ⟨0,46,93,29,[44,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],[15,16],[570,571,572,573,574,575,576,577,578,579,580],[]⟩
  | 16 => ⟨0,46,93,29,[45,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44],[16],[581,582,583,584,585,586,587,588,589,590,591],[]⟩
  | 17 => ⟨751,0,93,30,[40],[10,11,12,13,14,15,16],[592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612],[]⟩
  | 18 => ⟨751,0,93,30,[42,40],[12,13,14,15,16],[613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634],[]⟩
  | 19 => ⟨751,0,93,30,[43,40,42],[13,14,15,16],[635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656],[]⟩
  | 20 => ⟨751,0,93,30,[44,40,42,43],[14,15,16],[657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678],[]⟩
  | 21 => ⟨751,0,93,30,[45,40,42,43,44],[15,16],[679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 22) : List ℕ :=
  match i.val with
  | 0 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 1 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 2 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 9 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 10 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 11 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 12 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 13 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 14 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 15 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 16 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 17 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 18 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 19 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 20 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 21 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R2.rawLabels i

def donorMass (i : Fin 22) : ℕ := (#[46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 22) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,46,46,46,46,46] : Array ℕ)[i.val]!
def owner (i : Fin 22) : ℕ := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,16,16,16,16] : Array ℕ)[i.val]!
def offset (i : Fin 22) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,10,12,13,14,15] : Array ℕ)[i.val]!
def seat (i : Fin 22) : ℕ := (#[29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50] : Array ℕ)[i.val]!

def rawTag (i : Fin 22) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 22) : BankOK 798 76 (donorMass i) (successorMass i) 47
    (donorMass i-(76-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 22) : (receipt i).length=29 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 22) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 22) : (receipt i).all (fun j => j<29)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 22) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R2



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R2
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R2
noncomputable section

def unitSeat (i : Fin 31) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,51,52] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 22) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R2.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 22) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,10,12,13,14,15] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 31 ⊕ Fin 22 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18,.inr 19,.inr 20,.inr 21,.inl 29,.inl 30] : Array (Fin 31 ⊕ Fin 22))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 31) : List ℕ :=
  match i.val with
  | 0 => [140,141,142,143,144,145,146,147,148,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,768,767]
  | 1 => [149,150,151,152,153,154,155,156,157,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,769,767]
  | 2 => [158,159,160,161,162,163,164,165,166,2,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,770,767]
  | 3 => [167,168,169,170,171,172,173,174,175,3,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,771,767]
  | 4 => [176,177,178,179,180,181,182,183,184,4,0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,772,767]
  | 5 => [185,186,187,188,189,190,191,192,193,5,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,773,767]
  | 6 => [194,195,196,197,198,199,200,201,202,6,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,774,767]
  | 7 => [203,204,205,206,207,208,209,210,211,7,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,775,767]
  | 8 => [212,213,214,215,216,217,218,219,220,8,0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,776,767]
  | 9 => [221,222,223,224,225,226,227,228,229,9,0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,777,767]
  | 10 => [230,231,232,233,234,235,236,237,238,10,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,778,767]
  | 11 => [239,240,241,242,243,244,245,246,247,11,0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,779,767]
  | 12 => [248,249,250,251,252,253,254,255,256,12,0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,780,767]
  | 13 => [257,258,259,260,261,262,263,264,265,13,0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,17,792,791]
  | 14 => [266,267,268,269,270,271,272,273,274,275,14,0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,751]
  | 15 => [276,277,278,279,280,281,282,283,284,285,15,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,752]
  | 16 => [286,287,288,289,290,291,292,293,294,295,16,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,753]
  | 17 => [296,297,298,299,300,301,302,303,304,305,17,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,754]
  | 18 => [306,307,308,309,310,311,312,313,314,315,18,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,755]
  | 19 => [316,317,318,319,320,321,322,323,324,325,19,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,756]
  | 20 => [326,327,328,329,330,331,332,333,334,335,20,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,757]
  | 21 => [336,337,338,339,340,341,342,343,344,345,21,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,758]
  | 22 => [346,347,348,349,350,351,352,353,354,355,22,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,759]
  | 23 => [356,357,358,359,360,361,362,363,364,365,23,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,760]
  | 24 => [366,367,368,369,370,371,372,373,374,375,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,761]
  | 25 => [376,377,378,379,380,381,382,383,384,385,25,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,762]
  | 26 => [386,387,388,389,390,391,392,393,394,395,26,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,763]
  | 27 => [396,397,398,399,400,401,402,403,404,405,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,764]
  | 28 => [406,407,408,409,410,411,412,413,414,415,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,765]
  | 29 => [701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,797,791,793,794,795,796]
  | 30 => [724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,767,768]
  | _ => []


abbrev frameR2 : MidFrames 76 mass := catalogFrames massFits massOverlap (2 : Fin 17)

private theorem unitOK (i : Fin 31) : UnitListOK 798 (start 2) (mass 2) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR2 : UnitBlock (I:=Fin 31) (b:=76) (lab roster (2 : Fin 17)) :=
  listedUnitBlock (lab roster 2) (label_readback 2) unitLabel unitOK

def donor (i : Fin 22) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 22) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (2 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 22) : (spec i).receiverStart = start 2 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 22) : next (donor i) ≠ 2 := by
  fin_cases i <;> decide +kernel

def catalogBankR2 (i : Fin 22) : CatalogBank roster next frameR2 (2 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 2) (label_readback 2) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR2 : CatalogMiddle roster next frameR2 (2 : Fin 17) (Fin 31) (Fin 22) (Fin 53) where
  unit := unitBlockR2
  bank := catalogBankR2
  decode := middleDecode

private theorem bankCutoff (i : Fin 22) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 22) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 22) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 22) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 22) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 22) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 2 := by
  fin_cases i <;> decide +kernel

def maskR2 (i : Fin 22) : CatalogMaskTrace (middleR2.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 22) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 22) (h : middleR2.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R2


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R2
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R2
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 31) (j : Fin 29) :
    some (unitBlockR2.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 22) (j : Fin 29) :
    ((catalogBankR2 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR2 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R2.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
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

theorem tagAgreeR2 (s : Fin 53) (j : Fin 29) : R2.rawTag s j = middleR2.tag s j :=
  rawBands.tag_eq_of_readback 2 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR2.tag middleTagValue s j

#print axioms tagAgreeR2
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R2


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R2
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver2 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (2 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR2 tagAgreeR2 maskR2 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver2
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R2
