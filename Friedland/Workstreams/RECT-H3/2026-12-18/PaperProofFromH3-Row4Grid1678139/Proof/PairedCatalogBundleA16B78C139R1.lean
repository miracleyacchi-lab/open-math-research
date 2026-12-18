import PairedInputA16B78C139
import PairedInputA16B78C139Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R1
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 46) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 679]
  | 1 => [some 107,some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 705,some 704,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 680]
  | 2 => [some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 706,some 704,some 705,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 681]
  | 3 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 707,some 704,some 705,some 706,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719]
  | 4 => [some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 708,some 704,some 705,some 706,some 707,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719]
  | 5 => [some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 709,some 704,some 705,some 706,some 707,some 708,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719]
  | 6 => [some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 710,some 704,some 705,some 706,some 707,some 708,some 709,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719]
  | 7 => [some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 711,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719]
  | 8 => [some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 712,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 713,some 714,some 715,some 716,some 717,some 718,some 719]
  | 9 => [some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 713,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 714,some 715,some 716,some 717,some 718,some 719]
  | 10 => [some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 721,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 722,some 721,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 723,some 721,some 722,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 724,some 721,some 722,some 723,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 725,some 721,some 722,some 723,some 724,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 726,some 721,some 722,some 723,some 724,some 725,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 727,some 721,some 722,some 723,some 724,some 725,some 726,none,none,none,none,none,none,none,none,none]
  | 17 => [some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 728,some 721,some 722,some 723,some 724,some 725,some 726,some 727,none,none,none,none,none,none,none,none]
  | 18 => [some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 729,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,none,none,none,none,none,none,none]
  | 19 => [some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 732,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,none,none,none,none,some 678]
  | 20 => [some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 714,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 659]
  | 21 => [some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 715,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 660]
  | 22 => [some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 716,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 661]
  | 23 => [some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 717,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 662]
  | 24 => [some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 718,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 663]
  | 25 => [some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 719,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 664]
  | 26 => [some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 720,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 675]
  | 27 => [some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 733,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 732,some 676]
  | 28 => [some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 734,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 732,some 677]
  | 29 => [some 562,some 563,some 564,some 565,some 730,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 657,some 750,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749]
  | 30 => [some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 731,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 658]
  | 31 => [some 586,some 587,some 588,some 589,some 590,some 682,none,none,none,none,none,none,none,none,none,some 745,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 746,some 747,some 748,some 749,some 750]
  | 32 => [some 591,some 592,some 593,some 594,some 595,some 683,some 682,none,none,none,none,none,none,none,none,some 746,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 747,some 748,some 749,some 750]
  | 33 => [some 596,some 597,some 598,some 599,some 600,some 684,some 682,some 683,none,none,none,none,none,none,none,some 747,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 748,some 749,some 750]
  | 34 => [some 601,some 602,some 603,some 604,some 605,some 685,some 682,some 683,some 684,none,none,none,none,none,none,some 748,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 749,some 750]
  | 35 => [some 606,some 607,some 608,some 609,some 610,some 686,some 682,some 683,some 684,some 685,none,none,none,none,none,some 749,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 750]
  | 36 => [some 611,some 612,some 613,some 614,some 615,some 616,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 738,some 735,some 736,some 737,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 37 => [some 617,some 618,some 619,some 620,some 621,some 622,some 666,some 665,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 739,some 735,some 736,some 737,some 738,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 38 => [some 623,some 624,some 625,some 626,some 627,some 628,some 667,some 665,some 666,some 668,some 669,some 670,some 671,some 672,some 673,some 740,some 735,some 736,some 737,some 738,some 739,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 39 => [some 629,some 630,some 631,some 632,some 633,some 634,some 668,some 665,some 666,some 667,some 669,some 670,some 671,some 672,some 673,some 741,some 735,some 736,some 737,some 738,some 739,some 740,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 40 => [some 635,some 636,some 637,some 638,some 639,some 640,some 669,some 665,some 666,some 667,some 668,some 670,some 671,some 672,some 673,some 742,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 41 => [some 641,some 642,some 643,some 644,some 645,some 646,some 670,some 665,some 666,some 667,some 668,some 669,some 671,some 672,some 673,some 743,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 42 => [some 647,some 648,some 649,some 650,some 651,some 652,some 671,some 665,some 666,some 667,some 668,some 669,some 670,some 672,some 673,some 744,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 745,some 746,some 747,some 748,some 749,some 750]
  | 43 => [some 653,some 654,some 655,some 656,some 687,some 688,some 689,some 672,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 44 => [some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 673,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 736,some 735,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 45 => [some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 674,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 737,some 735,some 736,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | _ => []

def thirdLabels (i : Fin 46) : List ℕ :=
  match i.val with
  | 0 => [93,94,95,96,97,98,99,100,101,102,103,104,105,106,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,679]
  | 1 => [107,108,109,110,111,112,113,114,115,116,117,118,119,120,705,705,705,705,705,705,705,705,705,705,705,705,705,705,705,705,680]
  | 2 => [121,122,123,124,125,126,127,128,129,130,131,132,133,134,706,706,706,706,706,706,706,706,706,706,706,706,706,706,706,706,681]
  | 3 => [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,707,707,707,707,707,707,707,707,707,707,707,707,707,707,707,707]
  | 4 => [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,708,708,708,708,708,708,708,708,708,708,708,708,708,708,708,708]
  | 5 => [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,709,709,709,709,709,709,709,709,709,709,709,709,709,709,709,709]
  | 6 => [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,710,710,710,710,710,710,710,710,710,710,710,710,710,710,710,710]
  | 7 => [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,711,711,711,711,711,711,711,711,711,711,711,711,711,711,711,711]
  | 8 => [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,712,712,712,712,712,712,712,712,712,712,712,712,712,712,712,712]
  | 9 => [225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,713,713,713,713,713,713,713,713,713,713,713,713,713,713,713,713]
  | 10 => [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721]
  | 11 => [255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722]
  | 12 => [270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723]
  | 13 => [285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,724,724,724,724,724,724,724,724,724,724,724,724,724,724,724,724]
  | 14 => [300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,725,725,725,725,725,725,725,725,725,725,725,725,725,725,725,725]
  | 15 => [315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,726,726,726,726,726,726,726,726,726,726,726,726,726,726,726,726]
  | 16 => [330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,727,727,727,727,727,727,727,727,727,727,727,727,727,727,727,727]
  | 17 => [345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,728,728,728,728,728,728,728,728,728,728,728,728,728,728,728,728]
  | 18 => [360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,729,729,729,729,729,729,729,729,729,729,729,729,729,729,729,729]
  | 19 => [375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,732,732,732,732,732,732,732,732,732,732,732,732,732,732,678]
  | 20 => [391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,714,714,714,714,714,714,714,714,714,714,714,659]
  | 21 => [410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,715,715,715,715,715,715,715,715,715,715,715,660]
  | 22 => [429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,716,716,716,716,716,716,716,716,716,716,716,661]
  | 23 => [448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,717,717,717,717,717,717,717,717,717,717,717,662]
  | 24 => [467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,718,718,718,718,718,718,718,718,718,718,718,663]
  | 25 => [486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,719,719,719,719,719,719,719,719,719,719,719,664]
  | 26 => [505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,720,720,720,720,720,720,720,720,720,720,720,675]
  | 27 => [524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,733,733,733,733,733,733,733,733,733,733,733,676]
  | 28 => [543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,734,734,734,734,734,734,734,734,734,734,734,677]
  | 29 => [562,563,564,565,730,730,730,730,730,730,730,730,730,730,657,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750,750]
  | 30 => [566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,731,731,731,731,731,731,731,731,731,731,658]
  | 31 => [586,587,588,589,590,682,682,682,682,682,682,682,682,682,682,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745,745]
  | 32 => [591,592,593,594,595,683,683,683,683,683,683,683,683,683,683,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746]
  | 33 => [596,597,598,599,600,684,684,684,684,684,684,684,684,684,684,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747,747]
  | 34 => [601,602,603,604,605,685,685,685,685,685,685,685,685,685,685,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748,748]
  | 35 => [606,607,608,609,610,686,686,686,686,686,686,686,686,686,686,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749,749]
  | 36 => [611,612,613,614,615,616,665,665,665,665,665,665,665,665,665,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738]
  | 37 => [617,618,619,620,621,622,666,666,666,666,666,666,666,666,666,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739]
  | 38 => [623,624,625,626,627,628,667,667,667,667,667,667,667,667,667,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740]
  | 39 => [629,630,631,632,633,634,668,668,668,668,668,668,668,668,668,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741]
  | 40 => [635,636,637,638,639,640,669,669,669,669,669,669,669,669,669,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742]
  | 41 => [641,642,643,644,645,646,670,670,670,670,670,670,670,670,670,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743]
  | 42 => [647,648,649,650,651,652,671,671,671,671,671,671,671,671,671,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744,744]
  | 43 => [653,654,655,656,687,688,689,672,672,672,672,672,672,672,672,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735]
  | 44 => [690,691,692,693,694,695,696,673,673,673,673,673,673,673,673,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736]
  | 45 => [697,698,699,700,701,702,703,674,674,674,674,674,674,674,674,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,0,0,0,0,0,1257589880007577163471519744,2515179762357312076009181249,3772769643536396958453735554,5030359524715196036594544835,6287949405893995047089619204,7545539287072794056527728965,8803129168251593065949323654,10060719049430392075370660295,11318308930609191084791992904,13813838851073370369112449674,15090771545366003445329081035,16348663657999706112044090124,17606258261544987991110636365,18863848216510763295370175374,20121438098842483809398354895,21379027980039297217329169424,22636617861218377701727212625,23894207742397181109195056274,25151797623575980118616388819,26409387504736478856505017620,27666972588608897196836083029,27666977385933578207269315990,28924567267112377216690648535,30182157148291176226111976919,31439747029469975234442528280,32697336910648488302121162329,33954926716869375113587959450,35192866831112953529275102939,35212516673006372263797311260,37727696435363970281549190940,40223226355809849225617467294,44015338812478094719185979424,47768765642900657680654940387,50303595245980738530886445478,54076360093363676324873804392,52798813265361003744989407083,53918854252776322890600209195,56591544653045669481126480619,31419785285141276599731888192,53781272678077407102428557978,571682714117390801384655724] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 139 mass next (1 : Fin 16) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 46) : thirdData.check start 751 31 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 46) (j : Fin 31) : Fin 751 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 46) (j : Fin 31) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 46) : (thirdLabels i).length=31 := (thirdChecks i).1

theorem third (T : Fin 93 ⊕ Fin 46 ≃ Fin 139) :
    ∃ q : RawVar 751 139 → ℂ,
      (pivotBlock T ((markRows (b:=139) (thirdHead roster next noFixed 1)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 1))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R1


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R1
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 46) : (rawLabels s).length=31 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (1 : Fin 16) 751)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 46) (j : Fin 31) : Option (Fin 751) :=
  rawBands.tag (1 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 78 mass)
    (x : RawVar 751 78 → ℂ) (z : ListOf 751 139) (hx : ChartsAt roster next F x)
    (s : Fin 46) (j : Fin 31) {m : Fin 751} (hm : rawTag s j=some m) :
    box (axis (1 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (1 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R1


namespace RectangularH3.SmallWide.Split186.Pilot16_78_139_R1

def spec (i : Fin 15) : BankSpec :=
  match i.val with
  | 0 => ⟨704,0,46,17,[17],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[240,241,242,243,244,245,246,247,248,249,250,251,252,253,254],[]⟩
  | 1 => ⟨704,0,46,17,[18,17],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[255,256,257,258,259,260,261,262,263,264,265,266,267,268,269],[]⟩
  | 2 => ⟨704,0,46,17,[19,17,18],[2,3,4,5,6,7,8,9,10,11,12,13,14],[270,271,272,273,274,275,276,277,278,279,280,281,282,283,284],[]⟩
  | 3 => ⟨704,0,46,17,[20,17,18,19],[3,4,5,6,7,8,9,10,11,12,13,14],[285,286,287,288,289,290,291,292,293,294,295,296,297,298,299],[]⟩
  | 4 => ⟨704,0,46,17,[21,17,18,19,20],[4,5,6,7,8,9,10,11,12,13,14],[300,301,302,303,304,305,306,307,308,309,310,311,312,313,314],[]⟩
  | 5 => ⟨704,0,46,17,[22,17,18,19,20,21],[5,6,7,8,9,10,11,12,13,14],[315,316,317,318,319,320,321,322,323,324,325,326,327,328,329],[]⟩
  | 6 => ⟨704,0,46,17,[23,17,18,19,20,21,22],[6,7,8,9,10,11,12,13,14],[330,331,332,333,334,335,336,337,338,339,340,341,342,343,344],[]⟩
  | 7 => ⟨704,0,46,17,[24,17,18,19,20,21,22,23],[7,8,9,10,11,12,13,14],[345,346,347,348,349,350,351,352,353,354,355,356,357,358,359],[]⟩
  | 8 => ⟨704,0,46,17,[25,17,18,19,20,21,22,23,24],[8,9,10,11,12,13,14],[360,361,362,363,364,365,366,367,368,369,370,371,372,373,374],[]⟩
  | 9 => ⟨704,0,46,17,[28,17,18,19,20,21,22,23,24,25],[11,12,13,14],[375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,678],[]⟩
  | 10 => ⟨657,704,46,18,[25],[7,8,9,10,11,12,13,14,15],[586,587,588,589,590],[41,31,32,33,34,35,36,37,38,39,40,42,43,44,45,46]⟩
  | 11 => ⟨657,704,46,18,[26,25],[8,9,10,11,12,13,14,15],[591,592,593,594,595],[42,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46]⟩
  | 12 => ⟨657,704,46,18,[27,25,26],[9,10,11,12,13,14,15],[596,597,598,599,600],[43,31,32,33,34,35,36,37,38,39,40,41,42,44,45,46]⟩
  | 13 => ⟨657,704,46,18,[28,25,26,27],[10,11,12,13,14,15],[601,602,603,604,605],[44,31,32,33,34,35,36,37,38,39,40,41,42,43,45,46]⟩
  | 14 => ⟨657,704,46,18,[29,25,26,27,28],[11,12,13,14,15],[606,607,608,609,610],[45,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 15) : List ℕ :=
  match i.val with
  | 0 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 2 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 3 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 4 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 5 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 6 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 7 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 8 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 9 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,30]
  | 10 => [5,6,7,8,9,10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | 11 => [5,6,7,8,9,10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | 12 => [5,6,7,8,9,10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | 13 => [5,6,7,8,9,10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | 14 => [5,6,7,8,9,10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | _ => []

def rawRow (i : Fin 46) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B78C139.R1.rawLabels i

def donorMass (i : Fin 15) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 15) : ℕ := (#[46,46,46,46,46,46,46,46,46,46,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 15) : ℕ := (#[15,15,15,15,15,15,15,15,15,15,14,14,14,14,14] : Array ℕ)[i.val]!
def offset (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,11,7,8,9,10,11] : Array ℕ)[i.val]!
def seat (i : Fin 15) : ℕ := (#[10,11,12,13,14,15,16,17,18,19,31,32,33,34,35] : Array ℕ)[i.val]!

def rawTag (i : Fin 15) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 46,Nat.mod_lt _ (by decide : 0 < 46)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 15) : BankOK 751 78 (donorMass i) (successorMass i) 47
    (donorMass i-(78-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 15) : (receipt i).length=31 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 15) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 15) : (receipt i).all (fun j => j<31)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 15) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_78_139_R1



namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R1
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R1
noncomputable section

def unitSeat (i : Fin 31) : Fin 46 := (#[0,1,2,3,4,5,6,7,8,9,20,21,22,23,24,25,26,27,28,29,30,36,37,38,39,40,41,42,43,44,45] : Array (Fin 46))[i.val]!
def bankSeat (i : Fin 15) : Fin 46 := ⟨RectangularH3.SmallWide.Split186.Pilot16_78_139_R1.seat i % 46,Nat.mod_lt _ (by decide : 0 < 46)⟩
def maskedTailNat (i : Fin 15) : ℕ := (#[0,1,2,3,4,5,6,7,8,11,7,8,9,10,11] : Array ℕ)[i.val]!
def middleDecode (s : Fin 46) : Fin 31 ⊕ Fin 15 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30] : Array (Fin 31 ⊕ Fin 15))[s.val]!

theorem seat_readback (s : Fin 46) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 31) : List ℕ :=
  match i.val with
  | 0 => [93,94,95,96,97,98,99,100,101,102,103,104,105,106,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,679]
  | 1 => [107,108,109,110,111,112,113,114,115,116,117,118,119,120,705,704,706,707,708,709,710,711,712,713,714,715,716,717,718,719,680]
  | 2 => [121,122,123,124,125,126,127,128,129,130,131,132,133,134,706,704,705,707,708,709,710,711,712,713,714,715,716,717,718,719,681]
  | 3 => [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,707,704,705,706,708,709,710,711,712,713,714,715,716,717,718,719]
  | 4 => [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,708,704,705,706,707,709,710,711,712,713,714,715,716,717,718,719]
  | 5 => [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,709,704,705,706,707,708,710,711,712,713,714,715,716,717,718,719]
  | 6 => [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,710,704,705,706,707,708,709,711,712,713,714,715,716,717,718,719]
  | 7 => [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,711,704,705,706,707,708,709,710,712,713,714,715,716,717,718,719]
  | 8 => [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,712,704,705,706,707,708,709,710,711,713,714,715,716,717,718,719]
  | 9 => [225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,713,704,705,706,707,708,709,710,711,712,714,715,716,717,718,719]
  | 10 => [391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,714,704,705,706,707,708,709,710,711,712,713,659]
  | 11 => [410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,715,704,705,706,707,708,709,710,711,712,713,660]
  | 12 => [429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,716,704,705,706,707,708,709,710,711,712,713,661]
  | 13 => [448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,717,704,705,706,707,708,709,710,711,712,713,662]
  | 14 => [467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,718,704,705,706,707,708,709,710,711,712,713,663]
  | 15 => [486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,719,704,705,706,707,708,709,710,711,712,713,664]
  | 16 => [505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,720,704,705,706,707,708,709,710,711,712,713,675]
  | 17 => [524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,733,721,722,723,724,725,726,727,728,729,732,676]
  | 18 => [543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,734,721,722,723,724,725,726,727,728,729,732,677]
  | 19 => [562,563,564,565,730,721,722,723,724,725,726,727,728,729,657,750,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749]
  | 20 => [566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,731,721,722,723,724,725,726,727,728,729,658]
  | 21 => [611,612,613,614,615,616,665,666,667,668,669,670,671,672,673,738,735,736,737,739,740,741,742,743,744,745,746,747,748,749,750]
  | 22 => [617,618,619,620,621,622,666,665,667,668,669,670,671,672,673,739,735,736,737,738,740,741,742,743,744,745,746,747,748,749,750]
  | 23 => [623,624,625,626,627,628,667,665,666,668,669,670,671,672,673,740,735,736,737,738,739,741,742,743,744,745,746,747,748,749,750]
  | 24 => [629,630,631,632,633,634,668,665,666,667,669,670,671,672,673,741,735,736,737,738,739,740,742,743,744,745,746,747,748,749,750]
  | 25 => [635,636,637,638,639,640,669,665,666,667,668,670,671,672,673,742,735,736,737,738,739,740,741,743,744,745,746,747,748,749,750]
  | 26 => [641,642,643,644,645,646,670,665,666,667,668,669,671,672,673,743,735,736,737,738,739,740,741,742,744,745,746,747,748,749,750]
  | 27 => [647,648,649,650,651,652,671,665,666,667,668,669,670,672,673,744,735,736,737,738,739,740,741,742,743,745,746,747,748,749,750]
  | 28 => [653,654,655,656,687,688,689,672,665,666,667,668,669,670,671,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750]
  | 29 => [690,691,692,693,694,695,696,673,665,666,667,668,669,670,671,736,735,737,738,739,740,741,742,743,744,745,746,747,748,749,750]
  | 30 => [697,698,699,700,701,702,703,674,665,666,667,668,669,670,671,737,735,736,738,739,740,741,742,743,744,745,746,747,748,749,750]
  | _ => []


abbrev frameR1 : MidFrames 78 mass := catalogFrames massFits massOverlap (1 : Fin 16)

private theorem unitOK (i : Fin 31) : UnitListOK 751 (start 1) (mass 1) 31 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR1 : UnitBlock (I:=Fin 31) (b:=78) (lab roster (1 : Fin 16)) :=
  listedUnitBlock (lab roster 1) (label_readback 1) unitLabel unitOK

def donor (i : Fin 15) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 15) :
    CatalogBankOK (r:=751) (b:=78) (M:=mass) (next:=next) (donor i) (1 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 751 78 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(78-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 15) : (spec i).receiverStart = start 1 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 15) : next (donor i) ≠ 1 := by
  fin_cases i <;> decide +kernel

def catalogBankR1 (i : Fin 15) : CatalogBank roster next frameR1 (1 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 1) (label_readback 1) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR1 : CatalogMiddle roster next frameR1 (1 : Fin 16) (Fin 31) (Fin 15) (Fin 46) where
  unit := unitBlockR1
  bank := catalogBankR1
  decode := middleDecode

private theorem bankCutoff (i : Fin 15) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 15) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 15) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 15) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 15) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 15) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 1 := by
  fin_cases i <;> decide +kernel

def maskR1 (i : Fin 15) : CatalogMaskTrace (middleR1.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR1.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 15) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 46) (i : Fin 15) (h : middleR1.decode s = .inr i)
    (k : Fin (middleR1.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR1.bank i).order (.inl (.inr k))).val]! =
      start (middleR1.bank i).donor + coreWidth (middleR1.bank i).donor
        + (maskR1 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR1.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR1.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR1
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R1


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R1
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R1
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 31) (j : Fin 31) :
    some (unitBlockR1.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 31, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 15) (j : Fin 31) :
    ((catalogBankR1 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR1 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_78_139_R1.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 46) (j : Fin 31) :
    (middleR1.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR1,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR1,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR1 (s : Fin 46) (j : Fin 31) : R1.rawTag s j = middleR1.tag s j :=
  rawBands.tag_eq_of_readback 1 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR1.tag middleTagValue s j

#print axioms tagAgreeR1
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R1


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R1
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1678139_receiver1 :
    Nonempty (PairedReceiptCertificate (b:=78) (c:=139) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (1 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR1 tagAgreeR1 maskR1 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1678139_receiver1
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R1
