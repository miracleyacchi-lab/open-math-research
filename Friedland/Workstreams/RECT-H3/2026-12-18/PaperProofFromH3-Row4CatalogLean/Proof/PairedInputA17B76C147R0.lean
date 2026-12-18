import PairedInputA17B76C147

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R0
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 54) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 660]
  | 1 => [some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 705,some 704,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 661]
  | 2 => [some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 706,some 704,some 705,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 662]
  | 3 => [some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 707,some 704,some 705,some 706,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 663]
  | 4 => [some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 708,some 704,some 705,some 706,some 707,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 664]
  | 5 => [some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 709,some 704,some 705,some 706,some 707,some 708,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 665]
  | 6 => [some 106,some 107,some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 710,some 704,some 705,some 706,some 707,some 708,some 709,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 666]
  | 7 => [some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 711,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 667]
  | 8 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 712,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 668]
  | 9 => [some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 713,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 669]
  | 10 => [some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 714,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 686]
  | 11 => [some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 715,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 687]
  | 12 => [some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 716,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 717,some 718,some 719,some 720,some 721,some 722,some 688]
  | 13 => [some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 717,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 718,some 719,some 720,some 721,some 722,some 689]
  | 14 => [some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 718,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 719,some 720,some 721,some 722,some 690]
  | 15 => [some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 733,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 691]
  | 16 => [some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 734,some 733,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 692]
  | 17 => [some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 735,some 733,some 734,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 736,some 733,some 734,some 735,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 737,some 733,some 734,some 735,some 736,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 738,some 733,some 734,some 735,some 736,some 737,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 739,some 733,some 734,some 735,some 736,some 737,some 738,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 740,some 733,some 734,some 735,some 736,some 737,some 738,some 739,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 741,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 719,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 676,some 670,some 671,some 672,some 673,some 674]
  | 25 => [some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 720,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 677,some 670,some 671,some 672,some 673,some 674]
  | 26 => [some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 721,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 678,some 670,some 671,some 672,some 673,some 674]
  | 27 => [some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 722,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 679,some 670,some 671,some 672,some 673,some 674]
  | 28 => [some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 723,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 680,some 670,some 671,some 672,some 673,some 674]
  | 29 => [some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 724,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 681,some 670,some 671,some 672,some 673,some 674]
  | 30 => [some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 725,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 682,some 670,some 671,some 672,some 673,some 674]
  | 31 => [some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 726,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 683,some 670,some 671,some 672,some 673,some 674]
  | 32 => [some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 727,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 684,some 670,some 671,some 672,some 673,some 674]
  | 33 => [some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 728,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 685,some 670,some 671,some 672,some 673,some 674]
  | 34 => [some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 729,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 694,some 693]
  | 35 => [some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 730,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 657]
  | 36 => [some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 731,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 658]
  | 37 => [some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 732,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 659]
  | 38 => [some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 746,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,none,none,none,none,none,some 675,some 670,some 671,some 672,some 673,some 674]
  | 39 => [some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 750,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 746,none,some 674,some 670,some 671,some 672,some 673,some 675]
  | 40 => [some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 747,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 746,some 671,some 670,some 672,some 673,some 674,some 675]
  | 41 => [some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 748,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 746,some 672,some 670,some 671,some 673,some 674,some 675]
  | 42 => [some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 749,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 746,some 673,some 670,some 671,some 672,some 674,some 675]
  | 43 => [some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 742,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 701,some 693,some 695,some 696,some 697,some 698,some 699,some 700,none,none,none]
  | 44 => [some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 743,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 702,some 693,some 695,some 696,some 697,some 698,some 699,some 700,some 701,none,none]
  | 45 => [some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 744,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 703,some 693,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,none]
  | 46 => [some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 745,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 670,some 671,some 672,some 673,some 674,some 675]
  | 47 => [some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 693,none,none,none,none,none,none,none,none,none,none,none]
  | 48 => [some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 695,some 693,none,none,none,none,none,none,none,none,none]
  | 49 => [some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 696,some 693,some 695,none,none,none,none,none,none,none,none]
  | 50 => [some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 697,some 693,some 695,some 696,none,none,none,none,none,none,none]
  | 51 => [some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 698,some 693,some 695,some 696,some 697,none,none,none,none,none,none]
  | 52 => [some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 699,some 693,some 695,some 696,some 697,some 698,none,none,none,none,none]
  | 53 => [some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 700,some 693,some 695,some 696,some 697,some 698,some 699,none,none,none,none]
  | _ => []

def thirdLabels (i : Fin 54) : List ℕ :=
  match i.val with
  | 0 => [46,47,48,49,50,51,52,53,54,55,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,660]
  | 1 => [56,57,58,59,60,61,62,63,64,65,705,705,705,705,705,705,705,705,705,705,705,705,705,705,705,705,705,705,705,661]
  | 2 => [66,67,68,69,70,71,72,73,74,75,706,706,706,706,706,706,706,706,706,706,706,706,706,706,706,706,706,706,706,662]
  | 3 => [76,77,78,79,80,81,82,83,84,85,707,707,707,707,707,707,707,707,707,707,707,707,707,707,707,707,707,707,707,663]
  | 4 => [86,87,88,89,90,91,92,93,94,95,708,708,708,708,708,708,708,708,708,708,708,708,708,708,708,708,708,708,708,664]
  | 5 => [96,97,98,99,100,101,102,103,104,105,709,709,709,709,709,709,709,709,709,709,709,709,709,709,709,709,709,709,709,665]
  | 6 => [106,107,108,109,110,111,112,113,114,115,710,710,710,710,710,710,710,710,710,710,710,710,710,710,710,710,710,710,710,666]
  | 7 => [116,117,118,119,120,121,122,123,124,125,711,711,711,711,711,711,711,711,711,711,711,711,711,711,711,711,711,711,711,667]
  | 8 => [126,127,128,129,130,131,132,133,134,135,712,712,712,712,712,712,712,712,712,712,712,712,712,712,712,712,712,712,712,668]
  | 9 => [136,137,138,139,140,141,142,143,144,145,713,713,713,713,713,713,713,713,713,713,713,713,713,713,713,713,713,713,713,669]
  | 10 => [146,147,148,149,150,151,152,153,154,155,714,714,714,714,714,714,714,714,714,714,714,714,714,714,714,714,714,714,714,686]
  | 11 => [156,157,158,159,160,161,162,163,164,165,715,715,715,715,715,715,715,715,715,715,715,715,715,715,715,715,715,715,715,687]
  | 12 => [166,167,168,169,170,171,172,173,174,175,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,716,688]
  | 13 => [176,177,178,179,180,181,182,183,184,185,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,717,689]
  | 14 => [186,187,188,189,190,191,192,193,194,195,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,718,690]
  | 15 => [196,197,198,199,200,201,202,203,204,205,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,733,691]
  | 16 => [206,207,208,209,210,211,212,213,214,215,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,692]
  | 17 => [216,217,218,219,220,221,222,223,224,225,226,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735]
  | 18 => [227,228,229,230,231,232,233,234,235,236,237,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736]
  | 19 => [238,239,240,241,242,243,244,245,246,247,248,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737]
  | 20 => [249,250,251,252,253,254,255,256,257,258,259,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738]
  | 21 => [260,261,262,263,264,265,266,267,268,269,270,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739]
  | 22 => [271,272,273,274,275,276,277,278,279,280,281,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740]
  | 23 => [282,283,284,285,286,287,288,289,290,291,292,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741]
  | 24 => [293,294,295,296,297,298,299,300,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,719,676,676,676,676,676,676]
  | 25 => [301,302,303,304,305,306,307,308,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,720,677,677,677,677,677,677]
  | 26 => [309,310,311,312,313,314,315,316,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,721,678,678,678,678,678,678]
  | 27 => [317,318,319,320,321,322,323,324,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,722,679,679,679,679,679,679]
  | 28 => [325,326,327,328,329,330,331,332,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,723,680,680,680,680,680,680]
  | 29 => [333,334,335,336,337,338,339,340,724,724,724,724,724,724,724,724,724,724,724,724,724,724,724,724,681,681,681,681,681,681]
  | 30 => [341,342,343,344,345,346,347,348,725,725,725,725,725,725,725,725,725,725,725,725,725,725,725,725,682,682,682,682,682,682]
  | 31 => [349,350,351,352,353,354,355,356,726,726,726,726,726,726,726,726,726,726,726,726,726,726,726,726,683,683,683,683,683,683]
  | 32 => [357,358,359,360,361,362,363,364,727,727,727,727,727,727,727,727,727,727,727,727,727,727,727,727,684,684,684,684,684,684]
  | 33 => [365,366,367,368,369,370,371,372,728,728,728,728,728,728,728,728,728,728,728,728,728,728,728,728,685,685,685,685,685,685]
  | 34 => [373,374,375,376,377,378,379,380,381,382,383,384,729,729,729,729,729,729,729,729,729,729,729,729,729,729,729,729,694,694]
  | 35 => [385,386,387,388,389,390,391,392,393,394,395,396,397,730,730,730,730,730,730,730,730,730,730,730,730,730,730,730,730,657]
  | 36 => [398,399,400,401,402,403,404,405,406,407,408,409,410,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,731,658]
  | 37 => [411,412,413,414,415,416,417,418,419,420,421,422,423,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,732,659]
  | 38 => [424,425,426,427,428,429,430,431,432,746,746,746,746,746,746,746,746,746,746,746,746,746,746,746,675,675,675,675,675,675]
  | 39 => [433,434,435,436,437,438,439,440,441,442,443,444,750,750,750,750,750,750,750,750,750,750,750,750,674,674,674,674,674,674]
  | 40 => [445,446,447,448,449,450,451,452,453,454,455,456,457,747,747,747,747,747,747,747,747,747,747,747,671,671,671,671,671,671]
  | 41 => [458,459,460,461,462,463,464,465,466,467,468,469,470,748,748,748,748,748,748,748,748,748,748,748,672,672,672,672,672,672]
  | 42 => [471,472,473,474,475,476,477,478,479,480,481,482,483,749,749,749,749,749,749,749,749,749,749,749,673,673,673,673,673,673]
  | 43 => [484,485,486,487,488,489,490,491,492,742,742,742,742,742,742,742,742,742,742,701,701,701,701,701,701,701,701,701,701,701]
  | 44 => [493,494,495,496,497,498,499,500,501,743,743,743,743,743,743,743,743,743,743,702,702,702,702,702,702,702,702,702,702,702]
  | 45 => [502,503,504,505,506,507,508,509,510,744,744,744,744,744,744,744,744,744,744,703,703,703,703,703,703,703,703,703,703,703]
  | 46 => [511,512,513,514,515,516,517,518,519,520,521,522,523,524,745,745,745,745,745,745,745,745,745,745,670,670,670,670,670,670]
  | 47 => [525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,693,693,693,693,693,693,693,693,693,693,693,693]
  | 48 => [543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,695,695,695,695,695,695,695,695,695,695,695]
  | 49 => [562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,696,696,696,696,696,696,696,696,696,696,696]
  | 50 => [581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,697,697,697,697,697,697,697,697,697,697,697]
  | 51 => [600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,698,698,698,698,698,698,698,698,698,698,698]
  | 52 => [619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,699,699,699,699,699,699,699,699,699,699,699]
  | 53 => [638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,700,700,700,700,700,700,700,700,700,700,700]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,0,0,1257589881178794541564559360,3772769568578198887475978305,5030359524715196036594544835,7545539287054493715185029445,10060412020650807407643484550,11318308930609186616935219720,13833488618008590962846638665,15091078574145588111965205195,17606258336484885790555689805,20121131070081199483014144910,21379027980039578692305880080,23893900713617596511278404689,25151797623575694245593167059,27647327544040159472746841364,28924567267094076875347682710,31439742232145294225083037143,33954921994502892243925702233,36470101756860490262768367323,38985281519218088281611032413,41500461281575686300453697503,42758055960079166320308263009,45272928693657179671441062114,46530825602444341502639491364,47788415484794357890153863525,50303590449827279366420068838,51561185128312459044931668520,52818775009509558325885704809,55333949974542475404105132714,57829484692331335697768303404,59106719618078872432369396654,60344664454688933717701753839,60364314296582352452223962160,61621904177761151461645294640,62879494058939950471049583729,64137083940118745012631186610,65394673820126326643959479539,66651956673696762831603715380,66652263702476347499330624885,50410129360195148257978370293,13820895639531125906712722089,56571635679471750423580042060,29985346827104712393040339008,21359176574361551177755244185,767260045702874034836161746,0,0,0] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (0 : Fin 17) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 54) : thirdData.check start 798 30 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 54) (j : Fin 30) : Fin 798 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 54) (j : Fin 30) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 54) : (thirdLabels i).length=30 := (thirdChecks i).1

theorem third (T : Fin 93 ⊕ Fin 54 ≃ Fin 147) :
    ∃ q : RawVar 798 147 → ℂ,
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 0)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 0))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R0
