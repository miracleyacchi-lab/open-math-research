import PairedInputA16B81C145
import PairedInputA16B81C145Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R1
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 48) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 707]
  | 1 => [some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 735,some 734,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 708]
  | 2 => [some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 736,some 734,some 735,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 709]
  | 3 => [some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 737,some 734,some 735,some 736,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 4 => [some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 738,some 734,some 735,some 736,some 737,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 5 => [some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 739,some 734,some 735,some 736,some 737,some 738,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 6 => [some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 740,some 734,some 735,some 736,some 737,some 738,some 739,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 7 => [some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 741,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 8 => [some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 742,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 9 => [some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 743,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 744,some 745,some 746,some 747,some 748,some 749,some 750]
  | 10 => [some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 751,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 752,some 751,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 753,some 751,some 752,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 754,some 751,some 752,some 753,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 755,some 751,some 752,some 753,some 754,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 756,some 751,some 752,some 753,some 754,some 755,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 757,some 751,some 752,some 753,some 754,some 755,some 756,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 758,some 751,some 752,some 753,some 754,some 755,some 756,some 757,none,none,none,none,none,none,none,none,none]
  | 18 => [some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 759,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,none,none,none,none,none,none,none,none]
  | 19 => [some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 760,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,none,none,none,none,none,none,none]
  | 20 => [some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 763,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,none,none,none,none,some 706]
  | 21 => [some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 764,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 763,some 704]
  | 22 => [some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 765,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 763,some 705]
  | 23 => [some 448,some 449,some 450,some 744,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 686,some 782,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781]
  | 24 => [some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 745,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 687]
  | 25 => [some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 746,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 688]
  | 26 => [some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 747,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 689]
  | 27 => [some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 748,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 690]
  | 28 => [some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 749,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 691]
  | 29 => [some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 750,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 692]
  | 30 => [some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 761,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 693]
  | 31 => [some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 762,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 703]
  | 32 => [some 611,some 612,some 613,some 614,some 710,none,none,none,none,none,none,none,none,none,none,some 776,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 777,some 778,some 779,some 780,some 781,some 782]
  | 33 => [some 615,some 616,some 617,some 618,some 711,some 710,none,none,none,none,none,none,none,none,none,some 777,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 778,some 779,some 780,some 781,some 782]
  | 34 => [some 619,some 620,some 621,some 622,some 712,some 710,some 711,none,none,none,none,none,none,none,none,some 778,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 779,some 780,some 781,some 782]
  | 35 => [some 623,some 624,some 625,some 626,some 713,some 710,some 711,some 712,none,none,none,none,none,none,none,some 779,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 780,some 781,some 782]
  | 36 => [some 627,some 628,some 629,some 630,some 714,some 710,some 711,some 712,some 713,none,none,none,none,none,none,some 780,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 781,some 782]
  | 37 => [some 631,some 632,some 633,some 634,some 715,some 710,some 711,some 712,some 713,some 714,none,none,none,none,none,some 781,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 782]
  | 38 => [some 635,some 636,some 637,some 638,some 639,some 640,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 767,some 766,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | 39 => [some 641,some 642,some 643,some 644,some 645,some 646,some 695,some 694,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 768,some 766,some 767,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | 40 => [some 647,some 648,some 649,some 650,some 651,some 652,some 696,some 694,some 695,some 697,some 698,some 699,some 700,some 701,some 702,some 769,some 766,some 767,some 768,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | 41 => [some 653,some 654,some 655,some 656,some 657,some 658,some 697,some 694,some 695,some 696,some 698,some 699,some 700,some 701,some 702,some 770,some 766,some 767,some 768,some 769,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | 42 => [some 659,some 660,some 661,some 662,some 663,some 664,some 698,some 694,some 695,some 696,some 697,some 699,some 700,some 701,some 702,some 771,some 766,some 767,some 768,some 769,some 770,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | 43 => [some 665,some 666,some 667,some 668,some 669,some 670,some 699,some 694,some 695,some 696,some 697,some 698,some 700,some 701,some 702,some 772,some 766,some 767,some 768,some 769,some 770,some 771,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | 44 => [some 671,some 672,some 673,some 674,some 675,some 676,some 700,some 694,some 695,some 696,some 697,some 698,some 699,some 701,some 702,some 773,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | 45 => [some 677,some 678,some 679,some 680,some 681,some 682,some 701,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 702,some 774,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | 46 => [some 683,some 684,some 716,some 717,some 718,some 719,some 702,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 775,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | 47 => [some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 685,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782]
  | _ => []

def thirdLabels (i : Fin 48) : List ℕ :=
  match i.val with
  | 0 => [97,98,99,100,101,102,103,104,105,106,107,108,109,110,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,734,707]
  | 1 => [111,112,113,114,115,116,117,118,119,120,121,122,123,124,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,735,708]
  | 2 => [125,126,127,128,129,130,131,132,133,134,135,136,137,138,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,736,709]
  | 3 => [139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737,737]
  | 4 => [154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738,738]
  | 5 => [169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739,739]
  | 6 => [184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740,740]
  | 7 => [199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741]
  | 8 => [214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742,742]
  | 9 => [229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743,743]
  | 10 => [244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751]
  | 11 => [259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752]
  | 12 => [274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753]
  | 13 => [289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754]
  | 14 => [304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,755,755,755,755,755,755,755,755,755,755,755,755,755,755,755,755,755]
  | 15 => [319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,756,756,756,756,756,756,756,756,756,756,756,756,756,756,756,756,756]
  | 16 => [334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,757,757,757,757,757,757,757,757,757,757,757,757,757,757,757,757,757]
  | 17 => [349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,758,758,758,758,758,758,758,758,758,758,758,758,758,758,758,758,758]
  | 18 => [364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,759,759,759,759,759,759,759,759,759,759,759,759,759,759,759,759,759]
  | 19 => [379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,760,760,760,760,760,760,760,760,760,760,760,760,760,760,760,760,760]
  | 20 => [394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,706]
  | 21 => [410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,764,764,764,764,764,764,764,764,764,764,764,764,704]
  | 22 => [429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,765,765,765,765,765,765,765,765,765,765,765,765,705]
  | 23 => [448,449,450,744,744,744,744,744,744,744,744,744,744,744,686,782,782,782,782,782,782,782,782,782,782,782,782,782,782,782,782,782]
  | 24 => [451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,745,745,745,745,745,745,745,745,745,745,745,687]
  | 25 => [471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,746,746,746,746,746,746,746,746,746,746,746,688]
  | 26 => [491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,747,747,747,747,747,747,747,747,747,747,747,689]
  | 27 => [511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,748,748,748,748,748,748,748,748,748,748,748,690]
  | 28 => [531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,749,749,749,749,749,749,749,749,749,749,749,691]
  | 29 => [551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,750,750,750,750,750,750,750,750,750,750,750,692]
  | 30 => [571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,761,761,761,761,761,761,761,761,761,761,761,693]
  | 31 => [591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,762,762,762,762,762,762,762,762,762,762,762,703]
  | 32 => [611,612,613,614,710,710,710,710,710,710,710,710,710,710,710,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776]
  | 33 => [615,616,617,618,711,711,711,711,711,711,711,711,711,711,711,777,777,777,777,777,777,777,777,777,777,777,777,777,777,777,777,777]
  | 34 => [619,620,621,622,712,712,712,712,712,712,712,712,712,712,712,778,778,778,778,778,778,778,778,778,778,778,778,778,778,778,778,778]
  | 35 => [623,624,625,626,713,713,713,713,713,713,713,713,713,713,713,779,779,779,779,779,779,779,779,779,779,779,779,779,779,779,779,779]
  | 36 => [627,628,629,630,714,714,714,714,714,714,714,714,714,714,714,780,780,780,780,780,780,780,780,780,780,780,780,780,780,780,780,780]
  | 37 => [631,632,633,634,715,715,715,715,715,715,715,715,715,715,715,781,781,781,781,781,781,781,781,781,781,781,781,781,781,781,781,781]
  | 38 => [635,636,637,638,639,640,694,694,694,694,694,694,694,694,694,767,767,767,767,767,767,767,767,767,767,767,767,767,767,767,767,767]
  | 39 => [641,642,643,644,645,646,695,695,695,695,695,695,695,695,695,768,768,768,768,768,768,768,768,768,768,768,768,768,768,768,768,768]
  | 40 => [647,648,649,650,651,652,696,696,696,696,696,696,696,696,696,769,769,769,769,769,769,769,769,769,769,769,769,769,769,769,769,769]
  | 41 => [653,654,655,656,657,658,697,697,697,697,697,697,697,697,697,770,770,770,770,770,770,770,770,770,770,770,770,770,770,770,770,770]
  | 42 => [659,660,661,662,663,664,698,698,698,698,698,698,698,698,698,771,771,771,771,771,771,771,771,771,771,771,771,771,771,771,771,771]
  | 43 => [665,666,667,668,669,670,699,699,699,699,699,699,699,699,699,772,772,772,772,772,772,772,772,772,772,772,772,772,772,772,772,772]
  | 44 => [671,672,673,674,675,676,700,700,700,700,700,700,700,700,700,773,773,773,773,773,773,773,773,773,773,773,773,773,773,773,773,773]
  | 45 => [677,678,679,680,681,682,701,701,701,701,701,701,701,701,701,774,774,774,774,774,774,774,774,774,774,774,774,774,774,774,774,774]
  | 46 => [683,684,716,717,718,719,702,702,702,702,702,702,702,702,702,775,775,775,775,775,775,775,775,775,775,775,775,775,775,775,775,775]
  | 47 => [720,721,722,723,724,725,726,727,728,729,730,731,732,733,685,766,766,766,766,766,766,766,766,766,766,766,766,766,766,766,766,766]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,0,0,0,0,0,1237940039285380274899124224,2515174965032917008409432129,3772769642365175182314184834,5030359524696895696342364355,6287949405893709104273178884,7545539287072789588671222085,8803129168251592996139065734,10060719049430392074279875015,11318308930609191084774949384,12575898811787990094213059145,13833488692966789103634653834,15091078574145588113055990475,16348668455324387122477323084,18844198375788566406797779854,20121131070081199483014411215,21379023182714902149729420304,22636617786260184028795966545,23894207741225959333055505554,25151797623557679847083685075,26409387504736478856505017620,27666972588608897196836083029,27666977385933578207269315990,30182157148291176226111976919,31439747029469975165723051544,32697336909477552399004833369,33935276949934154519853770394,33954926791827573254375978715,35212516673006372263797307099,36470106554185171203408381724,37727696434192748436690163549,38965636474649350557539100574,38985286316542769292061308895,43995995998193324679464351711,47788415483623140442250557667,51561180331006078306031139302,55314304929973451737182935657,30169871198611886660635511596,39279722042691773814409377433,57849133858411158465755039125,1252370391925859658063870959,12948933905510611480147673282,47957583482924625178478039819,456239892990191439916472871] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 145 mass next (1 : Fin 16) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 48) : thirdData.check start 783 32 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 48) (j : Fin 32) : Fin 783 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 48) (j : Fin 32) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 48) : (thirdLabels i).length=32 := (thirdChecks i).1

theorem third (T : Fin 97 ⊕ Fin 48 ≃ Fin 145) :
    ∃ q : RawVar 783 145 → ℂ,
      (pivotBlock T ((markRows (b:=145) (thirdHead roster next noFixed 1)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 1))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R1


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R1
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 48) : (rawLabels s).length=32 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (1 : Fin 16) 783)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 48) (j : Fin 32) : Option (Fin 783) :=
  rawBands.tag (1 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 81 mass)
    (x : RawVar 783 81 → ℂ) (z : ListOf 783 145) (hx : ChartsAt roster next F x)
    (s : Fin 48) (j : Fin 32) {m : Fin 783} (hm : rawTag s j=some m) :
    box (axis (1 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (1 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R1


namespace RectangularH3.SmallWide.Split186.Pilot16_81_145_R1

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨734,0,48,17,[17],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[244,245,246,247,248,249,250,251,252,253,254,255,256,257,258],[]⟩
  | 1 => ⟨734,0,48,17,[18,17],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[259,260,261,262,263,264,265,266,267,268,269,270,271,272,273],[]⟩
  | 2 => ⟨734,0,48,17,[19,17,18],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[274,275,276,277,278,279,280,281,282,283,284,285,286,287,288],[]⟩
  | 3 => ⟨734,0,48,17,[20,17,18,19],[3,4,5,6,7,8,9,10,11,12,13,14,15],[289,290,291,292,293,294,295,296,297,298,299,300,301,302,303],[]⟩
  | 4 => ⟨734,0,48,17,[21,17,18,19,20],[4,5,6,7,8,9,10,11,12,13,14,15],[304,305,306,307,308,309,310,311,312,313,314,315,316,317,318],[]⟩
  | 5 => ⟨734,0,48,17,[22,17,18,19,20,21],[5,6,7,8,9,10,11,12,13,14,15],[319,320,321,322,323,324,325,326,327,328,329,330,331,332,333],[]⟩
  | 6 => ⟨734,0,48,17,[23,17,18,19,20,21,22],[6,7,8,9,10,11,12,13,14,15],[334,335,336,337,338,339,340,341,342,343,344,345,346,347,348],[]⟩
  | 7 => ⟨734,0,48,17,[24,17,18,19,20,21,22,23],[7,8,9,10,11,12,13,14,15],[349,350,351,352,353,354,355,356,357,358,359,360,361,362,363],[]⟩
  | 8 => ⟨734,0,48,17,[25,17,18,19,20,21,22,23,24],[8,9,10,11,12,13,14,15],[364,365,366,367,368,369,370,371,372,373,374,375,376,377,378],[]⟩
  | 9 => ⟨734,0,48,17,[26,17,18,19,20,21,22,23,24,25],[9,10,11,12,13,14,15],[379,380,381,382,383,384,385,386,387,388,389,390,391,392,393],[]⟩
  | 10 => ⟨734,0,48,17,[29,17,18,19,20,21,22,23,24,25,26],[12,13,14,15],[394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,706],[]⟩
  | 11 => ⟨685,734,48,18,[25],[7,8,9,10,11,12,13,14,15,16],[611,612,613,614],[42,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48]⟩
  | 12 => ⟨685,734,48,18,[26,25],[8,9,10,11,12,13,14,15,16],[615,616,617,618],[43,32,33,34,35,36,37,38,39,40,41,42,44,45,46,47,48]⟩
  | 13 => ⟨685,734,48,18,[27,25,26],[9,10,11,12,13,14,15,16],[619,620,621,622],[44,32,33,34,35,36,37,38,39,40,41,42,43,45,46,47,48]⟩
  | 14 => ⟨685,734,48,18,[28,25,26,27],[10,11,12,13,14,15,16],[623,624,625,626],[45,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47,48]⟩
  | 15 => ⟨685,734,48,18,[29,25,26,27,28],[11,12,13,14,15,16],[627,628,629,630],[46,32,33,34,35,36,37,38,39,40,41,42,43,44,45,47,48]⟩
  | 16 => ⟨685,734,48,18,[30,25,26,27,28,29],[12,13,14,15,16],[631,632,633,634],[47,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,48]⟩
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
  | 10 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,31]
  | 11 => [4,5,6,7,8,9,10,11,12,13,14,0,1,2,3,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 12 => [4,5,6,7,8,9,10,11,12,13,14,0,1,2,3,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 13 => [4,5,6,7,8,9,10,11,12,13,14,0,1,2,3,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 14 => [4,5,6,7,8,9,10,11,12,13,14,0,1,2,3,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 15 => [4,5,6,7,8,9,10,11,12,13,14,0,1,2,3,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 16 => [4,5,6,7,8,9,10,11,12,13,14,0,1,2,3,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | _ => []

def rawRow (i : Fin 48) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B81C145.R1.rawLabels i

def donorMass (i : Fin 17) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[48,48,48,48,48,48,48,48,48,48,48,49,49,49,49,49,49] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[15,15,15,15,15,15,15,15,15,15,15,14,14,14,14,14,14] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,12,7,8,9,10,11,12] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[10,11,12,13,14,15,16,17,18,19,20,32,33,34,35,36,37] : Array ℕ)[i.val]!

def rawTag (i : Fin 17) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 48,Nat.mod_lt _ (by decide : 0 < 48)⟩)[j]!)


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
end RectangularH3.SmallWide.Split186.Pilot16_81_145_R1



namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R1
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R1
noncomputable section

def unitSeat (i : Fin 31) : Fin 48 := (#[0,1,2,3,4,5,6,7,8,9,21,22,23,24,25,26,27,28,29,30,31,38,39,40,41,42,43,44,45,46,47] : Array (Fin 48))[i.val]!
def bankSeat (i : Fin 17) : Fin 48 := ⟨RectangularH3.SmallWide.Split186.Pilot16_81_145_R1.seat i % 48,Nat.mod_lt _ (by decide : 0 < 48)⟩
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,12,7,8,9,10,11,12] : Array ℕ)[i.val]!
def middleDecode (s : Fin 48) : Fin 31 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30] : Array (Fin 31 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 48) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 31) : List ℕ :=
  match i.val with
  | 0 => [97,98,99,100,101,102,103,104,105,106,107,108,109,110,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,707]
  | 1 => [111,112,113,114,115,116,117,118,119,120,121,122,123,124,735,734,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,708]
  | 2 => [125,126,127,128,129,130,131,132,133,134,135,136,137,138,736,734,735,737,738,739,740,741,742,743,744,745,746,747,748,749,750,709]
  | 3 => [139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,737,734,735,736,738,739,740,741,742,743,744,745,746,747,748,749,750]
  | 4 => [154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,738,734,735,736,737,739,740,741,742,743,744,745,746,747,748,749,750]
  | 5 => [169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,739,734,735,736,737,738,740,741,742,743,744,745,746,747,748,749,750]
  | 6 => [184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,740,734,735,736,737,738,739,741,742,743,744,745,746,747,748,749,750]
  | 7 => [199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,741,734,735,736,737,738,739,740,742,743,744,745,746,747,748,749,750]
  | 8 => [214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,742,734,735,736,737,738,739,740,741,743,744,745,746,747,748,749,750]
  | 9 => [229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,743,734,735,736,737,738,739,740,741,742,744,745,746,747,748,749,750]
  | 10 => [410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,764,751,752,753,754,755,756,757,758,759,760,763,704]
  | 11 => [429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,765,751,752,753,754,755,756,757,758,759,760,763,705]
  | 12 => [448,449,450,744,734,735,736,737,738,739,740,741,742,743,686,782,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781]
  | 13 => [451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,745,734,735,736,737,738,739,740,741,742,743,687]
  | 14 => [471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,746,734,735,736,737,738,739,740,741,742,743,688]
  | 15 => [491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,747,734,735,736,737,738,739,740,741,742,743,689]
  | 16 => [511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,748,734,735,736,737,738,739,740,741,742,743,690]
  | 17 => [531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,749,734,735,736,737,738,739,740,741,742,743,691]
  | 18 => [551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,750,734,735,736,737,738,739,740,741,742,743,692]
  | 19 => [571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,761,751,752,753,754,755,756,757,758,759,760,693]
  | 20 => [591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,762,751,752,753,754,755,756,757,758,759,760,703]
  | 21 => [635,636,637,638,639,640,694,695,696,697,698,699,700,701,702,767,766,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782]
  | 22 => [641,642,643,644,645,646,695,694,696,697,698,699,700,701,702,768,766,767,769,770,771,772,773,774,775,776,777,778,779,780,781,782]
  | 23 => [647,648,649,650,651,652,696,694,695,697,698,699,700,701,702,769,766,767,768,770,771,772,773,774,775,776,777,778,779,780,781,782]
  | 24 => [653,654,655,656,657,658,697,694,695,696,698,699,700,701,702,770,766,767,768,769,771,772,773,774,775,776,777,778,779,780,781,782]
  | 25 => [659,660,661,662,663,664,698,694,695,696,697,699,700,701,702,771,766,767,768,769,770,772,773,774,775,776,777,778,779,780,781,782]
  | 26 => [665,666,667,668,669,670,699,694,695,696,697,698,700,701,702,772,766,767,768,769,770,771,773,774,775,776,777,778,779,780,781,782]
  | 27 => [671,672,673,674,675,676,700,694,695,696,697,698,699,701,702,773,766,767,768,769,770,771,772,774,775,776,777,778,779,780,781,782]
  | 28 => [677,678,679,680,681,682,701,694,695,696,697,698,699,700,702,774,766,767,768,769,770,771,772,773,775,776,777,778,779,780,781,782]
  | 29 => [683,684,716,717,718,719,702,694,695,696,697,698,699,700,701,775,766,767,768,769,770,771,772,773,774,776,777,778,779,780,781,782]
  | 30 => [720,721,722,723,724,725,726,727,728,729,730,731,732,733,685,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782]
  | _ => []


abbrev frameR1 : MidFrames 81 mass := catalogFrames massFits massOverlap (1 : Fin 16)

private theorem unitOK (i : Fin 31) : UnitListOK 783 (start 1) (mass 1) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR1 : UnitBlock (I:=Fin 31) (b:=81) (lab roster (1 : Fin 16)) :=
  listedUnitBlock (lab roster 1) (label_readback 1) unitLabel unitOK

def donor (i : Fin 17) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=783) (b:=81) (M:=mass) (next:=next) (donor i) (1 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 783 81 (mass (donor i)) (mass (next (donor i))) 49
    (mass (donor i)-(81-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 1 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 1 := by
  fin_cases i <;> decide +kernel

def catalogBankR1 (i : Fin 17) : CatalogBank roster next frameR1 (1 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 1) (label_readback 1) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR1 : CatalogMiddle roster next frameR1 (1 : Fin 16) (Fin 31) (Fin 17) (Fin 48) where
  unit := unitBlockR1
  bank := catalogBankR1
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 1 := by
  fin_cases i <;> decide +kernel

def maskR1 (i : Fin 17) : CatalogMaskTrace (middleR1.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 48) (i : Fin 17) (h : middleR1.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R1


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R1
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R1
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 31) (j : Fin 32) :
    some (unitBlockR1.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 17) (j : Fin 32) :
    ((catalogBankR1 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR1 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_81_145_R1.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 48) (j : Fin 32) :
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

theorem tagAgreeR1 (s : Fin 48) (j : Fin 32) : R1.rawTag s j = middleR1.tag s j :=
  rawBands.tag_eq_of_readback 1 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR1.tag middleTagValue s j

#print axioms tagAgreeR1
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R1


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R1
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1681145_receiver1 :
    Nonempty (PairedReceiptCertificate (b:=81) (c:=145) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (1 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR1 tagAgreeR1 maskR1 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1681145_receiver1
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R1
