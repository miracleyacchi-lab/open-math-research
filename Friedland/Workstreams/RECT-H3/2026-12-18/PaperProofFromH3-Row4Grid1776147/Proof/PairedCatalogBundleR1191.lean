import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R1
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 54) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 709]
  | 1 => [some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 112,some 752,some 751,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 710]
  | 2 => [some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 753,some 751,some 752,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 711]
  | 3 => [some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 754,some 751,some 752,some 753,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 712]
  | 4 => [some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 755,some 751,some 752,some 753,some 754,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 713]
  | 5 => [some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 756,some 751,some 752,some 753,some 754,some 755,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 714]
  | 6 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 757,some 751,some 752,some 753,some 754,some 755,some 756,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 715]
  | 7 => [some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 758,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 716]
  | 8 => [some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 759,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 717]
  | 9 => [some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 760,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 718]
  | 10 => [some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 761,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 733]
  | 11 => [some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 762,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 763,some 764,some 765,some 766,some 767,some 768,some 734]
  | 12 => [some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 763,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 764,some 765,some 766,some 767,some 768,some 735]
  | 13 => [some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 764,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 765,some 766,some 767,some 768,some 736]
  | 14 => [some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 765,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 766,some 767,some 768,some 737]
  | 15 => [some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 766,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 767,some 768,some 738]
  | 16 => [some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 781,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 739]
  | 17 => [some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 782,some 781,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 740]
  | 18 => [some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 783,some 781,some 782,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 741]
  | 19 => [some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 784,some 781,some 782,some 783,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 785,some 781,some 782,some 783,some 784,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 786,some 781,some 782,some 783,some 784,some 785,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 787,some 781,some 782,some 783,some 784,some 785,some 786,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 788,some 781,some 782,some 783,some 784,some 785,some 786,some 787,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 789,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,none,none,none,none,none,none,none,none,none]
  | 25 => [some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 790,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,none,none,none,none,none,none,none,none]
  | 26 => [some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 767,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 723,some 719,some 720,some 721]
  | 27 => [some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 768,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 724,some 719,some 720,some 721]
  | 28 => [some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 769,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 725,some 719,some 720,some 721]
  | 29 => [some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 770,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 726,some 719,some 720,some 721]
  | 30 => [some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 771,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 727,some 719,some 720,some 721]
  | 31 => [some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 772,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 728,some 719,some 720,some 721]
  | 32 => [some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 773,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 729,some 719,some 720,some 721]
  | 33 => [some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 774,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 730,some 719,some 720,some 721]
  | 34 => [some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 775,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 731,some 719,some 720,some 721]
  | 35 => [some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 776,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 732,some 719,some 720,some 721]
  | 36 => [some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 777,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 704]
  | 37 => [some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 778,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 705]
  | 38 => [some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 779,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 706]
  | 39 => [some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 780,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 707]
  | 40 => [some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 792,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,none,none,none,none,none,none,some 708]
  | 41 => [some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 797,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,none,some 722,some 719,some 720,some 721]
  | 42 => [some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 793,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,some 746,some 742,some 743,some 744,some 745]
  | 43 => [some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 794,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,some 719,some 720,some 721,some 722]
  | 44 => [some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 795,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,some 720,some 719,some 721,some 722]
  | 45 => [some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 796,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,some 721,some 719,some 720,some 722]
  | 46 => [some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 791,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 750,some 742,some 743,some 744,some 745,some 747,some 748,some 749]
  | 47 => [some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 742,none,none,none,none,none,none,none,none,none]
  | 48 => [some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 743,some 742,none,none,none,none,none,none,none,none]
  | 49 => [some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 744,some 742,some 743,none,none,none,none,none,none,none]
  | 50 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 745,some 742,some 743,some 744,none,none,none,none,none,none]
  | 51 => [some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 747,some 742,some 743,some 744,some 745,none,none,none,none]
  | 52 => [some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 748,some 742,some 743,some 744,some 745,some 747,none,none,none]
  | 53 => [some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 749,some 742,some 743,some 744,some 745,some 747,some 748,none,none]
  | _ => []

def thirdLabels (i : Fin 54) : List ℕ :=
  match i.val with
  | 0 => [93,94,95,96,97,98,99,100,101,102,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,751,709]
  | 1 => [103,104,105,106,107,108,109,110,111,112,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,752,710]
  | 2 => [113,114,115,116,117,118,119,120,121,122,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,753,711]
  | 3 => [123,124,125,126,127,128,129,130,131,132,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,754,712]
  | 4 => [133,134,135,136,137,138,139,140,141,142,755,755,755,755,755,755,755,755,755,755,755,755,755,755,755,755,755,755,713]
  | 5 => [143,144,145,146,147,148,149,150,151,152,756,756,756,756,756,756,756,756,756,756,756,756,756,756,756,756,756,756,714]
  | 6 => [153,154,155,156,157,158,159,160,161,162,757,757,757,757,757,757,757,757,757,757,757,757,757,757,757,757,757,757,715]
  | 7 => [163,164,165,166,167,168,169,170,171,172,758,758,758,758,758,758,758,758,758,758,758,758,758,758,758,758,758,758,716]
  | 8 => [173,174,175,176,177,178,179,180,181,182,759,759,759,759,759,759,759,759,759,759,759,759,759,759,759,759,759,759,717]
  | 9 => [183,184,185,186,187,188,189,190,191,192,760,760,760,760,760,760,760,760,760,760,760,760,760,760,760,760,760,760,718]
  | 10 => [193,194,195,196,197,198,199,200,201,202,761,761,761,761,761,761,761,761,761,761,761,761,761,761,761,761,761,761,733]
  | 11 => [203,204,205,206,207,208,209,210,211,212,762,762,762,762,762,762,762,762,762,762,762,762,762,762,762,762,762,762,734]
  | 12 => [213,214,215,216,217,218,219,220,221,222,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,763,735]
  | 13 => [223,224,225,226,227,228,229,230,231,232,764,764,764,764,764,764,764,764,764,764,764,764,764,764,764,764,764,764,736]
  | 14 => [233,234,235,236,237,238,239,240,241,242,765,765,765,765,765,765,765,765,765,765,765,765,765,765,765,765,765,765,737]
  | 15 => [243,244,245,246,247,248,249,250,251,252,766,766,766,766,766,766,766,766,766,766,766,766,766,766,766,766,766,766,738]
  | 16 => [253,254,255,256,257,258,259,260,261,262,781,781,781,781,781,781,781,781,781,781,781,781,781,781,781,781,781,781,739]
  | 17 => [263,264,265,266,267,268,269,270,271,272,782,782,782,782,782,782,782,782,782,782,782,782,782,782,782,782,782,782,740]
  | 18 => [273,274,275,276,277,278,279,280,281,282,783,783,783,783,783,783,783,783,783,783,783,783,783,783,783,783,783,783,741]
  | 19 => [283,284,285,286,287,288,289,290,291,292,293,784,784,784,784,784,784,784,784,784,784,784,784,784,784,784,784,784,784]
  | 20 => [294,295,296,297,298,299,300,301,302,303,304,785,785,785,785,785,785,785,785,785,785,785,785,785,785,785,785,785,785]
  | 21 => [305,306,307,308,309,310,311,312,313,314,315,786,786,786,786,786,786,786,786,786,786,786,786,786,786,786,786,786,786]
  | 22 => [316,317,318,319,320,321,322,323,324,325,326,787,787,787,787,787,787,787,787,787,787,787,787,787,787,787,787,787,787]
  | 23 => [327,328,329,330,331,332,333,334,335,336,337,788,788,788,788,788,788,788,788,788,788,788,788,788,788,788,788,788,788]
  | 24 => [338,339,340,341,342,343,344,345,346,347,348,789,789,789,789,789,789,789,789,789,789,789,789,789,789,789,789,789,789]
  | 25 => [349,350,351,352,353,354,355,356,357,358,359,790,790,790,790,790,790,790,790,790,790,790,790,790,790,790,790,790,790]
  | 26 => [360,361,362,363,364,365,366,367,767,767,767,767,767,767,767,767,767,767,767,767,767,767,767,767,767,723,723,723,723]
  | 27 => [368,369,370,371,372,373,374,375,768,768,768,768,768,768,768,768,768,768,768,768,768,768,768,768,768,724,724,724,724]
  | 28 => [376,377,378,379,380,381,382,383,769,769,769,769,769,769,769,769,769,769,769,769,769,769,769,769,769,725,725,725,725]
  | 29 => [384,385,386,387,388,389,390,391,770,770,770,770,770,770,770,770,770,770,770,770,770,770,770,770,770,726,726,726,726]
  | 30 => [392,393,394,395,396,397,398,399,771,771,771,771,771,771,771,771,771,771,771,771,771,771,771,771,771,727,727,727,727]
  | 31 => [400,401,402,403,404,405,406,407,772,772,772,772,772,772,772,772,772,772,772,772,772,772,772,772,772,728,728,728,728]
  | 32 => [408,409,410,411,412,413,414,415,773,773,773,773,773,773,773,773,773,773,773,773,773,773,773,773,773,729,729,729,729]
  | 33 => [416,417,418,419,420,421,422,423,774,774,774,774,774,774,774,774,774,774,774,774,774,774,774,774,774,730,730,730,730]
  | 34 => [424,425,426,427,428,429,430,431,775,775,775,775,775,775,775,775,775,775,775,775,775,775,775,775,775,731,731,731,731]
  | 35 => [432,433,434,435,436,437,438,439,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,776,732,732,732,732]
  | 36 => [440,441,442,443,444,445,446,447,448,449,450,777,777,777,777,777,777,777,777,777,777,777,777,777,777,777,777,777,704]
  | 37 => [451,452,453,454,455,456,457,458,459,460,461,778,778,778,778,778,778,778,778,778,778,778,778,778,778,778,778,778,705]
  | 38 => [462,463,464,465,466,467,468,469,470,471,472,779,779,779,779,779,779,779,779,779,779,779,779,779,779,779,779,779,706]
  | 39 => [473,474,475,476,477,478,479,480,481,482,483,780,780,780,780,780,780,780,780,780,780,780,780,780,780,780,780,780,707]
  | 40 => [484,485,486,487,488,489,490,491,492,493,494,792,792,792,792,792,792,792,792,792,792,792,792,792,792,792,792,792,708]
  | 41 => [495,496,497,498,499,500,501,502,503,504,505,506,797,797,797,797,797,797,797,797,797,797,797,797,797,722,722,722,722]
  | 42 => [507,508,509,510,511,512,513,514,515,516,517,518,793,793,793,793,793,793,793,793,793,793,793,793,746,746,746,746,746]
  | 43 => [519,520,521,522,523,524,525,526,527,528,529,530,531,794,794,794,794,794,794,794,794,794,794,794,794,719,719,719,719]
  | 44 => [532,533,534,535,536,537,538,539,540,541,542,543,544,795,795,795,795,795,795,795,795,795,795,795,795,720,720,720,720]
  | 45 => [545,546,547,548,549,550,551,552,553,554,555,556,557,796,796,796,796,796,796,796,796,796,796,796,796,721,721,721,721]
  | 46 => [558,559,560,561,562,563,564,565,566,567,791,791,791,791,791,791,791,791,791,791,791,750,750,750,750,750,750,750,750]
  | 47 => [568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,742,742,742,742,742,742,742,742,742,742]
  | 48 => [587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,743,743,743,743,743,743,743,743,743,743]
  | 49 => [606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,744,744,744,744,744,744,744,744,744,744]
  | 50 => [625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,745,745,745,745,745,745,745,745,745,745]
  | 51 => [644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,747,747,747,747,747,747,747,747,747]
  | 52 => [664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,748,748,748,748,748,748,748,748,748]
  | 53 => [684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,749,749,749,749,749,749,749,749,749]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,0,0,0,0,0,1257589881178798939611070464,3772769642365175182314184833,6268299564000576312567410883,7545539287072508113694511429,10060714252105711064937423238,11318308930609191014981730824,13833488691795567257684845193,16329018613430968387938071243,17606258336502900189065171789,20121433301536103140308083598,21379027980039583090352391184,23894207741225959333055505553,25151797623575980187335865555,27666977310975380066481296724,28924567267112377146880386454,31439742232145294225100080599,32697336910648769777097872985,35212516673006367795940538075,37727696435363965814783203165,40242876197721563833625868255,42758055960079161852468533345,45273235722436759871311198435,47788108456014777690283723044,49046005365972875424598485414,51541535286437340651752159719,52818775008338336549746154089,54076364890688357335307037354,55333954771867156414538365675,57848827505445169765654387564,59106724415403548974945856430,60364314295411130606274149359,61621597148981566793918385200,61621904177761151461645294705,62879494058939950471066627249,64137083940118749480487693490,65394673821297544022052519155,66652263627518149358542605620,66652263702476347499330624885,53407958364059843944211442020,15071241560441599161948347244,906037045876590915933500301,32480876747568891677360795777,22616771252865031197609809691,12607293113428544805491987] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (1 : Fin 17) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 54) : thirdData.check start 798 29 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 54) (j : Fin 29) : Fin 798 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 54) (j : Fin 29) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 54) : (thirdLabels i).length=29 := (thirdChecks i).1

theorem third (T : Fin 93 ⊕ Fin 54 ≃ Fin 147) :
    ∃ q : RawVar 798 147 → ℂ,
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 1)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 1))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R1


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R1
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 54) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (1 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 54) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (1 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 54) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (1 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (1 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R1


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R1

def spec (i : Fin 19) : BankSpec :=
  match i.val with
  | 0 => ⟨751,0,46,30,[30],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[253,254,255,256,257,258,259,260,261,262,739],[]⟩
  | 1 => ⟨751,0,46,30,[31,30],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[263,264,265,266,267,268,269,270,271,272,740],[]⟩
  | 2 => ⟨751,0,46,30,[32,30,31],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[273,274,275,276,277,278,279,280,281,282,741],[]⟩
  | 3 => ⟨751,0,46,30,[33,30,31,32],[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[283,284,285,286,287,288,289,290,291,292,293],[]⟩
  | 4 => ⟨751,0,46,30,[34,30,31,32,33],[4,5,6,7,8,9,10,11,12,13,14,15,16],[294,295,296,297,298,299,300,301,302,303,304],[]⟩
  | 5 => ⟨751,0,46,30,[35,30,31,32,33,34],[5,6,7,8,9,10,11,12,13,14,15,16],[305,306,307,308,309,310,311,312,313,314,315],[]⟩
  | 6 => ⟨751,0,46,30,[36,30,31,32,33,34,35],[6,7,8,9,10,11,12,13,14,15,16],[316,317,318,319,320,321,322,323,324,325,326],[]⟩
  | 7 => ⟨751,0,46,30,[37,30,31,32,33,34,35,36],[7,8,9,10,11,12,13,14,15,16],[327,328,329,330,331,332,333,334,335,336,337],[]⟩
  | 8 => ⟨751,0,46,30,[38,30,31,32,33,34,35,36,37],[8,9,10,11,12,13,14,15,16],[338,339,340,341,342,343,344,345,346,347,348],[]⟩
  | 9 => ⟨751,0,46,30,[39,30,31,32,33,34,35,36,37,38],[9,10,11,12,13,14,15,16],[349,350,351,352,353,354,355,356,357,358,359],[]⟩
  | 10 => ⟨751,0,46,30,[41,30,31,32,33,34,35,36,37,38,39],[11,12,13,14,15,16],[484,485,486,487,488,489,490,491,492,493,494,708],[]⟩
  | 11 => ⟨751,0,46,30,[46,30,31,32,33,34,35,36,37,38,39,41],[16],[495,496,497,498,499,500,501,502,503,504,505,506,722,719,720,721],[]⟩
  | 12 => ⟨704,751,46,29,[38],[9,10,11,12,13,14,15,16,17],[568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586],[]⟩
  | 13 => ⟨704,751,46,29,[39,38],[10,11,12,13,14,15,16,17],[587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605],[]⟩
  | 14 => ⟨704,751,46,29,[40,38,39],[11,12,13,14,15,16,17],[606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624],[]⟩
  | 15 => ⟨704,751,46,29,[41,38,39,40],[12,13,14,15,16,17],[625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643],[]⟩
  | 16 => ⟨704,751,46,29,[43,38,39,40,41],[14,15,16,17],[644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663],[]⟩
  | 17 => ⟨704,751,46,29,[44,38,39,40,41,43],[15,16,17],[664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683],[]⟩
  | 18 => ⟨704,751,46,29,[45,38,39,40,41,43,44],[16,17],[684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 19) : List ℕ :=
  match i.val with
  | 0 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 1 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 2 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 5 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 6 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 7 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 8 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 9 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 10 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,28]
  | 11 => [12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,25,26,27,28]
  | 12 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 13 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 14 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 15 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 16 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 17 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 18 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | _ => []

def rawRow (i : Fin 54) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 709]
  | 1 => [some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 112,some 752,some 751,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 710]
  | 2 => [some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 753,some 751,some 752,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 711]
  | 3 => [some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 754,some 751,some 752,some 753,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 712]
  | 4 => [some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 755,some 751,some 752,some 753,some 754,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 713]
  | 5 => [some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 756,some 751,some 752,some 753,some 754,some 755,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 714]
  | 6 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 757,some 751,some 752,some 753,some 754,some 755,some 756,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 715]
  | 7 => [some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 758,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 716]
  | 8 => [some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 759,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 717]
  | 9 => [some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 760,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 718]
  | 10 => [some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 761,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 733]
  | 11 => [some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 762,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 763,some 764,some 765,some 766,some 767,some 768,some 734]
  | 12 => [some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 763,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 764,some 765,some 766,some 767,some 768,some 735]
  | 13 => [some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 764,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 765,some 766,some 767,some 768,some 736]
  | 14 => [some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 765,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 766,some 767,some 768,some 737]
  | 15 => [some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 766,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 767,some 768,some 738]
  | 16 => [some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 781,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 739]
  | 17 => [some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 782,some 781,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 740]
  | 18 => [some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 783,some 781,some 782,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 741]
  | 19 => [some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 784,some 781,some 782,some 783,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 785,some 781,some 782,some 783,some 784,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 786,some 781,some 782,some 783,some 784,some 785,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 787,some 781,some 782,some 783,some 784,some 785,some 786,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 788,some 781,some 782,some 783,some 784,some 785,some 786,some 787,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 789,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,none,none,none,none,none,none,none,none,none]
  | 25 => [some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 790,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,none,none,none,none,none,none,none,none]
  | 26 => [some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 767,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 723,some 719,some 720,some 721]
  | 27 => [some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 768,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 724,some 719,some 720,some 721]
  | 28 => [some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 769,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 725,some 719,some 720,some 721]
  | 29 => [some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 770,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 726,some 719,some 720,some 721]
  | 30 => [some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 771,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 727,some 719,some 720,some 721]
  | 31 => [some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 772,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 728,some 719,some 720,some 721]
  | 32 => [some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 773,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 729,some 719,some 720,some 721]
  | 33 => [some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 774,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 730,some 719,some 720,some 721]
  | 34 => [some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 775,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 731,some 719,some 720,some 721]
  | 35 => [some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 776,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 732,some 719,some 720,some 721]
  | 36 => [some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 777,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 704]
  | 37 => [some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 778,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 705]
  | 38 => [some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 779,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 706]
  | 39 => [some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 780,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 707]
  | 40 => [some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 792,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,none,none,none,none,none,none,some 708]
  | 41 => [some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 797,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,none,some 722,some 719,some 720,some 721]
  | 42 => [some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 793,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,some 746,some 742,some 743,some 744,some 745]
  | 43 => [some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 794,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,some 719,some 720,some 721,some 722]
  | 44 => [some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 795,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,some 720,some 719,some 721,some 722]
  | 45 => [some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 796,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 792,some 721,some 719,some 720,some 722]
  | 46 => [some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 791,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 750,some 742,some 743,some 744,some 745,some 747,some 748,some 749]
  | 47 => [some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 742,none,none,none,none,none,none,none,none,none]
  | 48 => [some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 743,some 742,none,none,none,none,none,none,none,none]
  | 49 => [some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 744,some 742,some 743,none,none,none,none,none,none,none]
  | 50 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 745,some 742,some 743,some 744,none,none,none,none,none,none]
  | 51 => [some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 747,some 742,some 743,some 744,some 745,none,none,none,none]
  | 52 => [some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 748,some 742,some 743,some 744,some 745,some 747,none,none,none]
  | 53 => [some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 749,some 742,some 743,some 744,some 745,some 747,some 748,none,none]
  | _ => []

def donorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 19) : ℕ := (#[46,46,46,46,46,46,46,46,46,46,46,46,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 19) : ℕ := (#[16,16,16,16,16,16,16,16,16,16,16,16,15,15,15,15,15,15,15] : Array ℕ)[i.val]!
def offset (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,11,16,9,10,11,12,14,15,16] : Array ℕ)[i.val]!
def seat (i : Fin 19) : ℕ := (#[16,17,18,19,20,21,22,23,24,25,40,41,47,48,49,50,51,52,53] : Array ℕ)[i.val]!

def rawTag (i : Fin 19) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 54,Nat.mod_lt _ (by decide : 0 < 54)⟩)[j]!)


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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R1



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R1
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R1
noncomputable section

def unitSeat (i : Fin 35) : Fin 54 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,26,27,28,29,30,31,32,33,34,35,36,37,38,39,42,43,44,45,46] : Array (Fin 54))[i.val]!
def bankSeat (i : Fin 19) : Fin 54 := (#[16,17,18,19,20,21,22,23,24,25,40,41,47,48,49,50,51,52,53] : Array (Fin 54))[i.val]!
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,11,16,9,10,11,12,14,15,16] : Array ℕ)[i.val]!
def middleDecode (s : Fin 54) : Fin 35 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inr 10,.inr 11,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 35 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 54) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 35) : List ℕ :=
  match i.val with
  | 0 => [93,94,95,96,97,98,99,100,101,102,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,709]
  | 1 => [103,104,105,106,107,108,109,110,111,112,752,751,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,710]
  | 2 => [113,114,115,116,117,118,119,120,121,122,753,751,752,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,711]
  | 3 => [123,124,125,126,127,128,129,130,131,132,754,751,752,753,755,756,757,758,759,760,761,762,763,764,765,766,767,768,712]
  | 4 => [133,134,135,136,137,138,139,140,141,142,755,751,752,753,754,756,757,758,759,760,761,762,763,764,765,766,767,768,713]
  | 5 => [143,144,145,146,147,148,149,150,151,152,756,751,752,753,754,755,757,758,759,760,761,762,763,764,765,766,767,768,714]
  | 6 => [153,154,155,156,157,158,159,160,161,162,757,751,752,753,754,755,756,758,759,760,761,762,763,764,765,766,767,768,715]
  | 7 => [163,164,165,166,167,168,169,170,171,172,758,751,752,753,754,755,756,757,759,760,761,762,763,764,765,766,767,768,716]
  | 8 => [173,174,175,176,177,178,179,180,181,182,759,751,752,753,754,755,756,757,758,760,761,762,763,764,765,766,767,768,717]
  | 9 => [183,184,185,186,187,188,189,190,191,192,760,751,752,753,754,755,756,757,758,759,761,762,763,764,765,766,767,768,718]
  | 10 => [193,194,195,196,197,198,199,200,201,202,761,751,752,753,754,755,756,757,758,759,760,762,763,764,765,766,767,768,733]
  | 11 => [203,204,205,206,207,208,209,210,211,212,762,751,752,753,754,755,756,757,758,759,760,761,763,764,765,766,767,768,734]
  | 12 => [213,214,215,216,217,218,219,220,221,222,763,751,752,753,754,755,756,757,758,759,760,761,762,764,765,766,767,768,735]
  | 13 => [223,224,225,226,227,228,229,230,231,232,764,751,752,753,754,755,756,757,758,759,760,761,762,763,765,766,767,768,736]
  | 14 => [233,234,235,236,237,238,239,240,241,242,765,751,752,753,754,755,756,757,758,759,760,761,762,763,764,766,767,768,737]
  | 15 => [243,244,245,246,247,248,249,250,251,252,766,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,767,768,738]
  | 16 => [360,361,362,363,364,365,366,367,767,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,723,719,720,721]
  | 17 => [368,369,370,371,372,373,374,375,768,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,724,719,720,721]
  | 18 => [376,377,378,379,380,381,382,383,769,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,725,719,720,721]
  | 19 => [384,385,386,387,388,389,390,391,770,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,726,719,720,721]
  | 20 => [392,393,394,395,396,397,398,399,771,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,727,719,720,721]
  | 21 => [400,401,402,403,404,405,406,407,772,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,728,719,720,721]
  | 22 => [408,409,410,411,412,413,414,415,773,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,729,719,720,721]
  | 23 => [416,417,418,419,420,421,422,423,774,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,730,719,720,721]
  | 24 => [424,425,426,427,428,429,430,431,775,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,731,719,720,721]
  | 25 => [432,433,434,435,436,437,438,439,776,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,732,719,720,721]
  | 26 => [440,441,442,443,444,445,446,447,448,449,450,777,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,704]
  | 27 => [451,452,453,454,455,456,457,458,459,460,461,778,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,705]
  | 28 => [462,463,464,465,466,467,468,469,470,471,472,779,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,706]
  | 29 => [473,474,475,476,477,478,479,480,481,482,483,780,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,707]
  | 30 => [507,508,509,510,511,512,513,514,515,516,517,518,793,781,782,783,784,785,786,787,788,789,790,792,746,742,743,744,745]
  | 31 => [519,520,521,522,523,524,525,526,527,528,529,530,531,794,781,782,783,784,785,786,787,788,789,790,792,719,720,721,722]
  | 32 => [532,533,534,535,536,537,538,539,540,541,542,543,544,795,781,782,783,784,785,786,787,788,789,790,792,720,719,721,722]
  | 33 => [545,546,547,548,549,550,551,552,553,554,555,556,557,796,781,782,783,784,785,786,787,788,789,790,792,721,719,720,722]
  | 34 => [558,559,560,561,562,563,564,565,566,567,791,781,782,783,784,785,786,787,788,789,790,750,742,743,744,745,747,748,749]
  | _ => []


abbrev frameR1 : MidFrames 76 mass := catalogFrames massFits massOverlap (1 : Fin 17)

private theorem unitOK (i : Fin 35) : UnitListOK 798 (start 1) (mass 1) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR1 : UnitBlock (I:=Fin 35) (b:=76) (lab roster (1 : Fin 17)) :=
  listedUnitBlock (lab roster 1) (label_readback 1) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (1 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 1 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 1 := by
  fin_cases i <;> decide +kernel

def catalogBankR1 (i : Fin 19) : CatalogBank roster next frameR1 (1 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 1) (label_readback 1) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR1 : CatalogMiddle roster next frameR1 (1 : Fin 17) (Fin 35) (Fin 19) (Fin 54) where
  unit := unitBlockR1
  bank := catalogBankR1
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

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 1 := by
  fin_cases i <;> decide +kernel

def maskR1 (i : Fin 19) : CatalogMaskTrace (middleR1.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 54) (i : Fin 19) (h : middleR1.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R1


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R1
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R1
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 35) (j : Fin 29) :
    some (unitBlockR1.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := by
    have hlen : ∀ i, (unitLabel i).length=29 := by decide +kernel
    rw [hlen]; exact j.isLt
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 19) (j : Fin 29) :
    ((catalogBankR1 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR1 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R1.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  rw [← htag]
  have hrows : Pilot17_76_147_R1.rawTag i j.val = (rawLabels (bankSeat i))[j.val]! := by
    have hL : ∀ k : Fin 29, Pilot17_76_147_R1.rawTag i k.val = (rawLabels (bankSeat i))[k.val]! := by
      fin_cases i <;> decide +kernel
    exact hL j
  exact hrows

theorem middleTagValue (s : Fin 54) (j : Fin 29) :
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

theorem tagAgreeR1 (s : Fin 54) (j : Fin 29) : R1.rawTag s j = middleR1.tag s j :=
  rawBands.tag_eq_of_readback 1 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR1.tag middleTagValue s j

#print axioms tagAgreeR1
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R1


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R1
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver1 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (1 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR1 tagAgreeR1 maskR1 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver1
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R1
