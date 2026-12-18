import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R7
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 194]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 235,some 234,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 195]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 236,some 234,some 235,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 196]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 237,some 234,some 235,some 236,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 197]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 238,some 234,some 235,some 236,some 237,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 198]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 239,some 234,some 235,some 236,some 237,some 238,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 199]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 240,some 234,some 235,some 236,some 237,some 238,some 239,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 200]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 241,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 201]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 242,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 202]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 243,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 203]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 244,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 216]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 245,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 217]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 246,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 247,some 248,some 249,some 250,some 251,some 252,some 218]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 247,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 248,some 249,some 250,some 251,some 252,some 219]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 248,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 249,some 250,some 251,some 252,some 220]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 249,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 250,some 251,some 252,some 221]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 263,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 222]
  | 17 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 264,some 263,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 223]
  | 18 => [some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 265,some 263,some 264,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 224]
  | 19 => [some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 266,some 263,some 264,some 265,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 225]
  | 20 => [some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 375,some 376,some 267,some 263,some 264,some 265,some 266,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 226]
  | 21 => [some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 268,some 263,some 264,some 265,some 266,some 267,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 269,some 263,some 264,some 265,some 266,some 267,some 268,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 270,some 263,some 264,some 265,some 266,some 267,some 268,some 269,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 271,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 272,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,none,none,none,none,none,none,none,none,none]
  | 26 => [some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 273,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,none,none,none,none,none,none,none,none]
  | 27 => [some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 250,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 209,some 204]
  | 28 => [some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 251,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 210,some 204]
  | 29 => [some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 252,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 211,some 204]
  | 30 => [some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 253,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 212,some 204]
  | 31 => [some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 254,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 213,some 204]
  | 32 => [some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 255,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 214,some 204]
  | 33 => [some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 256,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 215,some 204]
  | 34 => [some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 257,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 187]
  | 35 => [some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 258,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 188]
  | 36 => [some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 259,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 189]
  | 37 => [some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 260,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 190]
  | 38 => [some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 261,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 191]
  | 39 => [some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 262,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 192]
  | 40 => [some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 276,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,none,none,none,none,none,some 193]
  | 41 => [some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 280,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 276,none,some 208,some 204]
  | 42 => [some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 277,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 276,some 205,some 204]
  | 43 => [some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 278,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 276,some 206,some 204]
  | 44 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 279,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 276,some 207,some 204]
  | 45 => [some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 274,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 229,some 227,some 228]
  | 46 => [some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 275,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 204,some 205]
  | 47 => [some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 227,none,none,none,none,none,none,none]
  | 48 => [some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 228,some 227,none,none,none,none,none,none]
  | 49 => [some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 230,some 227,some 228,none,none,none,none]
  | 50 => [some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 231,some 227,some 228,some 230,none,none,none]
  | 51 => [some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 232,some 227,some 228,some 230,some 231,none,none]
  | 52 => [some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 233,some 227,some 228,some 230,some 231,some 232,none]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,234,194]
  | 1 => [9,10,11,12,13,14,15,16,17,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,235,195]
  | 2 => [18,19,20,21,22,23,24,25,26,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,196]
  | 3 => [27,28,29,30,31,32,33,34,35,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,237,197]
  | 4 => [36,37,38,39,40,41,42,43,44,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,198]
  | 5 => [45,46,47,48,49,50,51,52,53,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,239,199]
  | 6 => [54,55,56,57,58,59,60,61,62,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,200]
  | 7 => [63,64,65,66,67,68,69,70,71,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,241,201]
  | 8 => [72,73,74,75,76,77,78,79,80,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,242,202]
  | 9 => [81,82,83,84,85,86,87,88,89,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,243,203]
  | 10 => [90,91,92,93,94,95,96,97,98,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,216]
  | 11 => [99,100,101,102,103,104,105,106,107,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,217]
  | 12 => [108,109,110,111,112,113,114,115,116,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,218]
  | 13 => [117,118,119,120,121,122,123,124,125,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,219]
  | 14 => [126,127,128,129,130,131,132,133,134,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,220]
  | 15 => [135,136,137,138,139,140,141,142,143,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,221]
  | 16 => [144,145,146,147,148,149,150,151,152,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,222]
  | 17 => [153,154,155,156,157,158,159,160,161,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,223]
  | 18 => [162,163,164,165,166,167,168,169,170,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,224]
  | 19 => [171,172,173,174,175,176,177,178,179,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,225]
  | 20 => [180,181,182,183,184,185,186,375,376,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,226]
  | 21 => [377,378,379,380,381,382,383,384,385,386,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268]
  | 22 => [387,388,389,390,391,392,393,394,395,396,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269]
  | 23 => [397,398,399,400,401,402,403,404,405,406,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270,270]
  | 24 => [407,408,409,410,411,412,413,414,415,416,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271,271]
  | 25 => [417,418,419,420,421,422,423,424,425,426,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272,272]
  | 26 => [427,428,429,430,431,432,433,434,435,436,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273,273]
  | 27 => [437,438,439,440,441,442,443,444,445,446,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,209,209]
  | 28 => [447,448,449,450,451,452,453,454,455,456,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,210,210]
  | 29 => [457,458,459,460,461,462,463,464,465,466,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,211,211]
  | 30 => [467,468,469,470,471,472,473,474,475,476,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,212,212]
  | 31 => [477,478,479,480,481,482,483,484,485,486,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,213,213]
  | 32 => [487,488,489,490,491,492,493,494,495,496,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,214,214]
  | 33 => [497,498,499,500,501,502,503,504,505,506,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,215,215]
  | 34 => [507,508,509,510,511,512,513,514,515,516,517,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,187]
  | 35 => [518,519,520,521,522,523,524,525,526,527,528,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,258,188]
  | 36 => [529,530,531,532,533,534,535,536,537,538,539,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,259,189]
  | 37 => [540,541,542,543,544,545,546,547,548,549,550,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,260,190]
  | 38 => [551,552,553,554,555,556,557,558,559,560,561,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,261,191]
  | 39 => [562,563,564,565,566,567,568,569,570,571,572,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,192]
  | 40 => [573,574,575,576,577,578,579,580,581,582,583,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,193]
  | 41 => [584,585,586,587,588,589,590,591,592,593,594,595,596,280,280,280,280,280,280,280,280,280,280,280,280,280,280,208,208]
  | 42 => [597,598,599,600,601,602,603,604,605,606,607,608,609,610,277,277,277,277,277,277,277,277,277,277,277,277,277,205,205]
  | 43 => [611,612,613,614,615,616,617,618,619,620,621,622,623,624,278,278,278,278,278,278,278,278,278,278,278,278,278,206,206]
  | 44 => [625,626,627,628,629,630,631,632,633,634,635,636,637,638,279,279,279,279,279,279,279,279,279,279,279,279,279,207,207]
  | 45 => [639,640,641,642,643,644,645,646,647,648,649,650,651,652,274,274,274,274,274,274,274,274,274,274,274,274,229,229,229]
  | 46 => [653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,275,275,275,275,275,275,275,275,275,275,275,275,204,204]
  | 47 => [668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,227,227,227,227,227,227,227,227]
  | 48 => [689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,228,228,228,228,228,228,228,228]
  | 49 => [710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,230,230,230,230,230,230,230]
  | 50 => [732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,231,231,231,231,231,231,231]
  | 51 => [754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,232,232,232,232,232,232,232]
  | 52 => [776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,233,233,233,233,233,233,233]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681985071509726094,21379027980039297217329169424,23894207741225959333055505489,47768453725441373961242621139,55314014315849733175964338727,21359066235893995166353442537,6267987662718217912707794130,40222914453374569324338250182,30162195404145482679186503841,11736988809615001,0,0,0,0,0,26409387504754491858809257984,28924562469787696206257411413,30182157148291176156301718999,32697336909477552399004833368,35192866831112953529258059418,36470106554184885330385159964,38985281519218088281628071773,40242876197721568231672379359,42758055958907944474375493728,44015645841257965328655853730,46530825528657365207801284899,47788415484794362288200374629,50303590449827279366420068774,51561185128330754918417861160,52818775009509558395678923369,54076364890688357405117295274,56571894811152536689437756203,57849129736900073422948064109,59106724340445355302014610350,59106724415403553442802629615,60364314296582352452223962159,61621904177761151460554509360,62879493983981752330278607985,62879494058939950471066627250,64137083940118749480487959730,65394673821297544022052519155,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (7 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 7)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 7))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R7


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R7
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (7 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (7 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (7 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (7 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R7


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R7

def spec (i : Fin 19) : BankSpec :=
  match i.val with
  | 0 => ⟨234,281,328,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,222],[]⟩
  | 1 => ⟨234,281,328,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[153,154,155,156,157,158,159,160,161,223],[]⟩
  | 2 => ⟨234,281,328,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[162,163,164,165,166,167,168,169,170,224],[]⟩
  | 3 => ⟨234,281,328,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[171,172,173,174,175,176,177,178,179,225],[]⟩
  | 4 => ⟨234,281,328,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[180,181,182,183,184,185,186,375,376,226],[]⟩
  | 5 => ⟨234,281,328,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[377,378,379,380,381,382,383,384,385,386],[]⟩
  | 6 => ⟨234,281,328,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[387,388,389,390,391,392,393,394,395,396],[]⟩
  | 7 => ⟨234,281,328,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[397,398,399,400,401,402,403,404,405,406],[]⟩
  | 8 => ⟨234,281,328,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[407,408,409,410,411,412,413,414,415,416],[]⟩
  | 9 => ⟨234,281,328,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16,17],[417,418,419,420,421,422,423,424,425,426],[]⟩
  | 10 => ⟨234,281,328,29,[39,29,30,31,32,33,34,35,36,37,38],[10,11,12,13,14,15,16,17],[427,428,429,430,431,432,433,434,435,436],[]⟩
  | 11 => ⟨234,281,328,29,[42,29,30,31,32,33,34,35,36,37,38,39],[13,14,15,16,17],[573,574,575,576,577,578,579,580,581,582,583,193],[]⟩
  | 12 => ⟨234,281,328,29,[46,29,30,31,32,33,34,35,36,37,38,39,42],[17],[584,585,586,587,588,589,590,591,592,593,594,595,596,208,204],[]⟩
  | 13 => ⟨187,234,328,29,[40],[11,12,13,14,15,16,17],[668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688],[]⟩
  | 14 => ⟨187,234,328,29,[41,40],[12,13,14,15,16,17],[689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709],[]⟩
  | 15 => ⟨187,234,328,29,[43,40,41],[14,15,16,17],[710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731],[]⟩
  | 16 => ⟨187,234,328,29,[44,40,41,43],[15,16,17],[732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753],[]⟩
  | 17 => ⟨187,234,328,29,[45,40,41,43,44],[16,17],[754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775],[]⟩
  | 18 => ⟨187,234,328,29,[46,40,41,43,44,45],[17],[776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 19) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 3 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 4 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 9 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 10 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 11 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,28]
  | 12 => [13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12,27,28]
  | 13 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 14 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 15 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 16 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 17 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 18 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R7.rawLabels i

def donorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 19) : ℕ := (#[5,5,5,5,5,5,5,5,5,5,5,5,5,4,4,4,4,4,4] : Array ℕ)[i.val]!
def offset (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,13,17,11,12,14,15,16,17] : Array ℕ)[i.val]!
def seat (i : Fin 19) : ℕ := (#[16,17,18,19,20,21,22,23,24,25,26,40,41,47,48,49,50,51,52] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R7



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R7
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R7
noncomputable section

def unitSeat (i : Fin 34) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,27,28,29,30,31,32,33,34,35,36,37,38,39,42,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 19) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R7.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,13,17,11,12,14,15,16,17] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 34 ⊕ Fin 19 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 11,.inr 12,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 13,.inr 14,.inr 15,.inr 16,.inr 17,.inr 18] : Array (Fin 34 ⊕ Fin 19))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,194]
  | 1 => [9,10,11,12,13,14,15,16,17,235,234,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,195]
  | 2 => [18,19,20,21,22,23,24,25,26,236,234,235,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,196]
  | 3 => [27,28,29,30,31,32,33,34,35,237,234,235,236,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,197]
  | 4 => [36,37,38,39,40,41,42,43,44,238,234,235,236,237,239,240,241,242,243,244,245,246,247,248,249,250,251,252,198]
  | 5 => [45,46,47,48,49,50,51,52,53,239,234,235,236,237,238,240,241,242,243,244,245,246,247,248,249,250,251,252,199]
  | 6 => [54,55,56,57,58,59,60,61,62,240,234,235,236,237,238,239,241,242,243,244,245,246,247,248,249,250,251,252,200]
  | 7 => [63,64,65,66,67,68,69,70,71,241,234,235,236,237,238,239,240,242,243,244,245,246,247,248,249,250,251,252,201]
  | 8 => [72,73,74,75,76,77,78,79,80,242,234,235,236,237,238,239,240,241,243,244,245,246,247,248,249,250,251,252,202]
  | 9 => [81,82,83,84,85,86,87,88,89,243,234,235,236,237,238,239,240,241,242,244,245,246,247,248,249,250,251,252,203]
  | 10 => [90,91,92,93,94,95,96,97,98,244,234,235,236,237,238,239,240,241,242,243,245,246,247,248,249,250,251,252,216]
  | 11 => [99,100,101,102,103,104,105,106,107,245,234,235,236,237,238,239,240,241,242,243,244,246,247,248,249,250,251,252,217]
  | 12 => [108,109,110,111,112,113,114,115,116,246,234,235,236,237,238,239,240,241,242,243,244,245,247,248,249,250,251,252,218]
  | 13 => [117,118,119,120,121,122,123,124,125,247,234,235,236,237,238,239,240,241,242,243,244,245,246,248,249,250,251,252,219]
  | 14 => [126,127,128,129,130,131,132,133,134,248,234,235,236,237,238,239,240,241,242,243,244,245,246,247,249,250,251,252,220]
  | 15 => [135,136,137,138,139,140,141,142,143,249,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,250,251,252,221]
  | 16 => [437,438,439,440,441,442,443,444,445,446,250,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,209,204]
  | 17 => [447,448,449,450,451,452,453,454,455,456,251,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,210,204]
  | 18 => [457,458,459,460,461,462,463,464,465,466,252,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,211,204]
  | 19 => [467,468,469,470,471,472,473,474,475,476,253,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,212,204]
  | 20 => [477,478,479,480,481,482,483,484,485,486,254,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,213,204]
  | 21 => [487,488,489,490,491,492,493,494,495,496,255,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,214,204]
  | 22 => [497,498,499,500,501,502,503,504,505,506,256,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,215,204]
  | 23 => [507,508,509,510,511,512,513,514,515,516,517,257,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,187]
  | 24 => [518,519,520,521,522,523,524,525,526,527,528,258,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,188]
  | 25 => [529,530,531,532,533,534,535,536,537,538,539,259,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,189]
  | 26 => [540,541,542,543,544,545,546,547,548,549,550,260,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,190]
  | 27 => [551,552,553,554,555,556,557,558,559,560,561,261,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,191]
  | 28 => [562,563,564,565,566,567,568,569,570,571,572,262,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,192]
  | 29 => [597,598,599,600,601,602,603,604,605,606,607,608,609,610,277,263,264,265,266,267,268,269,270,271,272,273,276,205,204]
  | 30 => [611,612,613,614,615,616,617,618,619,620,621,622,623,624,278,263,264,265,266,267,268,269,270,271,272,273,276,206,204]
  | 31 => [625,626,627,628,629,630,631,632,633,634,635,636,637,638,279,263,264,265,266,267,268,269,270,271,272,273,276,207,204]
  | 32 => [639,640,641,642,643,644,645,646,647,648,649,650,651,652,274,263,264,265,266,267,268,269,270,271,272,273,229,227,228]
  | 33 => [653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,275,263,264,265,266,267,268,269,270,271,272,273,204,205]
  | _ => []


abbrev frameR7 : MidFrames 76 mass := catalogFrames massFits massOverlap (7 : Fin 17)

private theorem unitOK (i : Fin 34) : UnitListOK 798 (start 7) (mass 7) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR7 : UnitBlock (I:=Fin 34) (b:=76) (lab roster (7 : Fin 17)) :=
  listedUnitBlock (lab roster 7) (label_readback 7) unitLabel unitOK

def donor (i : Fin 19) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 19) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (7 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 19) : (spec i).receiverStart = start 7 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 19) : next (donor i) ≠ 7 := by
  fin_cases i <;> decide +kernel

def catalogBankR7 (i : Fin 19) : CatalogBank roster next frameR7 (7 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 7) (label_readback 7) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR7 : CatalogMiddle roster next frameR7 (7 : Fin 17) (Fin 34) (Fin 19) (Fin 53) where
  unit := unitBlockR7
  bank := catalogBankR7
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

private theorem maskPaint (i : Fin 19) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 7 := by
  fin_cases i <;> decide +kernel

def maskR7 (i : Fin 19) : CatalogMaskTrace (middleR7.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 19) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 19) (h : middleR7.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R7


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R7
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R7
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 29) :
    some (unitBlockR7.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 19) (j : Fin 29) :
    ((catalogBankR7 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR7 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R7.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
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

theorem tagAgreeR7 (s : Fin 53) (j : Fin 29) : R7.rawTag s j = middleR7.tag s j :=
  rawBands.tag_eq_of_readback 7 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR7.tag middleTagValue s j

#print axioms tagAgreeR7
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R7


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R7
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver7 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (7 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR7 tagAgreeR7 maskR7 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver7
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R7
