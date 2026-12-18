import PairedInputA16B81C145
import PairedInputA16B81C145Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R7
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 47) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 218]
  | 1 => [some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 245,some 244,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 219]
  | 2 => [some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 246,some 244,some 245,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 220]
  | 3 => [some 39,some 40,some 41,some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 247,some 244,some 245,some 246,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261]
  | 4 => [some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 248,some 244,some 245,some 246,some 247,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261]
  | 5 => [some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 249,some 244,some 245,some 246,some 247,some 248,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261]
  | 6 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 250,some 244,some 245,some 246,some 247,some 248,some 249,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261]
  | 7 => [some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 251,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261]
  | 8 => [some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 252,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261]
  | 9 => [some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 253,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261]
  | 10 => [some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 254,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 255,some 256,some 257,some 258,some 259,some 260,some 261]
  | 11 => [some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 262,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 263,some 262,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 264,some 262,some 263,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 193,some 194,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 265,some 262,some 263,some 264,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 238,some 239,some 240,some 241,some 242,some 243,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 266,some 262,some 263,some 264,some 265,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 267,some 262,some 263,some 264,some 265,some 266,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 268,some 262,some 263,some 264,some 265,some 266,some 267,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 269,some 262,some 263,some 264,some 265,some 266,some 267,some 268,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 260,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 261,some 216]
  | 20 => [some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 261,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 260,some 217]
  | 21 => [some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 255,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 205]
  | 22 => [some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 256,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 206]
  | 23 => [some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 257,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 213]
  | 24 => [some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 258,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 214]
  | 25 => [some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 259,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 215]
  | 26 => [some 572,some 573,some 574,some 575,some 270,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 200,some 286,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 287,some 288,some 289,some 290,some 291,some 292]
  | 27 => [some 576,some 577,some 578,some 579,some 271,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 201,some 287,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 288,some 289,some 290,some 291,some 292]
  | 28 => [some 580,some 581,some 582,some 583,some 272,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 202,some 288,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 289,some 290,some 291,some 292]
  | 29 => [some 584,some 585,some 586,some 587,some 273,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 203,some 289,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 290,some 291,some 292]
  | 30 => [some 588,some 589,some 590,some 591,some 274,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 204,some 290,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 291,some 292]
  | 31 => [some 592,some 593,some 594,some 595,some 221,none,none,none,none,none,none,none,none,none,some 291,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 292]
  | 32 => [some 596,some 597,some 598,some 599,some 222,some 221,none,none,none,none,none,none,none,none,some 292,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291]
  | 33 => [some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 223,some 221,some 222,none,none,none,none,none,none,none]
  | 34 => [some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 224,some 221,some 222,some 223,none,none,none,none,none,none]
  | 35 => [some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 225,some 221,some 222,some 223,some 224,none,none,none,none,none]
  | 36 => [some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 207,some 208,some 209,some 210,some 211,some 212,some 283,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 37 => [some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 208,some 207,some 209,some 210,some 211,some 212,some 284,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 38 => [some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 209,some 207,some 208,some 210,some 211,some 212,some 285,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 39 => [some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 211,some 207,some 208,some 209,some 212,some 281,some 275,some 276,some 277,some 278,some 279,some 280,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 40 => [some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 212,some 207,some 208,some 209,some 211,some 282,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 41 => [some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 210,some 207,some 208,some 209,some 280,some 275,some 276,some 277,some 278,some 279,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 42 => [some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 195,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 43 => [some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 196,some 276,some 275,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 44 => [some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 197,some 277,some 275,some 276,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 45 => [some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 198,some 278,some 275,some 276,some 277,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | 46 => [some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 199,some 279,some 275,some 276,some 277,some 278,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292]
  | _ => []

def thirdLabels (i : Fin 47) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,244,218]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,245,219]
  | 2 => [26,27,28,29,30,31,32,33,34,35,36,37,38,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,246,220]
  | 3 => [39,40,41,42,43,44,45,46,47,48,49,50,51,52,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247,247]
  | 4 => [53,54,55,56,57,58,59,60,61,62,63,64,65,66,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248,248]
  | 5 => [67,68,69,70,71,72,73,74,75,76,77,78,79,80,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249,249]
  | 6 => [81,82,83,84,85,86,87,88,89,90,91,92,93,94,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250,250]
  | 7 => [95,96,97,98,99,100,101,102,103,104,105,106,107,108,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251]
  | 8 => [109,110,111,112,113,114,115,116,117,118,119,120,121,122,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252,252]
  | 9 => [123,124,125,126,127,128,129,130,131,132,133,134,135,136,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253,253]
  | 10 => [137,138,139,140,141,142,143,144,145,146,147,148,149,150,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254,254]
  | 11 => [151,152,153,154,155,156,157,158,159,160,161,162,163,164,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262]
  | 12 => [165,166,167,168,169,170,171,172,173,174,175,176,177,178,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263,263]
  | 13 => [179,180,181,182,183,184,185,186,187,188,189,190,191,192,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264,264]
  | 14 => [193,194,226,227,228,229,230,231,232,233,234,235,236,237,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265,265]
  | 15 => [238,239,240,241,242,243,391,392,393,394,395,396,397,398,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266,266]
  | 16 => [399,400,401,402,403,404,405,406,407,408,409,410,411,412,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267,267]
  | 17 => [413,414,415,416,417,418,419,420,421,422,423,424,425,426,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268,268]
  | 18 => [427,428,429,430,431,432,433,434,435,436,437,438,439,440,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269,269]
  | 19 => [441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,260,260,260,260,260,260,260,260,260,260,260,260,260,216]
  | 20 => [459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,261,261,261,261,261,261,261,261,261,261,261,261,261,217]
  | 21 => [477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,255,255,255,255,255,255,255,255,255,255,255,255,205]
  | 22 => [496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,256,256,256,256,256,256,256,256,256,256,256,256,206]
  | 23 => [515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,257,257,257,257,257,257,257,257,257,257,257,257,213]
  | 24 => [534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,258,258,258,258,258,258,258,258,258,258,258,258,214]
  | 25 => [553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,259,259,259,259,259,259,259,259,259,259,259,259,215]
  | 26 => [572,573,574,575,270,270,270,270,270,270,270,270,270,200,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286,286]
  | 27 => [576,577,578,579,271,271,271,271,271,271,271,271,271,201,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287]
  | 28 => [580,581,582,583,272,272,272,272,272,272,272,272,272,202,288,288,288,288,288,288,288,288,288,288,288,288,288,288,288,288,288,288]
  | 29 => [584,585,586,587,273,273,273,273,273,273,273,273,273,203,289,289,289,289,289,289,289,289,289,289,289,289,289,289,289,289,289,289]
  | 30 => [588,589,590,591,274,274,274,274,274,274,274,274,274,204,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290,290]
  | 31 => [592,593,594,595,221,221,221,221,221,221,221,221,221,221,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291]
  | 32 => [596,597,598,599,222,222,222,222,222,222,222,222,222,222,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292,292]
  | 33 => [600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,223,223,223,223,223,223,223,223,223,223]
  | 34 => [622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,224,224,224,224,224,224,224,224,224,224]
  | 35 => [644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,225,225,225,225,225,225,225,225,225,225]
  | 36 => [666,667,668,669,670,671,672,673,207,207,207,207,207,207,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283,283]
  | 37 => [674,675,676,677,678,679,680,681,208,208,208,208,208,208,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284,284]
  | 38 => [682,683,684,685,686,687,688,689,209,209,209,209,209,209,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285,285]
  | 39 => [690,691,692,693,694,695,696,697,698,211,211,211,211,211,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281,281]
  | 40 => [699,700,701,702,703,704,705,706,707,212,212,212,212,212,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282,282]
  | 41 => [708,709,710,711,712,713,714,715,716,717,210,210,210,210,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280,280]
  | 42 => [718,719,720,721,722,723,724,725,726,727,728,729,730,195,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275,275]
  | 43 => [731,732,733,734,735,736,737,738,739,740,741,742,743,196,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276,276]
  | 44 => [744,745,746,747,748,749,750,751,752,753,754,755,756,197,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277,277]
  | 45 => [757,758,759,760,761,762,763,764,765,766,767,768,769,198,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278,278]
  | 46 => [770,771,772,773,774,775,776,777,778,779,780,781,782,199,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279,279]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257585083854117998988099584,2515179762339297677499699265,3772769643536396958453735554,5030359524715196037668286659,6287949405893995047106658564,8783479326358174331427119493,10060714252105711064937427399,11318308929437969238842180104,12575898811787704151379841609,13833488692966789033824395914,15091078574145588113038947019,16348668455324387122477318924,44997874006923529497331950477,41480370010047942239908174245,18863541188902400473593080034,26192927341674896630258398159,33932815846224785368825562582,33938956427673472577844143964,545122140,0,0,0,0,0,20101788256967364369065181184,21379023182714902149729420304,22636617860047160323634173009,23894207742396895236171834514,25151797622404758342476838099,26409382707430098187414750484,26409387504754779197847983445,27666977385933578207269315990,28924567267112377216690644374,30182157148291176225021195735,31439747029469689292699829784,32697336835690576104166626905,37727696360405767673994917595,41500466078900362843046934495,42757748931299581652598397025,42758055960079166320325306530,44015645841257965329746372770,45273235722418463997825005795,47788415484776062016667670820,50303595245980738530903488934,52818467980729973727968791080,54076364889517135559167486634,55333954771867151946681858795,56591544653045955423942921004,903892727097261788021582701] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 145 mass next (7 : Fin 16) :=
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
      (pivotBlock T ((markRows (b:=145) (thirdHead roster next noFixed 7)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 7))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R7


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R7
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 47) : (rawLabels s).length=32 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (7 : Fin 16) 783)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 47) (j : Fin 32) : Option (Fin 783) :=
  rawBands.tag (7 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 81 mass)
    (x : RawVar 783 81 → ℂ) (z : ListOf 783 145) (hx : ChartsAt roster next F x)
    (s : Fin 47) (j : Fin 32) {m : Fin 783} (hm : rawTag s j=some m) :
    box (axis (7 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (7 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R7


namespace RectangularH3.SmallWide.Split186.Pilot16_81_145_R7

def spec (i : Fin 13) : BankSpec :=
  match i.val with
  | 0 => ⟨244,293,342,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[151,152,153,154,155,156,157,158,159,160,161,162,163,164],[]⟩
  | 1 => ⟨244,293,342,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[165,166,167,168,169,170,171,172,173,174,175,176,177,178],[]⟩
  | 2 => ⟨244,293,342,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[179,180,181,182,183,184,185,186,187,188,189,190,191,192],[]⟩
  | 3 => ⟨244,293,342,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[193,194,226,227,228,229,230,231,232,233,234,235,236,237],[]⟩
  | 4 => ⟨244,293,342,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15,16],[238,239,240,241,242,243,391,392,393,394,395,396,397,398],[]⟩
  | 5 => ⟨244,293,342,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15,16],[399,400,401,402,403,404,405,406,407,408,409,410,411,412],[]⟩
  | 6 => ⟨244,293,342,18,[24,18,19,20,21,22,23],[6,7,8,9,10,11,12,13,14,15,16],[413,414,415,416,417,418,419,420,421,422,423,424,425,426],[]⟩
  | 7 => ⟨244,293,342,18,[25,18,19,20,21,22,23,24],[7,8,9,10,11,12,13,14,15,16],[427,428,429,430,431,432,433,434,435,436,437,438,439,440],[]⟩
  | 8 => ⟨195,244,342,18,[26],[8,9,10,11,12,13,14,15,16],[592,593,594,595],[47,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,48]⟩
  | 9 => ⟨195,244,342,18,[27,26],[9,10,11,12,13,14,15,16],[596,597,598,599],[48,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]⟩
  | 10 => ⟨195,244,342,18,[28,26,27],[10,11,12,13,14,15,16],[600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621],[]⟩
  | 11 => ⟨195,244,342,18,[29,26,27,28],[11,12,13,14,15,16],[622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643],[]⟩
  | 12 => ⟨195,244,342,18,[30,26,27,28,29],[12,13,14,15,16],[644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 13) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 6 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 7 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 8 => [4,5,6,7,8,9,10,11,12,13,0,1,2,3,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 9 => [4,5,6,7,8,9,10,11,12,13,0,1,2,3,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  | 10 => [22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 11 => [22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 12 => [22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | _ => []

def rawRow (i : Fin 47) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B81C145.R7.rawLabels i

def donorMass (i : Fin 13) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def successorMass (i : Fin 13) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def owner (i : Fin 13) : ℕ := (#[5,5,5,5,5,5,5,5,4,4,4,4,4] : Array ℕ)[i.val]!
def offset (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12] : Array ℕ)[i.val]!
def seat (i : Fin 13) : ℕ := (#[11,12,13,14,15,16,17,18,31,32,33,34,35] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot16_81_145_R7



namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R7
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R7
noncomputable section

def unitSeat (i : Fin 34) : Fin 47 := (#[0,1,2,3,4,5,6,7,8,9,10,19,20,21,22,23,24,25,26,27,28,29,30,36,37,38,39,40,41,42,43,44,45,46] : Array (Fin 47))[i.val]!
def bankSeat (i : Fin 13) : Fin 47 := ⟨RectangularH3.SmallWide.Split186.Pilot16_81_145_R7.seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩
def maskedTailNat (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12] : Array ℕ)[i.val]!
def middleDecode (s : Fin 47) : Fin 34 ⊕ Fin 13 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33] : Array (Fin 34 ⊕ Fin 13))[s.val]!

theorem seat_readback (s : Fin 47) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,218]
  | 1 => [13,14,15,16,17,18,19,20,21,22,23,24,25,245,244,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,219]
  | 2 => [26,27,28,29,30,31,32,33,34,35,36,37,38,246,244,245,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,220]
  | 3 => [39,40,41,42,43,44,45,46,47,48,49,50,51,52,247,244,245,246,248,249,250,251,252,253,254,255,256,257,258,259,260,261]
  | 4 => [53,54,55,56,57,58,59,60,61,62,63,64,65,66,248,244,245,246,247,249,250,251,252,253,254,255,256,257,258,259,260,261]
  | 5 => [67,68,69,70,71,72,73,74,75,76,77,78,79,80,249,244,245,246,247,248,250,251,252,253,254,255,256,257,258,259,260,261]
  | 6 => [81,82,83,84,85,86,87,88,89,90,91,92,93,94,250,244,245,246,247,248,249,251,252,253,254,255,256,257,258,259,260,261]
  | 7 => [95,96,97,98,99,100,101,102,103,104,105,106,107,108,251,244,245,246,247,248,249,250,252,253,254,255,256,257,258,259,260,261]
  | 8 => [109,110,111,112,113,114,115,116,117,118,119,120,121,122,252,244,245,246,247,248,249,250,251,253,254,255,256,257,258,259,260,261]
  | 9 => [123,124,125,126,127,128,129,130,131,132,133,134,135,136,253,244,245,246,247,248,249,250,251,252,254,255,256,257,258,259,260,261]
  | 10 => [137,138,139,140,141,142,143,144,145,146,147,148,149,150,254,244,245,246,247,248,249,250,251,252,253,255,256,257,258,259,260,261]
  | 11 => [441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,260,244,245,246,247,248,249,250,251,252,253,254,261,216]
  | 12 => [459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,261,244,245,246,247,248,249,250,251,252,253,254,260,217]
  | 13 => [477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,255,244,245,246,247,248,249,250,251,252,253,254,205]
  | 14 => [496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,256,244,245,246,247,248,249,250,251,252,253,254,206]
  | 15 => [515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,257,244,245,246,247,248,249,250,251,252,253,254,213]
  | 16 => [534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,258,244,245,246,247,248,249,250,251,252,253,254,214]
  | 17 => [553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,259,244,245,246,247,248,249,250,251,252,253,254,215]
  | 18 => [572,573,574,575,270,262,263,264,265,266,267,268,269,200,286,275,276,277,278,279,280,281,282,283,284,285,287,288,289,290,291,292]
  | 19 => [576,577,578,579,271,262,263,264,265,266,267,268,269,201,287,275,276,277,278,279,280,281,282,283,284,285,286,288,289,290,291,292]
  | 20 => [580,581,582,583,272,262,263,264,265,266,267,268,269,202,288,275,276,277,278,279,280,281,282,283,284,285,286,287,289,290,291,292]
  | 21 => [584,585,586,587,273,262,263,264,265,266,267,268,269,203,289,275,276,277,278,279,280,281,282,283,284,285,286,287,288,290,291,292]
  | 22 => [588,589,590,591,274,262,263,264,265,266,267,268,269,204,290,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,291,292]
  | 23 => [666,667,668,669,670,671,672,673,207,208,209,210,211,212,283,275,276,277,278,279,280,281,282,284,285,286,287,288,289,290,291,292]
  | 24 => [674,675,676,677,678,679,680,681,208,207,209,210,211,212,284,275,276,277,278,279,280,281,282,283,285,286,287,288,289,290,291,292]
  | 25 => [682,683,684,685,686,687,688,689,209,207,208,210,211,212,285,275,276,277,278,279,280,281,282,283,284,286,287,288,289,290,291,292]
  | 26 => [690,691,692,693,694,695,696,697,698,211,207,208,209,212,281,275,276,277,278,279,280,282,283,284,285,286,287,288,289,290,291,292]
  | 27 => [699,700,701,702,703,704,705,706,707,212,207,208,209,211,282,275,276,277,278,279,280,281,283,284,285,286,287,288,289,290,291,292]
  | 28 => [708,709,710,711,712,713,714,715,716,717,210,207,208,209,280,275,276,277,278,279,281,282,283,284,285,286,287,288,289,290,291,292]
  | 29 => [718,719,720,721,722,723,724,725,726,727,728,729,730,195,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292]
  | 30 => [731,732,733,734,735,736,737,738,739,740,741,742,743,196,276,275,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292]
  | 31 => [744,745,746,747,748,749,750,751,752,753,754,755,756,197,277,275,276,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292]
  | 32 => [757,758,759,760,761,762,763,764,765,766,767,768,769,198,278,275,276,277,279,280,281,282,283,284,285,286,287,288,289,290,291,292]
  | 33 => [770,771,772,773,774,775,776,777,778,779,780,781,782,199,279,275,276,277,278,280,281,282,283,284,285,286,287,288,289,290,291,292]
  | _ => []


abbrev frameR7 : MidFrames 81 mass := catalogFrames massFits massOverlap (7 : Fin 16)

private theorem unitOK (i : Fin 34) : UnitListOK 783 (start 7) (mass 7) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR7 : UnitBlock (I:=Fin 34) (b:=81) (lab roster (7 : Fin 16)) :=
  listedUnitBlock (lab roster 7) (label_readback 7) unitLabel unitOK

def donor (i : Fin 13) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 13) :
    CatalogBankOK (r:=783) (b:=81) (M:=mass) (next:=next) (donor i) (7 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 783 81 (mass (donor i)) (mass (next (donor i))) 49
    (mass (donor i)-(81-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 13) : (spec i).receiverStart = start 7 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 13) : next (donor i) ≠ 7 := by
  fin_cases i <;> decide +kernel

def catalogBankR7 (i : Fin 13) : CatalogBank roster next frameR7 (7 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 7) (label_readback 7) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR7 : CatalogMiddle roster next frameR7 (7 : Fin 16) (Fin 34) (Fin 13) (Fin 47) where
  unit := unitBlockR7
  bank := catalogBankR7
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

private theorem maskPaint (i : Fin 13) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 7 := by
  fin_cases i <;> decide +kernel

def maskR7 (i : Fin 13) : CatalogMaskTrace (middleR7.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 13) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 47) (i : Fin 13) (h : middleR7.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R7


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R7
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R7
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 32) :
    some (unitBlockR7.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 13) (j : Fin 32) :
    ((catalogBankR7 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR7 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_81_145_R7.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 47) (j : Fin 32) :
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

theorem tagAgreeR7 (s : Fin 47) (j : Fin 32) : R7.rawTag s j = middleR7.tag s j :=
  rawBands.tag_eq_of_readback 7 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR7.tag middleTagValue s j

#print axioms tagAgreeR7
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R7


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R7
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1681145_receiver7 :
    Nonempty (PairedReceiptCertificate (b:=81) (c:=145) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (7 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR7 tagAgreeR7 maskR7 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1681145_receiver7
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R7
