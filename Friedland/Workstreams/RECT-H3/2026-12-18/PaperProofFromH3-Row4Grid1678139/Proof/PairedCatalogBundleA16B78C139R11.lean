import PairedInputA16B78C139
import PairedInputA16B78C139Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R11
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 45) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438]
  | 1 => [some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 423,some 422,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438]
  | 2 => [some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 424,some 422,some 423,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438]
  | 3 => [some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 425,some 422,some 423,some 424,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438]
  | 4 => [some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 426,some 422,some 423,some 424,some 425,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438]
  | 5 => [some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 427,some 422,some 423,some 424,some 425,some 426,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438]
  | 6 => [some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 428,some 422,some 423,some 424,some 425,some 426,some 427,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438]
  | 7 => [some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 429,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438]
  | 8 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 440,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 9 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 441,some 440,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 10 => [some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 442,some 440,some 441,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 443,some 440,some 441,some 442,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 444,some 440,some 441,some 442,some 443,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 445,some 440,some 441,some 442,some 443,some 444,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 449,some 440,some 441,some 442,some 443,some 444,some 445,none,none,none,none,none,none,none]
  | 15 => [some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 437,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 438,some 396]
  | 16 => [some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 438,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 437,some 397]
  | 17 => [some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 439,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 437,some 398]
  | 18 => [some 273,some 274,some 275,some 276,some 430,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 380,some 467,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 468]
  | 19 => [some 277,some 278,some 279,some 280,some 431,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 381,some 468,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467]
  | 20 => [some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 432,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 382]
  | 21 => [some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 433,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 383]
  | 22 => [some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 434,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 393]
  | 23 => [some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 435,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 394]
  | 24 => [some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 436,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 395]
  | 25 => [some 416,some 417,some 418,some 419,some 420,some 450,some 440,some 441,some 442,some 443,some 444,some 445,some 449,some 378,some 465,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 466,some 467,some 468]
  | 26 => [some 421,some 563,some 564,some 565,some 566,some 451,some 440,some 441,some 442,some 443,some 444,some 445,some 449,some 379,some 466,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 467,some 468]
  | 27 => [some 567,some 568,some 569,some 570,some 571,some 572,some 446,some 440,some 441,some 442,some 443,some 444,some 445,some 375,some 453,some 452,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | 28 => [some 573,some 574,some 575,some 576,some 577,some 578,some 447,some 440,some 441,some 442,some 443,some 444,some 445,some 376,some 454,some 452,some 453,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | 29 => [some 579,some 580,some 581,some 582,some 583,some 584,some 448,some 440,some 441,some 442,some 443,some 444,some 445,some 377,some 455,some 452,some 453,some 454,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | 30 => [some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 399,none,none,none,none,none,none,none,none,none,none]
  | 31 => [some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 400,some 399,none,none,none,none,none,none,none,none,none]
  | 32 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 401,some 399,some 400,none,none,none,none,none,none,none,none]
  | 33 => [some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 403,some 399,some 400,some 401,none,none,none,none,none,none]
  | 34 => [some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 404,some 399,some 400,some 401,some 403,none,none,none,none,none]
  | 35 => [some 687,some 688,some 689,some 690,some 691,some 692,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 456,some 452,some 453,some 454,some 455,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | 36 => [some 693,some 694,some 695,some 696,some 697,some 698,some 385,some 384,some 386,some 387,some 388,some 389,some 390,some 391,some 457,some 452,some 453,some 454,some 455,some 456,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | 37 => [some 699,some 700,some 701,some 702,some 703,some 704,some 386,some 384,some 385,some 387,some 388,some 389,some 390,some 391,some 458,some 452,some 453,some 454,some 455,some 456,some 457,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | 38 => [some 705,some 706,some 707,some 708,some 709,some 710,some 387,some 384,some 385,some 386,some 388,some 389,some 390,some 391,some 459,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | 39 => [some 711,some 712,some 713,some 714,some 715,some 716,some 388,some 384,some 385,some 386,some 387,some 389,some 390,some 391,some 460,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | 40 => [some 717,some 718,some 719,some 720,some 721,some 722,some 389,some 384,some 385,some 386,some 387,some 388,some 390,some 391,some 461,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | 41 => [some 723,some 724,some 725,some 726,some 727,some 728,some 390,some 384,some 385,some 386,some 387,some 388,some 389,some 391,some 462,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 463,some 464,some 465,some 466,some 467,some 468]
  | 42 => [some 729,some 730,some 731,some 732,some 733,some 734,some 391,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 463,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 464,some 465,some 466,some 467,some 468]
  | 43 => [some 735,some 736,some 737,some 738,some 739,some 740,some 392,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 464,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 465,some 466,some 467,some 468]
  | 44 => [some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 402,some 399,some 400,some 401,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468]
  | _ => []

def thirdLabels (i : Fin 45) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422,422]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423,423]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424,424]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425,425]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426,426]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427,427]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428,428]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429,429]
  | 8 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440,440]
  | 9 => [126,127,128,129,130,131,132,133,134,135,136,137,138,139,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441,441]
  | 10 => [140,141,142,143,144,145,146,147,148,149,150,151,152,153,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442,442]
  | 11 => [154,155,156,157,158,159,160,161,162,163,164,165,166,167,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443,443]
  | 12 => [168,169,170,171,172,173,174,175,176,177,178,179,180,181,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444,444]
  | 13 => [182,183,184,185,186,187,188,189,190,191,192,193,194,195,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445,445]
  | 14 => [196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,449,449,449,449,449,449,449,449,449,449,449,449,449,449]
  | 15 => [213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,437,437,437,437,437,437,437,437,437,437,396]
  | 16 => [233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,438,438,438,438,438,438,438,438,438,438,397]
  | 17 => [253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,439,439,439,439,439,439,439,439,439,439,398]
  | 18 => [273,274,275,276,430,430,430,430,430,430,430,430,430,380,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467,467]
  | 19 => [277,278,279,280,431,431,431,431,431,431,431,431,431,381,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468,468]
  | 20 => [281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,432,432,432,432,432,432,432,432,432,382]
  | 21 => [302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,433,433,433,433,433,433,433,433,433,383]
  | 22 => [323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,434,434,434,434,434,434,434,434,434,393]
  | 23 => [344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,435,435,435,435,435,435,435,435,435,394]
  | 24 => [365,366,367,368,369,370,371,372,373,374,405,406,407,408,409,410,411,412,413,414,415,436,436,436,436,436,436,436,436,436,395]
  | 25 => [416,417,418,419,420,450,450,450,450,450,450,450,450,378,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465]
  | 26 => [421,563,564,565,566,451,451,451,451,451,451,451,451,379,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466]
  | 27 => [567,568,569,570,571,572,446,446,446,446,446,446,446,375,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453,453]
  | 28 => [573,574,575,576,577,578,447,447,447,447,447,447,447,376,454,454,454,454,454,454,454,454,454,454,454,454,454,454,454,454,454]
  | 29 => [579,580,581,582,583,584,448,448,448,448,448,448,448,377,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455]
  | 30 => [585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,399,399,399,399,399,399,399,399,399,399,399]
  | 31 => [605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,400,400,400,400,400,400,400,400,400,400,400]
  | 32 => [625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,401,401,401,401,401,401,401,401,401,401,401]
  | 33 => [645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,403,403,403,403,403,403,403,403,403,403]
  | 34 => [666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,404,404,404,404,404,404,404,404,404,404]
  | 35 => [687,688,689,690,691,692,384,384,384,384,384,384,384,384,456,456,456,456,456,456,456,456,456,456,456,456,456,456,456,456,456]
  | 36 => [693,694,695,696,697,698,385,385,385,385,385,385,385,385,457,457,457,457,457,457,457,457,457,457,457,457,457,457,457,457,457]
  | 37 => [699,700,701,702,703,704,386,386,386,386,386,386,386,386,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458,458]
  | 38 => [705,706,707,708,709,710,387,387,387,387,387,387,387,387,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459,459]
  | 39 => [711,712,713,714,715,716,388,388,388,388,388,388,388,388,460,460,460,460,460,460,460,460,460,460,460,460,460,460,460,460,460]
  | 40 => [717,718,719,720,721,722,389,389,389,389,389,389,389,389,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461,461]
  | 41 => [723,724,725,726,727,728,390,390,390,390,390,390,390,390,462,462,462,462,462,462,462,462,462,462,462,462,462,462,462,462,462]
  | 42 => [729,730,731,732,733,734,391,391,391,391,391,391,391,391,463,463,463,463,463,463,463,463,463,463,463,463,463,463,463,463,463]
  | 43 => [735,736,737,738,739,740,392,392,392,392,392,392,392,392,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464,464]
  | 44 => [741,742,743,744,745,746,747,748,749,750,402,402,402,402,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452,452]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257282852399214341694423040,2515179687399399878054645825,3772769643518096686921031810,5030359524715191569828556995,6287949405893995046015877380,7545539287072794056527728965,8803129168251593065949327750,11318001901829606417065083400,12575898736829791953425306185,13833488692948488762291692170,15091078574145583645199217355,16348668455324387121386537740,17606258336503186131898389325,18863848217681985141302944654,20121438098860498207907836879,21379023182714902149729420304,21379027980039583160162653265,25151797623575694245576123537,26409080475975194530121073940,26409387504754779197847983445,27666977385933578207269311829,28924567267112372748833875350,30182152350966495215678748119,26389426435324368810770794008,37471937338085522396218546467,30182157148291176226282194975,23871175710455639308815930969,35188563554726121039713887572,52798813265363840834342589341,323593835,0,0,0,0,0,35212511875681691183553708032,37727696435363684339806488348,38985281519218088281628075934,38985286316542769292061308895,40242876197721568301482641439,41500466078900367310886930464,42758055960060865978982340705,43995995999364546595224430754,46530825602444341502622447843,50303590449827279296609806757,54056715048794652727761603112,864593043310424318960122603] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 139 mass next (11 : Fin 16) :=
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
      (pivotBlock T ((markRows (b:=139) (thirdHead roster next noFixed 11)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 11))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R11


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R11
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 45) : (rawLabels s).length=31 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (11 : Fin 16) 751)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 45) (j : Fin 31) : Option (Fin 751) :=
  rawBands.tag (11 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 78 mass)
    (x : RawVar 751 78 → ℂ) (z : ListOf 751 139) (hx : ChartsAt roster next F x)
    (s : Fin 45) (j : Fin 31) {m : Fin 751} (hm : rawTag s j=some m) :
    box (axis (11 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (11 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R11


namespace RectangularH3.SmallWide.Split186.Pilot16_78_139_R11

def spec (i : Fin 12) : BankSpec :=
  match i.val with
  | 0 => ⟨422,469,516,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[112,113,114,115,116,117,118,119,120,121,122,123,124,125],[]⟩
  | 1 => ⟨422,469,516,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[126,127,128,129,130,131,132,133,134,135,136,137,138,139],[]⟩
  | 2 => ⟨422,469,516,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[140,141,142,143,144,145,146,147,148,149,150,151,152,153],[]⟩
  | 3 => ⟨422,469,516,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15],[154,155,156,157,158,159,160,161,162,163,164,165,166,167],[]⟩
  | 4 => ⟨422,469,516,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15],[168,169,170,171,172,173,174,175,176,177,178,179,180,181],[]⟩
  | 5 => ⟨422,469,516,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15],[182,183,184,185,186,187,188,189,190,191,192,193,194,195],[]⟩
  | 6 => ⟨422,469,516,18,[27,18,19,20,21,22,23],[9,10,11,12,13,14,15],[196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212],[]⟩
  | 7 => ⟨375,422,516,18,[24],[6,7,8,9,10,11,12,13,14,15],[585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604],[]⟩
  | 8 => ⟨375,422,516,18,[25,24],[7,8,9,10,11,12,13,14,15],[605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624],[]⟩
  | 9 => ⟨375,422,516,18,[26,24,25],[8,9,10,11,12,13,14,15],[625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644],[]⟩
  | 10 => ⟨375,422,516,18,[28,24,25,26],[10,11,12,13,14,15],[645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665],[]⟩
  | 11 => ⟨375,422,516,18,[29,24,25,26,28],[11,12,13,14,15],[666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 12) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 6 => [17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  | 7 => [20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 8 => [20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 9 => [20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 10 => [21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 11 => [21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | _ => []

def rawRow (i : Fin 45) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B78C139.R11.rawLabels i

def donorMass (i : Fin 12) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 12) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 12) : ℕ := (#[9,9,9,9,9,9,9,8,8,8,8,8] : Array ℕ)[i.val]!
def offset (i : Fin 12) : ℕ := (#[0,1,2,3,4,5,9,6,7,8,10,11] : Array ℕ)[i.val]!
def seat (i : Fin 12) : ℕ := (#[8,9,10,11,12,13,14,30,31,32,33,34] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot16_78_139_R11



namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R11
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R11
noncomputable section

def unitSeat (i : Fin 33) : Fin 45 := (#[0,1,2,3,4,5,6,7,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def bankSeat (i : Fin 12) : Fin 45 := ⟨RectangularH3.SmallWide.Split186.Pilot16_78_139_R11.seat i % 45,Nat.mod_lt _ (by decide : 0 < 45)⟩
def maskedTailNat (i : Fin 12) : ℕ := (#[0,1,2,3,4,5,9,6,7,8,10,11] : Array ℕ)[i.val]!
def middleDecode (s : Fin 45) : Fin 33 ⊕ Fin 12 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32] : Array (Fin 33 ⊕ Fin 12))[s.val]!

theorem seat_readback (s : Fin 45) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 33) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,423,422,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,424,422,423,425,426,427,428,429,430,431,432,433,434,435,436,437,438]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,425,422,423,424,426,427,428,429,430,431,432,433,434,435,436,437,438]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,426,422,423,424,425,427,428,429,430,431,432,433,434,435,436,437,438]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,427,422,423,424,425,426,428,429,430,431,432,433,434,435,436,437,438]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,428,422,423,424,425,426,427,429,430,431,432,433,434,435,436,437,438]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,429,422,423,424,425,426,427,428,430,431,432,433,434,435,436,437,438]
  | 8 => [213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,437,422,423,424,425,426,427,428,429,438,396]
  | 9 => [233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,438,422,423,424,425,426,427,428,429,437,397]
  | 10 => [253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,439,422,423,424,425,426,427,428,429,437,398]
  | 11 => [273,274,275,276,430,422,423,424,425,426,427,428,429,380,467,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,468]
  | 12 => [277,278,279,280,431,422,423,424,425,426,427,428,429,381,468,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467]
  | 13 => [281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,432,422,423,424,425,426,427,428,429,382]
  | 14 => [302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,433,422,423,424,425,426,427,428,429,383]
  | 15 => [323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,434,422,423,424,425,426,427,428,429,393]
  | 16 => [344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,435,422,423,424,425,426,427,428,429,394]
  | 17 => [365,366,367,368,369,370,371,372,373,374,405,406,407,408,409,410,411,412,413,414,415,436,422,423,424,425,426,427,428,429,395]
  | 18 => [416,417,418,419,420,450,440,441,442,443,444,445,449,378,465,452,453,454,455,456,457,458,459,460,461,462,463,464,466,467,468]
  | 19 => [421,563,564,565,566,451,440,441,442,443,444,445,449,379,466,452,453,454,455,456,457,458,459,460,461,462,463,464,465,467,468]
  | 20 => [567,568,569,570,571,572,446,440,441,442,443,444,445,375,453,452,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468]
  | 21 => [573,574,575,576,577,578,447,440,441,442,443,444,445,376,454,452,453,455,456,457,458,459,460,461,462,463,464,465,466,467,468]
  | 22 => [579,580,581,582,583,584,448,440,441,442,443,444,445,377,455,452,453,454,456,457,458,459,460,461,462,463,464,465,466,467,468]
  | 23 => [687,688,689,690,691,692,384,385,386,387,388,389,390,391,456,452,453,454,455,457,458,459,460,461,462,463,464,465,466,467,468]
  | 24 => [693,694,695,696,697,698,385,384,386,387,388,389,390,391,457,452,453,454,455,456,458,459,460,461,462,463,464,465,466,467,468]
  | 25 => [699,700,701,702,703,704,386,384,385,387,388,389,390,391,458,452,453,454,455,456,457,459,460,461,462,463,464,465,466,467,468]
  | 26 => [705,706,707,708,709,710,387,384,385,386,388,389,390,391,459,452,453,454,455,456,457,458,460,461,462,463,464,465,466,467,468]
  | 27 => [711,712,713,714,715,716,388,384,385,386,387,389,390,391,460,452,453,454,455,456,457,458,459,461,462,463,464,465,466,467,468]
  | 28 => [717,718,719,720,721,722,389,384,385,386,387,388,390,391,461,452,453,454,455,456,457,458,459,460,462,463,464,465,466,467,468]
  | 29 => [723,724,725,726,727,728,390,384,385,386,387,388,389,391,462,452,453,454,455,456,457,458,459,460,461,463,464,465,466,467,468]
  | 30 => [729,730,731,732,733,734,391,384,385,386,387,388,389,390,463,452,453,454,455,456,457,458,459,460,461,462,464,465,466,467,468]
  | 31 => [735,736,737,738,739,740,392,384,385,386,387,388,389,390,464,452,453,454,455,456,457,458,459,460,461,462,463,465,466,467,468]
  | 32 => [741,742,743,744,745,746,747,748,749,750,402,399,400,401,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468]
  | _ => []


abbrev frameR11 : MidFrames 78 mass := catalogFrames massFits massOverlap (11 : Fin 16)

private theorem unitOK (i : Fin 33) : UnitListOK 751 (start 11) (mass 11) 31 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR11 : UnitBlock (I:=Fin 33) (b:=78) (lab roster (11 : Fin 16)) :=
  listedUnitBlock (lab roster 11) (label_readback 11) unitLabel unitOK

def donor (i : Fin 12) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 12) :
    CatalogBankOK (r:=751) (b:=78) (M:=mass) (next:=next) (donor i) (11 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 751 78 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(78-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 12) : (spec i).receiverStart = start 11 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 12) : next (donor i) ≠ 11 := by
  fin_cases i <;> decide +kernel

def catalogBankR11 (i : Fin 12) : CatalogBank roster next frameR11 (11 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 11) (label_readback 11) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR11 : CatalogMiddle roster next frameR11 (11 : Fin 16) (Fin 33) (Fin 12) (Fin 45) where
  unit := unitBlockR11
  bank := catalogBankR11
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

private theorem maskPaint (i : Fin 12) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 11 := by
  fin_cases i <;> decide +kernel

def maskR11 (i : Fin 12) : CatalogMaskTrace (middleR11.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR11.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 12) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 45) (i : Fin 12) (h : middleR11.decode s = .inr i)
    (k : Fin (middleR11.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR11.bank i).order (.inl (.inr k))).val]! =
      start (middleR11.bank i).donor + coreWidth (middleR11.bank i).donor
        + (maskR11 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR11.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR11.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR11
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R11


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R11
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R11
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 33) (j : Fin 31) :
    some (unitBlockR11.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 31, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 12) (j : Fin 31) :
    ((catalogBankR11 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR11 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_78_139_R11.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 45) (j : Fin 31) :
    (middleR11.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR11,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR11,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR11 (s : Fin 45) (j : Fin 31) : R11.rawTag s j = middleR11.tag s j :=
  rawBands.tag_eq_of_readback 11 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR11.tag middleTagValue s j

#print axioms tagAgreeR11
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R11


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R11
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1678139_receiver11 :
    Nonempty (PairedReceiptCertificate (b:=78) (c:=139) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (11 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR11 tagAgreeR11 maskR11 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1678139_receiver11
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R11
