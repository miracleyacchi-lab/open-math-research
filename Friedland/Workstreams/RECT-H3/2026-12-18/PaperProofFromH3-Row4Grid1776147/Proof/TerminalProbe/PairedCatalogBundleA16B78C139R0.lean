import PairedInputA16B78C139
import PairedInputA16B78C139Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 46) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673]
  | 1 => [some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 658,some 657,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673]
  | 2 => [some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 659,some 657,some 658,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673]
  | 3 => [some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 660,some 657,some 658,some 659,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673]
  | 4 => [some 106,some 107,some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 661,some 657,some 658,some 659,some 660,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673]
  | 5 => [some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 662,some 657,some 658,some 659,some 660,some 661,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673]
  | 6 => [some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 663,some 657,some 658,some 659,some 660,some 661,some 662,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673]
  | 7 => [some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 664,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673]
  | 8 => [some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 675,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 9 => [some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 676,some 675,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 10 => [some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 677,some 675,some 676,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 678,some 675,some 676,some 677,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 679,some 675,some 676,some 677,some 678,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 680,some 675,some 676,some 677,some 678,some 679,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 681,some 675,some 676,some 677,some 678,some 679,some 680,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 672,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 673,some 630]
  | 16 => [some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 673,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 672,some 631]
  | 17 => [some 313,some 314,some 315,some 316,some 317,some 674,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 672,some 689,some 687,some 688,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 18 => [some 318,some 319,some 320,some 321,some 322,some 665,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 612,some 690,some 687,some 688,some 689,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 19 => [some 323,some 324,some 325,some 326,some 327,some 666,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 613,some 691,some 687,some 688,some 689,some 690,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 20 => [some 328,some 329,some 330,some 331,some 332,some 667,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 614,some 692,some 687,some 688,some 689,some 690,some 691,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 21 => [some 333,some 334,some 335,some 336,some 337,some 668,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 615,some 693,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 22 => [some 338,some 339,some 340,some 341,some 342,some 669,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 616,some 694,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 23 => [some 343,some 344,some 345,some 346,some 347,some 670,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 628,some 695,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 24 => [some 348,some 349,some 350,some 351,some 352,some 671,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 629,some 696,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 25 => [some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 682,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 626,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625]
  | 26 => [some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 683,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 627,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625]
  | 27 => [some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 684,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 636,some 632,some 633,some 634,some 635]
  | 28 => [some 400,some 401,some 402,some 403,some 404,some 405,some 685,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 610,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 29 => [some 406,some 407,some 408,some 409,some 410,some 411,some 686,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 611,some 688,some 687,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703]
  | 30 => [some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 632,none,none,none,none,none,none,none,none,none,none,none,none]
  | 31 => [some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 633,some 632,none,none,none,none,none,none,none,none,none,none,none]
  | 32 => [some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 634,some 632,some 633,none,none,none,none,none,none,none,none,none,none]
  | 33 => [some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 635,some 632,some 633,some 634,none,none,none,none,none,none,none,none,none]
  | 34 => [some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 637,some 632,some 633,some 634,some 635,none,none,none,none,none,none,none]
  | 35 => [some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 638,some 632,some 633,some 634,some 635,some 637,none,none,none,none,none,none]
  | 36 => [some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 639,some 632,some 633,some 634,some 635,some 637,some 638,none,none,none,none,none]
  | 37 => [some 548,some 549,some 550,some 551,some 552,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 697,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 698,some 699,some 700,some 701,some 702,some 703]
  | 38 => [some 553,some 554,some 555,some 556,some 557,some 618,some 617,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 698,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 699,some 700,some 701,some 702,some 703]
  | 39 => [some 558,some 559,some 560,some 561,some 562,some 619,some 617,some 618,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 699,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 700,some 701,some 702,some 703]
  | 40 => [some 563,some 564,some 565,some 566,some 567,some 620,some 617,some 618,some 619,some 621,some 622,some 623,some 624,some 625,some 626,some 700,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 701,some 702,some 703]
  | 41 => [some 568,some 569,some 570,some 571,some 572,some 621,some 617,some 618,some 619,some 620,some 622,some 623,some 624,some 625,some 626,some 701,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 702,some 703]
  | 42 => [some 573,some 574,some 575,some 576,some 577,some 622,some 617,some 618,some 619,some 620,some 621,some 623,some 624,some 625,some 626,some 702,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 703]
  | 43 => [some 578,some 579,some 580,some 581,some 582,some 623,some 617,some 618,some 619,some 620,some 621,some 622,some 624,some 625,some 626,some 703,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702]
  | 44 => [some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 624,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 625,some 626]
  | 45 => [some 605,some 606,some 607,some 608,some 609,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 625,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 626]
  | _ => []

def thirdLabels (i : Fin 46) : List ℕ :=
  match i.val with
  | 0 => [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657]
  | 1 => [61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658]
  | 2 => [76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659]
  | 3 => [91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660]
  | 4 => [106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661]
  | 5 => [121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662]
  | 6 => [136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663]
  | 7 => [151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664]
  | 8 => [166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675,675]
  | 9 => [181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676,676]
  | 10 => [196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677,677]
  | 11 => [211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678,678]
  | 12 => [226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679]
  | 13 => [241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680]
  | 14 => [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681]
  | 15 => [271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,672,672,672,672,672,672,672,672,672,672,630]
  | 16 => [292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,673,673,673,673,673,673,673,673,673,673,631]
  | 17 => [313,314,315,316,317,674,674,674,674,674,674,674,674,674,674,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689]
  | 18 => [318,319,320,321,322,665,665,665,665,665,665,665,665,665,612,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690]
  | 19 => [323,324,325,326,327,666,666,666,666,666,666,666,666,666,613,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691]
  | 20 => [328,329,330,331,332,667,667,667,667,667,667,667,667,667,614,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692]
  | 21 => [333,334,335,336,337,668,668,668,668,668,668,668,668,668,615,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693]
  | 22 => [338,339,340,341,342,669,669,669,669,669,669,669,669,669,616,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694]
  | 23 => [343,344,345,346,347,670,670,670,670,670,670,670,670,670,628,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695]
  | 24 => [348,349,350,351,352,671,671,671,671,671,671,671,671,671,629,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696]
  | 25 => [353,354,355,356,357,358,359,360,361,362,363,364,365,366,682,682,682,682,682,682,682,682,626,626,626,626,626,626,626,626,626,626]
  | 26 => [367,368,369,370,371,372,373,374,375,376,377,378,379,380,683,683,683,683,683,683,683,683,627,627,627,627,627,627,627,627,627,627]
  | 27 => [381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,684,684,684,684,684,684,684,684,636,636,636,636,636]
  | 28 => [400,401,402,403,404,405,685,685,685,685,685,685,685,685,610,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687]
  | 29 => [406,407,408,409,410,411,686,686,686,686,686,686,686,686,611,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688]
  | 30 => [412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,632,632,632,632,632,632,632,632,632,632,632,632,632]
  | 31 => [431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,633,633,633,633,633,633,633,633,633,633,633,633,633]
  | 32 => [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,634,634,634,634,634,634,634,634,634,634,634,634,634]
  | 33 => [469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,635,635,635,635,635,635,635,635,635,635,635,635,635]
  | 34 => [488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,637,637,637,637,637,637,637,637,637,637,637,637]
  | 35 => [508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,638,638,638,638,638,638,638,638,638,638,638,638]
  | 36 => [528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,639,639,639,639,639,639,639,639,639,639,639,639]
  | 37 => [548,549,550,551,552,617,617,617,617,617,617,617,617,617,617,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697]
  | 38 => [553,554,555,556,557,618,618,618,618,618,618,618,618,618,618,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698]
  | 39 => [558,559,560,561,562,619,619,619,619,619,619,619,619,619,619,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699]
  | 40 => [563,564,565,566,567,620,620,620,620,620,620,620,620,620,620,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700]
  | 41 => [568,569,570,571,572,621,621,621,621,621,621,621,621,621,621,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701]
  | 42 => [573,574,575,576,577,622,622,622,622,622,622,622,622,622,622,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702]
  | 43 => [578,579,580,581,582,623,623,623,623,623,623,623,623,623,623,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703]
  | 44 => [583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,624,624,624,624,624,624,624,624,624,624]
  | 45 => [605,606,607,608,609,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,625,625,625,625,625,625,625,625,625,625]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,0,0,1257585083854117998988099584,2515179687399399878054645825,3772769642365175182314184834,5030359524696895696342364355,6287949405893709104273178884,7545539287072789588671222085,8803129168251592996139065734,10060719049430392074279875015,11318308930609191084774949384,12575898811787990094213059145,13833488692966789103634653834,15091078574145588113055990475,16348668455324387122477323084,18844198375788566406797779854,18863848217681985141319988175,20121438098860784150741054415,22636310832438511559023592464,26409382707430093719557973138,30182157073332978015513699669,32677687068755355510432437848,33954921994502892243942745754,33954926791827573254375978715,37727696360405772140761171740,38965636474649350557539100574,38985286316542769292061308895,40242876197721568301482641375,41500466078900367310886930464,42758055960079161852468533345,44015645766299767188958619810,44015645841257965329746639075,45273235722436764339167971620,49045698337193290756871309604,52818770212184872917405956583,55333954771867156344728369834,56591539855721274413526731564,54056403146538658983079955309,45253245719050311968483810156,56591544653045955423959964525,30162195404142621575405375533,35231854612464511097040344079,54056403146539230868743726173,0,0,0] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 139 mass next (0 : Fin 16) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 46) : thirdData.check start 751 32 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 46) (j : Fin 32) : Fin 751 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 46) (j : Fin 32) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 46) : (thirdLabels i).length=32 := (thirdChecks i).1

theorem third (T : Fin 93 ⊕ Fin 46 ≃ Fin 139) :
    ∃ q : RawVar 751 139 → ℂ,
      (pivotBlock T ((markRows (b:=139) (thirdHead roster next noFixed 0)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 0))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R0


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 46) : (rawLabels s).length=32 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (0 : Fin 16) 751)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 46) (j : Fin 32) : Option (Fin 751) :=
  rawBands.tag (0 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 78 mass)
    (x : RawVar 751 78 → ℂ) (z : ListOf 751 139) (hx : ChartsAt roster next F x)
    (s : Fin 46) (j : Fin 32) {m : Fin 751} (hm : rawTag s j=some m) :
    box (axis (0 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (0 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R0


namespace RectangularH3.SmallWide.Split186.Pilot16_78_139_R0

def spec (i : Fin 14) : BankSpec :=
  match i.val with
  | 0 => ⟨657,704,0,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[166,167,168,169,170,171,172,173,174,175,176,177,178,179,180],[]⟩
  | 1 => ⟨657,704,0,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[181,182,183,184,185,186,187,188,189,190,191,192,193,194,195],[]⟩
  | 2 => ⟨657,704,0,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[196,197,198,199,200,201,202,203,204,205,206,207,208,209,210],[]⟩
  | 3 => ⟨657,704,0,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15],[211,212,213,214,215,216,217,218,219,220,221,222,223,224,225],[]⟩
  | 4 => ⟨657,704,0,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15],[226,227,228,229,230,231,232,233,234,235,236,237,238,239,240],[]⟩
  | 5 => ⟨657,704,0,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15],[241,242,243,244,245,246,247,248,249,250,251,252,253,254,255],[]⟩
  | 6 => ⟨657,704,0,18,[24,18,19,20,21,22,23],[6,7,8,9,10,11,12,13,14,15],[256,257,258,259,260,261,262,263,264,265,266,267,268,269,270],[]⟩
  | 7 => ⟨610,657,0,18,[22],[4,5,6,7,8,9,10,11,12,13,14,15],[412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430],[]⟩
  | 8 => ⟨610,657,0,18,[23,22],[5,6,7,8,9,10,11,12,13,14,15],[431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449],[]⟩
  | 9 => ⟨610,657,0,18,[24,22,23],[6,7,8,9,10,11,12,13,14,15],[450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468],[]⟩
  | 10 => ⟨610,657,0,18,[25,22,23,24],[7,8,9,10,11,12,13,14,15],[469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487],[]⟩
  | 11 => ⟨610,657,0,18,[27,22,23,24,25],[9,10,11,12,13,14,15],[488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507],[]⟩
  | 12 => ⟨610,657,0,18,[28,22,23,24,25,27],[10,11,12,13,14,15],[508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527],[]⟩
  | 13 => ⟨610,657,0,18,[29,22,23,24,25,27,28],[11,12,13,14,15],[528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 14) : List ℕ :=
  match i.val with
  | 0 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 1 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 2 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 3 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 4 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 5 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 6 => [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | 7 => [19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 8 => [19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 9 => [19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 10 => [19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 11 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 12 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 13 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | _ => []

def rawRow (i : Fin 46) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B78C139.R0.rawLabels i

def donorMass (i : Fin 14) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 14) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 14) : ℕ := (#[14,14,14,14,14,14,14,13,13,13,13,13,13,13] : Array ℕ)[i.val]!
def offset (i : Fin 14) : ℕ := (#[0,1,2,3,4,5,6,4,5,6,7,9,10,11] : Array ℕ)[i.val]!
def seat (i : Fin 14) : ℕ := (#[8,9,10,11,12,13,14,30,31,32,33,34,35,36] : Array ℕ)[i.val]!

def rawTag (i : Fin 14) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 46,Nat.mod_lt _ (by decide : 0 < 46)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 14) : BankOK 751 78 (donorMass i) (successorMass i) 46
    (donorMass i-(78-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 14) : (receipt i).length=32 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 14) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 14) : (receipt i).all (fun j => j<32)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 14) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_78_139_R0



namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R0
noncomputable section

def unitSeat (i : Fin 32) : Fin 46 := (#[0,1,2,3,4,5,6,7,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,37,38,39,40,41,42,43,44,45] : Array (Fin 46))[i.val]!
def bankSeat (i : Fin 14) : Fin 46 := ⟨RectangularH3.SmallWide.Split186.Pilot16_78_139_R0.seat i % 46,Nat.mod_lt _ (by decide : 0 < 46)⟩
def maskedTailNat (i : Fin 14) : ℕ := (#[0,1,2,3,4,5,6,4,5,6,7,9,10,11] : Array ℕ)[i.val]!
def middleDecode (s : Fin 46) : Fin 32 ⊕ Fin 14 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inr 13,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31] : Array (Fin 32 ⊕ Fin 14))[s.val]!

theorem seat_readback (s : Fin 46) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 32) : List ℕ :=
  match i.val with
  | 0 => [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673]
  | 1 => [61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,658,657,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673]
  | 2 => [76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,659,657,658,660,661,662,663,664,665,666,667,668,669,670,671,672,673]
  | 3 => [91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,660,657,658,659,661,662,663,664,665,666,667,668,669,670,671,672,673]
  | 4 => [106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,661,657,658,659,660,662,663,664,665,666,667,668,669,670,671,672,673]
  | 5 => [121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,662,657,658,659,660,661,663,664,665,666,667,668,669,670,671,672,673]
  | 6 => [136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,663,657,658,659,660,661,662,664,665,666,667,668,669,670,671,672,673]
  | 7 => [151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,664,657,658,659,660,661,662,663,665,666,667,668,669,670,671,672,673]
  | 8 => [271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,672,657,658,659,660,661,662,663,664,673,630]
  | 9 => [292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,673,657,658,659,660,661,662,663,664,672,631]
  | 10 => [313,314,315,316,317,674,657,658,659,660,661,662,663,664,672,689,687,688,690,691,692,693,694,695,696,697,698,699,700,701,702,703]
  | 11 => [318,319,320,321,322,665,657,658,659,660,661,662,663,664,612,690,687,688,689,691,692,693,694,695,696,697,698,699,700,701,702,703]
  | 12 => [323,324,325,326,327,666,657,658,659,660,661,662,663,664,613,691,687,688,689,690,692,693,694,695,696,697,698,699,700,701,702,703]
  | 13 => [328,329,330,331,332,667,657,658,659,660,661,662,663,664,614,692,687,688,689,690,691,693,694,695,696,697,698,699,700,701,702,703]
  | 14 => [333,334,335,336,337,668,657,658,659,660,661,662,663,664,615,693,687,688,689,690,691,692,694,695,696,697,698,699,700,701,702,703]
  | 15 => [338,339,340,341,342,669,657,658,659,660,661,662,663,664,616,694,687,688,689,690,691,692,693,695,696,697,698,699,700,701,702,703]
  | 16 => [343,344,345,346,347,670,657,658,659,660,661,662,663,664,628,695,687,688,689,690,691,692,693,694,696,697,698,699,700,701,702,703]
  | 17 => [348,349,350,351,352,671,657,658,659,660,661,662,663,664,629,696,687,688,689,690,691,692,693,694,695,697,698,699,700,701,702,703]
  | 18 => [353,354,355,356,357,358,359,360,361,362,363,364,365,366,682,675,676,677,678,679,680,681,626,617,618,619,620,621,622,623,624,625]
  | 19 => [367,368,369,370,371,372,373,374,375,376,377,378,379,380,683,675,676,677,678,679,680,681,627,617,618,619,620,621,622,623,624,625]
  | 20 => [381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,684,675,676,677,678,679,680,681,636,632,633,634,635]
  | 21 => [400,401,402,403,404,405,685,675,676,677,678,679,680,681,610,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703]
  | 22 => [406,407,408,409,410,411,686,675,676,677,678,679,680,681,611,688,687,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703]
  | 23 => [548,549,550,551,552,617,618,619,620,621,622,623,624,625,626,697,687,688,689,690,691,692,693,694,695,696,698,699,700,701,702,703]
  | 24 => [553,554,555,556,557,618,617,619,620,621,622,623,624,625,626,698,687,688,689,690,691,692,693,694,695,696,697,699,700,701,702,703]
  | 25 => [558,559,560,561,562,619,617,618,620,621,622,623,624,625,626,699,687,688,689,690,691,692,693,694,695,696,697,698,700,701,702,703]
  | 26 => [563,564,565,566,567,620,617,618,619,621,622,623,624,625,626,700,687,688,689,690,691,692,693,694,695,696,697,698,699,701,702,703]
  | 27 => [568,569,570,571,572,621,617,618,619,620,622,623,624,625,626,701,687,688,689,690,691,692,693,694,695,696,697,698,699,700,702,703]
  | 28 => [573,574,575,576,577,622,617,618,619,620,621,623,624,625,626,702,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,703]
  | 29 => [578,579,580,581,582,623,617,618,619,620,621,622,624,625,626,703,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702]
  | 30 => [583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,624,617,618,619,620,621,622,623,625,626]
  | 31 => [605,606,607,608,609,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,625,617,618,619,620,621,622,623,624,626]
  | _ => []


abbrev frameR0 : MidFrames 78 mass := catalogFrames massFits massOverlap (0 : Fin 16)

private theorem unitOK (i : Fin 32) : UnitListOK 751 (start 0) (mass 0) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR0 : UnitBlock (I:=Fin 32) (b:=78) (lab roster (0 : Fin 16)) :=
  listedUnitBlock (lab roster 0) (label_readback 0) unitLabel unitOK

def donor (i : Fin 14) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 14) :
    CatalogBankOK (r:=751) (b:=78) (M:=mass) (next:=next) (donor i) (0 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 751 78 (mass (donor i)) (mass (next (donor i))) 46
    (mass (donor i)-(78-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 14) : (spec i).receiverStart = start 0 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 14) : next (donor i) ≠ 0 := by
  fin_cases i <;> decide +kernel

def catalogBankR0 (i : Fin 14) : CatalogBank roster next frameR0 (0 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 0) (label_readback 0) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR0 : CatalogMiddle roster next frameR0 (0 : Fin 16) (Fin 32) (Fin 14) (Fin 46) where
  unit := unitBlockR0
  bank := catalogBankR0
  decode := middleDecode

private theorem bankCutoff (i : Fin 14) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 14) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 14) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 14) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 14) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 14) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 0 := by
  fin_cases i <;> decide +kernel

def maskR0 (i : Fin 14) : CatalogMaskTrace (middleR0.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR0.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 14) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 46) (i : Fin 14) (h : middleR0.decode s = .inr i)
    (k : Fin (middleR0.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR0.bank i).order (.inl (.inr k))).val]! =
      start (middleR0.bank i).donor + coreWidth (middleR0.bank i).donor
        + (maskR0 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR0.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR0.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR0
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R0


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R0
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 32) (j : Fin 32) :
    some (unitBlockR0.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 14) (j : Fin 32) :
    ((catalogBankR0 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR0 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_78_139_R0.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 46) (j : Fin 32) :
    (middleR0.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR0,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR0,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR0 (s : Fin 46) (j : Fin 32) : R0.rawTag s j = middleR0.tag s j :=
  rawBands.tag_eq_of_readback 0 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR0.tag middleTagValue s j

#print axioms tagAgreeR0
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R0


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1678139_receiver0 :
    Nonempty (PairedReceiptCertificate (b:=78) (c:=139) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (0 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR0 tagAgreeR0 maskR0 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1678139_receiver0
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R0

namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
open RectangularH3.SmallWide.Paired186

/-- The generated label pair necessarily uses the terminal-band branch. -/
theorem terminal_probe_exact :
    (rawLabels (17 : Fin 46))[16]! = some 687 ∧
    (thirdLabels (17 : Fin 46))[16]! = 689 ∧
    rawBands.candidate 689 = (14 : Fin 16) ∧
    rawBands.terminalRule (0 : Fin 16) (14 : Fin 16) 687 689 ∧
    ¬ rawBands.coreRule (0 : Fin 16) (rawBands.leading (14 : Fin 16)) 687 689 ∧
    ¬ rawBands.tailRule (0 : Fin 16) (rawBands.tail (14 : Fin 16)) 687 689 := by
  decide +kernel

#print axioms terminal_probe_exact
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
