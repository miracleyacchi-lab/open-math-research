import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R16
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 617]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 658,some 657,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 618]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 659,some 657,some 658,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 619]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 660,some 657,some 658,some 659,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 620]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 661,some 657,some 658,some 659,some 660,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 621]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 662,some 657,some 658,some 659,some 660,some 661,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 622]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 663,some 657,some 658,some 659,some 660,some 661,some 662,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 639]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 664,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 640]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 665,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 641]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 666,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 642]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 667,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 643]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 668,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 644]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 669,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 670,some 671,some 672,some 673,some 674,some 675,some 645]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 686,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 646]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 687,some 686,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 688,some 686,some 687,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 689,some 686,some 687,some 688,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 690,some 686,some 687,some 688,some 689,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 691,some 686,some 687,some 688,some 689,some 690,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 692,some 686,some 687,some 688,some 689,some 690,some 691,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 694,some 686,some 687,some 688,some 689,some 690,some 691,some 692,none,none,none,none,none,none,none,none,none,none,some 616]
  | 21 => [some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 670,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 630,some 623,some 624,some 625,some 626,some 627]
  | 22 => [some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 671,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 631,some 623,some 624,some 625,some 626,some 627]
  | 23 => [some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 672,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 632,some 623,some 624,some 625,some 626,some 627]
  | 24 => [some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 673,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 633,some 623,some 624,some 625,some 626,some 627]
  | 25 => [some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 674,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 634,some 623,some 624,some 625,some 626,some 627]
  | 26 => [some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 675,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 635,some 623,some 624,some 625,some 626,some 627]
  | 27 => [some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 676,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 636,some 623,some 624,some 625,some 626,some 627]
  | 28 => [some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 677,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 637,some 623,some 624,some 625,some 626,some 627]
  | 29 => [some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 678,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 638,some 623,some 624,some 625,some 626,some 627]
  | 30 => [some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 679,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 651,some 647,some 648,some 649,some 650]
  | 31 => [some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 680,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 610]
  | 32 => [some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 681,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 611]
  | 33 => [some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 682,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 612]
  | 34 => [some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 683,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 613]
  | 35 => [some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 684,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 614]
  | 36 => [some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 685,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 615]
  | 37 => [some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 695,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 655,some 647,some 648,some 649,some 650,some 652,some 653,some 654,none,none]
  | 38 => [some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 696,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 656,some 647,some 648,some 649,some 650,some 652,some 653,some 654,some 655,none]
  | 39 => [some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 697,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 623,some 624,some 625,some 626,some 627,some 628]
  | 40 => [some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 698,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 624,some 623,some 625,some 626,some 627,some 628]
  | 41 => [some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 699,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 625,some 623,some 624,some 626,some 627,some 628]
  | 42 => [some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 700,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 626,some 623,some 624,some 625,some 627,some 628]
  | 43 => [some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 701,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 627,some 623,some 624,some 625,some 626,some 628]
  | 44 => [some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 702,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 628,some 623,some 624,some 625,some 626,some 627]
  | 45 => [some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 703,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 694,some 629,some 623,some 624,some 625,some 626,some 627]
  | 46 => [some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 693,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 654,some 647,some 648,some 649,some 650,some 652,some 653,none,none,none]
  | 47 => [some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 647,none,none,none,none,none,none,none,none,none,none]
  | 48 => [some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 648,some 647,none,none,none,none,none,none,none,none,none]
  | 49 => [some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 649,some 647,some 648,none,none,none,none,none,none,none,none]
  | 50 => [some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 650,some 647,some 648,some 649,none,none,none,none,none,none,none]
  | 51 => [some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 652,some 647,some 648,some 649,some 650,none,none,none,none,none]
  | 52 => [some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 653,some 647,some 648,some 649,some 650,some 652,none,none,none,none]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,657,617]
  | 1 => [9,10,11,12,13,14,15,16,17,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,658,618]
  | 2 => [18,19,20,21,22,23,24,25,26,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,659,619]
  | 3 => [27,28,29,30,31,32,33,34,35,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,660,620]
  | 4 => [36,37,38,39,40,41,42,43,44,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661,661,621]
  | 5 => [45,46,47,48,49,50,51,52,53,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662,662,622]
  | 6 => [54,55,56,57,58,59,60,61,62,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663,663,639]
  | 7 => [63,64,65,66,67,68,69,70,71,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664,664,640]
  | 8 => [72,73,74,75,76,77,78,79,80,665,665,665,665,665,665,665,665,665,665,665,665,665,665,665,665,665,665,665,641]
  | 9 => [81,82,83,84,85,86,87,88,89,666,666,666,666,666,666,666,666,666,666,666,666,666,666,666,666,666,666,666,642]
  | 10 => [90,91,92,93,94,95,96,97,98,667,667,667,667,667,667,667,667,667,667,667,667,667,667,667,667,667,667,667,643]
  | 11 => [99,100,101,102,103,104,105,106,107,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,668,644]
  | 12 => [108,109,110,111,112,113,114,115,116,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,669,645]
  | 13 => [117,118,119,120,121,122,123,124,125,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,646]
  | 14 => [126,127,128,129,130,131,132,133,134,135,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687]
  | 15 => [136,137,138,139,140,141,142,143,144,145,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688]
  | 16 => [146,147,148,149,150,151,152,153,154,155,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689]
  | 17 => [156,157,158,159,160,161,162,163,164,165,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690]
  | 18 => [166,167,168,169,170,171,172,173,174,175,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691]
  | 19 => [176,177,178,179,180,181,182,183,184,185,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692]
  | 20 => [186,187,188,189,190,191,192,193,194,195,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,616]
  | 21 => [196,197,198,199,200,201,202,203,204,670,670,670,670,670,670,670,670,670,670,670,670,670,670,630,630,630,630,630,630]
  | 22 => [205,206,207,208,209,210,211,212,213,671,671,671,671,671,671,671,671,671,671,671,671,671,671,631,631,631,631,631,631]
  | 23 => [214,215,216,217,218,219,220,221,222,672,672,672,672,672,672,672,672,672,672,672,672,672,672,632,632,632,632,632,632]
  | 24 => [223,224,225,226,227,228,229,230,231,673,673,673,673,673,673,673,673,673,673,673,673,673,673,633,633,633,633,633,633]
  | 25 => [232,233,234,235,236,237,238,239,240,674,674,674,674,674,674,674,674,674,674,674,674,674,674,634,634,634,634,634,634]
  | 26 => [241,242,243,244,245,246,247,248,249,675,675,675,675,675,675,675,675,675,675,675,675,675,675,635,635,635,635,635,635]
  | 27 => [250,251,252,253,254,255,256,257,258,676,676,676,676,676,676,676,676,676,676,676,676,676,676,636,636,636,636,636,636]
  | 28 => [259,260,261,262,263,264,265,266,267,677,677,677,677,677,677,677,677,677,677,677,677,677,677,637,637,637,637,637,637]
  | 29 => [268,269,270,271,272,273,274,275,276,678,678,678,678,678,678,678,678,678,678,678,678,678,678,638,638,638,638,638,638]
  | 30 => [277,278,279,280,281,282,283,284,285,286,679,679,679,679,679,679,679,679,679,679,679,679,679,679,651,651,651,651,651]
  | 31 => [287,288,289,290,291,292,293,294,295,296,297,298,299,300,680,680,680,680,680,680,680,680,680,680,680,680,680,680,610]
  | 32 => [301,302,303,304,305,306,307,308,309,310,311,312,313,314,681,681,681,681,681,681,681,681,681,681,681,681,681,681,611]
  | 33 => [315,316,317,318,319,320,321,322,323,324,325,326,327,328,682,682,682,682,682,682,682,682,682,682,682,682,682,682,612]
  | 34 => [329,330,331,332,333,334,335,336,337,338,339,340,341,342,683,683,683,683,683,683,683,683,683,683,683,683,683,683,613]
  | 35 => [343,344,345,346,347,348,349,350,351,352,353,354,355,356,684,684,684,684,684,684,684,684,684,684,684,684,684,684,614]
  | 36 => [357,358,359,360,361,362,363,364,365,366,367,368,369,370,685,685,685,685,685,685,685,685,685,685,685,685,685,685,615]
  | 37 => [371,372,373,374,375,376,377,378,379,380,695,695,695,695,695,695,695,695,695,655,655,655,655,655,655,655,655,655,655]
  | 38 => [381,382,383,384,385,386,387,388,389,390,696,696,696,696,696,696,696,696,696,656,656,656,656,656,656,656,656,656,656]
  | 39 => [391,392,393,394,395,396,397,398,399,400,401,402,403,404,697,697,697,697,697,697,697,697,697,623,623,623,623,623,623]
  | 40 => [405,406,407,408,409,410,411,412,413,414,415,416,417,418,698,698,698,698,698,698,698,698,698,624,624,624,624,624,624]
  | 41 => [419,420,421,422,423,424,425,426,427,428,429,430,431,432,699,699,699,699,699,699,699,699,699,625,625,625,625,625,625]
  | 42 => [433,434,435,436,437,438,439,440,441,442,443,444,445,446,700,700,700,700,700,700,700,700,700,626,626,626,626,626,626]
  | 43 => [447,448,449,450,451,452,453,454,455,456,457,458,459,460,701,701,701,701,701,701,701,701,701,627,627,627,627,627,627]
  | 44 => [461,462,463,464,465,466,467,468,469,470,471,472,473,474,702,702,702,702,702,702,702,702,702,628,628,628,628,628,628]
  | 45 => [475,476,477,478,479,480,481,482,483,484,485,486,487,488,703,703,703,703,703,703,703,703,703,629,629,629,629,629,629]
  | 46 => [489,490,491,492,493,494,495,496,497,498,499,693,693,693,693,693,693,693,693,654,654,654,654,654,654,654,654,654,654]
  | 47 => [500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,647,647,647,647,647,647,647,647,647,647,647]
  | 48 => [518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,648,648,648,648,648,648,648,648,648,648,648]
  | 49 => [536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,649,649,649,649,649,649,649,649,649,649,649]
  | 50 => [554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,650,650,650,650,650,650,650,650,650,650,650]
  | 51 => [572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,652,652,652,652,652,652,652,652,652,652]
  | 52 => [591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,653,653,653,653,653,653,653,653,653,653]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681980673463214990,21379027905081385019374633935,22636617861218382168493200465,25151797623557679847083685075,27666972588608897196835816724,30162507306397757490498987414,31439747029469970767676540440,33954926791809272913033012889,36470106479226973132430620379,38965636474649350557522057053,40242871400396887291049408479,41500466077729145464954161184,42758055960078880377491822689,44015645841257965259936376994,45273235722436764339150928099,47788410687469681347577399588,49046005365973161297621707174,50303595247151960376836258279,51561185128330759386274630184,54056715048794938670595091113,55333949974542475404105399019,56591544651874733578010151724,57849134534224468490547813229,59106724415403553442802363310,60364314296582352451133176815,61621904177761146993788521520,62879494058921650129723661425,64137083865160551339699940530,65375023979404129755387084019,65394673821297548489909292340,48377598839350728658895633716,7997173748369148489958861416,46709510005292841790975021575,27644559411551205643082272806,17593665283067522934972716567,56571582908900259113632076815,0,0,0,0,0,0] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (16 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 16)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 16))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R16


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R16
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (16 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (16 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (16 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (16 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R16


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R16

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨657,704,751,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[117,118,119,120,121,122,123,124,125,646],[]⟩
  | 1 => ⟨657,704,751,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[126,127,128,129,130,131,132,133,134,135],[]⟩
  | 2 => ⟨657,704,751,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[136,137,138,139,140,141,142,143,144,145],[]⟩
  | 3 => ⟨657,704,751,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[146,147,148,149,150,151,152,153,154,155],[]⟩
  | 4 => ⟨657,704,751,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[156,157,158,159,160,161,162,163,164,165],[]⟩
  | 5 => ⟨657,704,751,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[166,167,168,169,170,171,172,173,174,175],[]⟩
  | 6 => ⟨657,704,751,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[176,177,178,179,180,181,182,183,184,185],[]⟩
  | 7 => ⟨657,704,751,29,[37,29,30,31,32,33,34,35],[8,9,10,11,12,13,14,15,16,17],[186,187,188,189,190,191,192,193,194,195,616],[]⟩
  | 8 => ⟨610,657,751,29,[45,37,38,39,40,42,43,44],[16,17],[371,372,373,374,375,376,377,378,379,380],[38,29,30,31,32,33,34,35,37]⟩
  | 9 => ⟨610,657,751,29,[46,37,38,39,40,42,43,44,45],[17],[381,382,383,384,385,386,387,388,389,390],[39,29,30,31,32,33,34,35,37]⟩
  | 10 => ⟨610,657,751,29,[44,37,38,39,40,42,43],[15,16,17],[489,490,491,492,493,494,495,496,497,498,499],[36,29,30,31,32,33,34,35]⟩
  | 11 => ⟨610,657,751,29,[37],[8,9,10,11,12,13,14,15,16,17],[500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517],[]⟩
  | 12 => ⟨610,657,751,29,[38,37],[9,10,11,12,13,14,15,16,17],[518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535],[]⟩
  | 13 => ⟨610,657,751,29,[39,37,38],[10,11,12,13,14,15,16,17],[536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553],[]⟩
  | 14 => ⟨610,657,751,29,[40,37,38,39],[11,12,13,14,15,16,17],[554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571],[]⟩
  | 15 => ⟨610,657,751,29,[42,37,38,39,40],[13,14,15,16,17],[572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590],[]⟩
  | 16 => ⟨610,657,751,29,[43,37,38,39,40,42],[14,15,16,17],[591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 2 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 8 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 9 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 10 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 11 => [18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 12 => [18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 13 => [18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 14 => [18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 15 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 16 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R16.rawLabels i

def donorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[14,14,14,14,14,14,14,14,13,13,13,13,13,13,13,13,13] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,8,16,17,15,8,9,10,11,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[13,14,15,16,17,18,19,20,37,38,46,47,48,49,50,51,52] : Array ℕ)[i.val]!

def rawTag (i : Fin 17) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 17) : BankOK 798 76 (donorMass i) (successorMass i) 47
    (donorMass i-(76-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 17) : (receipt i).length=29 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 17) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 17) : (receipt i).all (fun j => j<29)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 17) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R16



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R16
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R16
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,39,40,41,42,43,44,45] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R16.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,8,16,17,15,8,9,10,11,13,14] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 8,.inr 9,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inr 10,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,617]
  | 1 => [9,10,11,12,13,14,15,16,17,658,657,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,618]
  | 2 => [18,19,20,21,22,23,24,25,26,659,657,658,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,619]
  | 3 => [27,28,29,30,31,32,33,34,35,660,657,658,659,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,620]
  | 4 => [36,37,38,39,40,41,42,43,44,661,657,658,659,660,662,663,664,665,666,667,668,669,670,671,672,673,674,675,621]
  | 5 => [45,46,47,48,49,50,51,52,53,662,657,658,659,660,661,663,664,665,666,667,668,669,670,671,672,673,674,675,622]
  | 6 => [54,55,56,57,58,59,60,61,62,663,657,658,659,660,661,662,664,665,666,667,668,669,670,671,672,673,674,675,639]
  | 7 => [63,64,65,66,67,68,69,70,71,664,657,658,659,660,661,662,663,665,666,667,668,669,670,671,672,673,674,675,640]
  | 8 => [72,73,74,75,76,77,78,79,80,665,657,658,659,660,661,662,663,664,666,667,668,669,670,671,672,673,674,675,641]
  | 9 => [81,82,83,84,85,86,87,88,89,666,657,658,659,660,661,662,663,664,665,667,668,669,670,671,672,673,674,675,642]
  | 10 => [90,91,92,93,94,95,96,97,98,667,657,658,659,660,661,662,663,664,665,666,668,669,670,671,672,673,674,675,643]
  | 11 => [99,100,101,102,103,104,105,106,107,668,657,658,659,660,661,662,663,664,665,666,667,669,670,671,672,673,674,675,644]
  | 12 => [108,109,110,111,112,113,114,115,116,669,657,658,659,660,661,662,663,664,665,666,667,668,670,671,672,673,674,675,645]
  | 13 => [196,197,198,199,200,201,202,203,204,670,657,658,659,660,661,662,663,664,665,666,667,668,669,630,623,624,625,626,627]
  | 14 => [205,206,207,208,209,210,211,212,213,671,657,658,659,660,661,662,663,664,665,666,667,668,669,631,623,624,625,626,627]
  | 15 => [214,215,216,217,218,219,220,221,222,672,657,658,659,660,661,662,663,664,665,666,667,668,669,632,623,624,625,626,627]
  | 16 => [223,224,225,226,227,228,229,230,231,673,657,658,659,660,661,662,663,664,665,666,667,668,669,633,623,624,625,626,627]
  | 17 => [232,233,234,235,236,237,238,239,240,674,657,658,659,660,661,662,663,664,665,666,667,668,669,634,623,624,625,626,627]
  | 18 => [241,242,243,244,245,246,247,248,249,675,657,658,659,660,661,662,663,664,665,666,667,668,669,635,623,624,625,626,627]
  | 19 => [250,251,252,253,254,255,256,257,258,676,657,658,659,660,661,662,663,664,665,666,667,668,669,636,623,624,625,626,627]
  | 20 => [259,260,261,262,263,264,265,266,267,677,657,658,659,660,661,662,663,664,665,666,667,668,669,637,623,624,625,626,627]
  | 21 => [268,269,270,271,272,273,274,275,276,678,657,658,659,660,661,662,663,664,665,666,667,668,669,638,623,624,625,626,627]
  | 22 => [277,278,279,280,281,282,283,284,285,286,679,657,658,659,660,661,662,663,664,665,666,667,668,669,651,647,648,649,650]
  | 23 => [287,288,289,290,291,292,293,294,295,296,297,298,299,300,680,657,658,659,660,661,662,663,664,665,666,667,668,669,610]
  | 24 => [301,302,303,304,305,306,307,308,309,310,311,312,313,314,681,657,658,659,660,661,662,663,664,665,666,667,668,669,611]
  | 25 => [315,316,317,318,319,320,321,322,323,324,325,326,327,328,682,657,658,659,660,661,662,663,664,665,666,667,668,669,612]
  | 26 => [329,330,331,332,333,334,335,336,337,338,339,340,341,342,683,657,658,659,660,661,662,663,664,665,666,667,668,669,613]
  | 27 => [343,344,345,346,347,348,349,350,351,352,353,354,355,356,684,657,658,659,660,661,662,663,664,665,666,667,668,669,614]
  | 28 => [357,358,359,360,361,362,363,364,365,366,367,368,369,370,685,657,658,659,660,661,662,663,664,665,666,667,668,669,615]
  | 29 => [391,392,393,394,395,396,397,398,399,400,401,402,403,404,697,686,687,688,689,690,691,692,694,623,624,625,626,627,628]
  | 30 => [405,406,407,408,409,410,411,412,413,414,415,416,417,418,698,686,687,688,689,690,691,692,694,624,623,625,626,627,628]
  | 31 => [419,420,421,422,423,424,425,426,427,428,429,430,431,432,699,686,687,688,689,690,691,692,694,625,623,624,626,627,628]
  | 32 => [433,434,435,436,437,438,439,440,441,442,443,444,445,446,700,686,687,688,689,690,691,692,694,626,623,624,625,627,628]
  | 33 => [447,448,449,450,451,452,453,454,455,456,457,458,459,460,701,686,687,688,689,690,691,692,694,627,623,624,625,626,628]
  | 34 => [461,462,463,464,465,466,467,468,469,470,471,472,473,474,702,686,687,688,689,690,691,692,694,628,623,624,625,626,627]
  | 35 => [475,476,477,478,479,480,481,482,483,484,485,486,487,488,703,686,687,688,689,690,691,692,694,629,623,624,625,626,627]
  | _ => []


abbrev frameR16 : MidFrames 76 mass := catalogFrames massFits massOverlap (16 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 16) (mass 16) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR16 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (16 : Fin 17)) :=
  listedUnitBlock (lab roster 16) (label_readback 16) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (16 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 16 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 16 := by
  fin_cases i <;> decide +kernel

def catalogBankR16 (i : Fin 17) : CatalogBank roster next frameR16 (16 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 16) (label_readback 16) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR16 : CatalogMiddle roster next frameR16 (16 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR16
  bank := catalogBankR16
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 16 := by
  fin_cases i <;> decide +kernel

def maskR16 (i : Fin 17) : CatalogMaskTrace (middleR16.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR16.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR16.decode s = .inr i)
    (k : Fin (middleR16.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR16.bank i).order (.inl (.inr k))).val]! =
      start (middleR16.bank i).donor + coreWidth (middleR16.bank i).donor
        + (maskR16 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR16.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR16.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR16
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R16


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R16
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R16
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 36) (j : Fin 29) :
    some (unitBlockR16.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 17) (j : Fin 29) :
    ((catalogBankR16 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR16 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R16.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
    (middleR16.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR16,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR16,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR16 (s : Fin 53) (j : Fin 29) : R16.rawTag s j = middleR16.tag s j :=
  rawBands.tag_eq_of_readback 16 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR16.tag middleTagValue s j

#print axioms tagAgreeR16
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R16


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R16
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver16 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (16 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR16 tagAgreeR16 maskR16 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver16
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R16
