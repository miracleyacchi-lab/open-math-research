import PairedInputA17B76C147
import PairedInputA17B76C147Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R10
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 335]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 376,some 375,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 336]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 377,some 375,some 376,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 337]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 378,some 375,some 376,some 377,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 338]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 379,some 375,some 376,some 377,some 378,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 339]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 380,some 375,some 376,some 377,some 378,some 379,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 340]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 381,some 375,some 376,some 377,some 378,some 379,some 380,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 341]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 382,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 342]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 383,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 357]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 384,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 358]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 385,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 359]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 386,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 360]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 387,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 388,some 389,some 390,some 391,some 392,some 393,some 361]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 388,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 389,some 390,some 391,some 392,some 393,some 362]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 389,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 390,some 391,some 392,some 393,some 363]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 390,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 391,some 392,some 393,some 364]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 404,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 365]
  | 17 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 405,some 404,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 366]
  | 18 => [some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 406,some 404,some 405,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 367]
  | 19 => [some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 407,some 404,some 405,some 406,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 408,some 404,some 405,some 406,some 407,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 191,some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 409,some 404,some 405,some 406,some 407,some 408,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 410,some 404,some 405,some 406,some 407,some 408,some 409,none,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 411,some 404,some 405,some 406,some 407,some 408,some 409,some 410,none,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 412,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,none,none,none,none,none,none,none,none,none,none]
  | 25 => [some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 391,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 351,some 343,some 344,some 345]
  | 26 => [some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 392,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 352,some 343,some 344,some 345]
  | 27 => [some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 393,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 353,some 343,some 344,some 345]
  | 28 => [some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 394,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 354,some 343,some 344,some 345]
  | 29 => [some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 395,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 355,some 343,some 344,some 345]
  | 30 => [some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 396,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 356,some 343,some 344,some 345]
  | 31 => [some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 397,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 328]
  | 32 => [some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 398,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 329]
  | 33 => [some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 399,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 330]
  | 34 => [some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 400,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 331]
  | 35 => [some 323,some 324,some 325,some 326,some 327,some 516,some 517,some 518,some 519,some 520,some 521,some 401,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 332]
  | 36 => [some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 402,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 333]
  | 37 => [some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 403,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 334]
  | 38 => [some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 420,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,none,none,some 350,some 343,some 344,some 345]
  | 39 => [some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 421,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 420,some 349,some 343,some 344,some 345]
  | 40 => [some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 413,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 374,some 368,some 369,some 370,some 371,some 372,some 373,none]
  | 41 => [some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 414,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 343,some 344,some 345,some 346]
  | 42 => [some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 415,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 344,some 343,some 345,some 346]
  | 43 => [some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 416,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 345,some 343,some 344,some 346]
  | 44 => [some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 417,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 346,some 343,some 344,some 345]
  | 45 => [some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 418,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 347,some 343,some 344,some 345]
  | 46 => [some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 419,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 348,some 343,some 344,some 345]
  | 47 => [some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 368,none,none,none,none,none,none,none]
  | 48 => [some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 369,some 368,none,none,none,none,none,none]
  | 49 => [some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 370,some 368,some 369,none,none,none,none,none]
  | 50 => [some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 371,some 368,some 369,some 370,none,none,none,none]
  | 51 => [some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 372,some 368,some 369,some 370,some 371,none,none,none]
  | 52 => [some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 373,some 368,some 369,some 370,some 371,some 372,none,none]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,335]
  | 1 => [9,10,11,12,13,14,15,16,17,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,336]
  | 2 => [18,19,20,21,22,23,24,25,26,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,337]
  | 3 => [27,28,29,30,31,32,33,34,35,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,338]
  | 4 => [36,37,38,39,40,41,42,43,44,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,339]
  | 5 => [45,46,47,48,49,50,51,52,53,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,340]
  | 6 => [54,55,56,57,58,59,60,61,62,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,341]
  | 7 => [63,64,65,66,67,68,69,70,71,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,342]
  | 8 => [72,73,74,75,76,77,78,79,80,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,357]
  | 9 => [81,82,83,84,85,86,87,88,89,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,384,358]
  | 10 => [90,91,92,93,94,95,96,97,98,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,385,359]
  | 11 => [99,100,101,102,103,104,105,106,107,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,386,360]
  | 12 => [108,109,110,111,112,113,114,115,116,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,387,361]
  | 13 => [117,118,119,120,121,122,123,124,125,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,388,362]
  | 14 => [126,127,128,129,130,131,132,133,134,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,389,363]
  | 15 => [135,136,137,138,139,140,141,142,143,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,390,364]
  | 16 => [144,145,146,147,148,149,150,151,152,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,404,365]
  | 17 => [153,154,155,156,157,158,159,160,161,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,366]
  | 18 => [162,163,164,165,166,167,168,169,170,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,367]
  | 19 => [171,172,173,174,175,176,177,178,179,180,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407]
  | 20 => [181,182,183,184,185,186,187,188,189,190,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408]
  | 21 => [191,192,193,194,195,196,197,198,199,200,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409]
  | 22 => [201,202,203,204,205,206,207,208,209,210,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410]
  | 23 => [211,212,213,214,215,216,217,218,219,220,411,411,411,411,411,411,411,411,411,411,411,411,411,411,411,411,411,411,411]
  | 24 => [221,222,223,224,225,226,227,228,229,230,412,412,412,412,412,412,412,412,412,412,412,412,412,412,412,412,412,412,412]
  | 25 => [231,232,233,234,235,236,237,238,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,391,351,351,351,351]
  | 26 => [239,240,241,242,243,244,245,246,392,392,392,392,392,392,392,392,392,392,392,392,392,392,392,392,392,352,352,352,352]
  | 27 => [247,248,249,250,251,252,253,254,393,393,393,393,393,393,393,393,393,393,393,393,393,393,393,393,393,353,353,353,353]
  | 28 => [255,256,257,258,259,260,261,262,394,394,394,394,394,394,394,394,394,394,394,394,394,394,394,394,394,354,354,354,354]
  | 29 => [263,264,265,266,267,268,269,270,395,395,395,395,395,395,395,395,395,395,395,395,395,395,395,395,395,355,355,355,355]
  | 30 => [271,272,273,274,275,276,277,278,396,396,396,396,396,396,396,396,396,396,396,396,396,396,396,396,396,356,356,356,356]
  | 31 => [279,280,281,282,283,284,285,286,287,288,289,397,397,397,397,397,397,397,397,397,397,397,397,397,397,397,397,397,328]
  | 32 => [290,291,292,293,294,295,296,297,298,299,300,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,329]
  | 33 => [301,302,303,304,305,306,307,308,309,310,311,399,399,399,399,399,399,399,399,399,399,399,399,399,399,399,399,399,330]
  | 34 => [312,313,314,315,316,317,318,319,320,321,322,400,400,400,400,400,400,400,400,400,400,400,400,400,400,400,400,400,331]
  | 35 => [323,324,325,326,327,516,517,518,519,520,521,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,401,332]
  | 36 => [522,523,524,525,526,527,528,529,530,531,532,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,402,333]
  | 37 => [533,534,535,536,537,538,539,540,541,542,543,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,403,334]
  | 38 => [544,545,546,547,548,549,550,551,552,553,554,555,556,420,420,420,420,420,420,420,420,420,420,420,420,350,350,350,350]
  | 39 => [557,558,559,560,561,562,563,564,565,566,567,568,569,570,421,421,421,421,421,421,421,421,421,421,421,349,349,349,349]
  | 40 => [571,572,573,574,575,576,577,578,579,580,581,413,413,413,413,413,413,413,413,413,413,374,374,374,374,374,374,374,374]
  | 41 => [582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,414,414,414,414,414,414,414,414,414,414,343,343,343,343]
  | 42 => [597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,415,415,415,415,415,415,415,415,415,415,344,344,344,344]
  | 43 => [612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,416,416,416,416,416,416,416,416,416,416,345,345,345,345]
  | 44 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,417,417,417,417,417,417,417,417,417,417,346,346,346,346]
  | 45 => [642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,418,418,418,418,418,418,418,418,418,418,347,347,347,347]
  | 46 => [657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,419,419,419,419,419,419,419,419,419,419,348,348,348,348]
  | 47 => [672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,368,368,368,368,368,368,368,368]
  | 48 => [693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,369,369,369,369,369,369,369,369]
  | 49 => [714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,370,370,370,370,370,370,370,370]
  | 50 => [735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,371,371,371,371,371,371,371,371]
  | 51 => [756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,372,372,372,372,372,372,372,372]
  | 52 => [777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,373,373,373,373,373,373,373,373]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681985071509726094,21379027980039297217329169424,23894207741225959333055505489,26389737662861360463308731603,27666977385933292264435832149,30182152350966495215678743958,32677687068755355440622175768,35192866831112953459464840858,37708046593470551478307505948,38985286316542769222251046814,41500461281575686300470740959,42758055960079161852468533345,726732247804239099674372258,31695535507988757411653496961,22616656117072686947604219610,10040757305284699729399847983,41480504334754671460239848073,52798741305493648016831564002,42525711147,0,0,0,0,0,45273235722418463997815685120,46530825603615563348572260644,49046000568648480356998736294,50303595245980738530903488999,51561185128330759385183849000,52818775009509558395678923369,54076364890688357405117033130,55333954771867156414538627819,56591544653045955423959964460,57849134534224754433381297069,59106724415403553442802629615,60364314296582352452206918639,61621904177742851120302328880,62859844217046531736544418929,62879494058939950471066627250,64137083940118749480487693490,65394673821297262547075808499,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (10 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 10)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 10))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R10


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R10
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 53) : (rawLabels s).length=29 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (10 : Fin 17) 798)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 53) (j : Fin 29) : Option (Fin 798) :=
  rawBands.tag (10 : Fin 17) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 76 mass)
    (x : RawVar 798 76 → ℂ) (z : ListOf 798 147) (hx : ChartsAt roster next F x)
    (s : Fin 53) (j : Fin 29) {m : Fin 798} (hm : rawTag s j=some m) :
    box (axis (10 : Fin 17)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (10 : Fin 17) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R10


namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R10

def spec (i : Fin 17) : BankSpec :=
  match i.val with
  | 0 => ⟨375,422,469,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,365],[]⟩
  | 1 => ⟨375,422,469,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[153,154,155,156,157,158,159,160,161,366],[]⟩
  | 2 => ⟨375,422,469,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[162,163,164,165,166,167,168,169,170,367],[]⟩
  | 3 => ⟨375,422,469,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[171,172,173,174,175,176,177,178,179,180],[]⟩
  | 4 => ⟨375,422,469,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[181,182,183,184,185,186,187,188,189,190],[]⟩
  | 5 => ⟨375,422,469,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[191,192,193,194,195,196,197,198,199,200],[]⟩
  | 6 => ⟨375,422,469,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[201,202,203,204,205,206,207,208,209,210],[]⟩
  | 7 => ⟨375,422,469,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[211,212,213,214,215,216,217,218,219,220],[]⟩
  | 8 => ⟨375,422,469,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[221,222,223,224,225,226,227,228,229,230],[]⟩
  | 9 => ⟨375,422,469,29,[45,29,30,31,32,33,34,35,36,37],[16,17],[544,545,546,547,548,549,550,551,552,553,554,555,556,350,343,344,345],[]⟩
  | 10 => ⟨328,375,469,29,[46,40,41,42,43,44,45],[17],[571,572,573,574,575,576,577,578,579,580,581],[38,29,30,31,32,33,34,35,36,37]⟩
  | 11 => ⟨328,375,469,29,[40],[11,12,13,14,15,16,17],[672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692],[]⟩
  | 12 => ⟨328,375,469,29,[41,40],[12,13,14,15,16,17],[693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713],[]⟩
  | 13 => ⟨328,375,469,29,[42,40,41],[13,14,15,16,17],[714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734],[]⟩
  | 14 => ⟨328,375,469,29,[43,40,41,42],[14,15,16,17],[735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755],[]⟩
  | 15 => ⟨328,375,469,29,[44,40,41,42,43],[15,16,17],[756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776],[]⟩
  | 16 => ⟨328,375,469,29,[45,40,41,42,43,44],[16,17],[777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 17) : List ℕ :=
  match i.val with
  | 0 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 1 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 2 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,28]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9]
  | 9 => [13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,25,26,27,28]
  | 10 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 11 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 12 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 13 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 14 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 15 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 16 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA17B76C147.R10.rawLabels i

def donorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 17) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 17) : ℕ := (#[8,8,8,8,8,8,8,8,8,8,7,7,7,7,7,7,7] : Array ℕ)[i.val]!
def offset (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,16,17,11,12,13,14,15,16] : Array ℕ)[i.val]!
def seat (i : Fin 17) : ℕ := (#[16,17,18,19,20,21,22,23,24,38,40,47,48,49,50,51,52] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R10



namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R10
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R10
noncomputable section

def unitSeat (i : Fin 36) : Fin 53 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,25,26,27,28,29,30,31,32,33,34,35,36,37,39,41,42,43,44,45,46] : Array (Fin 53))[i.val]!
def bankSeat (i : Fin 17) : Fin 53 := ⟨RectangularH3.SmallWide.Split186.Pilot17_76_147_R10.seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩
def maskedTailNat (i : Fin 17) : ℕ := (#[0,1,2,3,4,5,6,7,8,16,17,11,12,13,14,15,16] : Array ℕ)[i.val]!
def middleDecode (s : Fin 53) : Fin 36 ⊕ Fin 17 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inr 9,.inl 29,.inr 10,.inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inr 11,.inr 12,.inr 13,.inr 14,.inr 15,.inr 16] : Array (Fin 36 ⊕ Fin 17))[s.val]!

theorem seat_readback (s : Fin 53) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 36) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,335]
  | 1 => [9,10,11,12,13,14,15,16,17,376,375,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,336]
  | 2 => [18,19,20,21,22,23,24,25,26,377,375,376,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,337]
  | 3 => [27,28,29,30,31,32,33,34,35,378,375,376,377,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,338]
  | 4 => [36,37,38,39,40,41,42,43,44,379,375,376,377,378,380,381,382,383,384,385,386,387,388,389,390,391,392,393,339]
  | 5 => [45,46,47,48,49,50,51,52,53,380,375,376,377,378,379,381,382,383,384,385,386,387,388,389,390,391,392,393,340]
  | 6 => [54,55,56,57,58,59,60,61,62,381,375,376,377,378,379,380,382,383,384,385,386,387,388,389,390,391,392,393,341]
  | 7 => [63,64,65,66,67,68,69,70,71,382,375,376,377,378,379,380,381,383,384,385,386,387,388,389,390,391,392,393,342]
  | 8 => [72,73,74,75,76,77,78,79,80,383,375,376,377,378,379,380,381,382,384,385,386,387,388,389,390,391,392,393,357]
  | 9 => [81,82,83,84,85,86,87,88,89,384,375,376,377,378,379,380,381,382,383,385,386,387,388,389,390,391,392,393,358]
  | 10 => [90,91,92,93,94,95,96,97,98,385,375,376,377,378,379,380,381,382,383,384,386,387,388,389,390,391,392,393,359]
  | 11 => [99,100,101,102,103,104,105,106,107,386,375,376,377,378,379,380,381,382,383,384,385,387,388,389,390,391,392,393,360]
  | 12 => [108,109,110,111,112,113,114,115,116,387,375,376,377,378,379,380,381,382,383,384,385,386,388,389,390,391,392,393,361]
  | 13 => [117,118,119,120,121,122,123,124,125,388,375,376,377,378,379,380,381,382,383,384,385,386,387,389,390,391,392,393,362]
  | 14 => [126,127,128,129,130,131,132,133,134,389,375,376,377,378,379,380,381,382,383,384,385,386,387,388,390,391,392,393,363]
  | 15 => [135,136,137,138,139,140,141,142,143,390,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,391,392,393,364]
  | 16 => [231,232,233,234,235,236,237,238,391,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,351,343,344,345]
  | 17 => [239,240,241,242,243,244,245,246,392,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,352,343,344,345]
  | 18 => [247,248,249,250,251,252,253,254,393,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,353,343,344,345]
  | 19 => [255,256,257,258,259,260,261,262,394,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,354,343,344,345]
  | 20 => [263,264,265,266,267,268,269,270,395,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,355,343,344,345]
  | 21 => [271,272,273,274,275,276,277,278,396,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,356,343,344,345]
  | 22 => [279,280,281,282,283,284,285,286,287,288,289,397,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,328]
  | 23 => [290,291,292,293,294,295,296,297,298,299,300,398,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,329]
  | 24 => [301,302,303,304,305,306,307,308,309,310,311,399,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,330]
  | 25 => [312,313,314,315,316,317,318,319,320,321,322,400,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,331]
  | 26 => [323,324,325,326,327,516,517,518,519,520,521,401,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,332]
  | 27 => [522,523,524,525,526,527,528,529,530,531,532,402,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,333]
  | 28 => [533,534,535,536,537,538,539,540,541,542,543,403,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,334]
  | 29 => [557,558,559,560,561,562,563,564,565,566,567,568,569,570,421,404,405,406,407,408,409,410,411,412,420,349,343,344,345]
  | 30 => [582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,414,404,405,406,407,408,409,410,411,412,343,344,345,346]
  | 31 => [597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,415,404,405,406,407,408,409,410,411,412,344,343,345,346]
  | 32 => [612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,416,404,405,406,407,408,409,410,411,412,345,343,344,346]
  | 33 => [627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,417,404,405,406,407,408,409,410,411,412,346,343,344,345]
  | 34 => [642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,418,404,405,406,407,408,409,410,411,412,347,343,344,345]
  | 35 => [657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,419,404,405,406,407,408,409,410,411,412,348,343,344,345]
  | _ => []


abbrev frameR10 : MidFrames 76 mass := catalogFrames massFits massOverlap (10 : Fin 17)

private theorem unitOK (i : Fin 36) : UnitListOK 798 (start 10) (mass 10) 29 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR10 : UnitBlock (I:=Fin 36) (b:=76) (lab roster (10 : Fin 17)) :=
  listedUnitBlock (lab roster 10) (label_readback 10) unitLabel unitOK

def donor (i : Fin 17) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 17) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (10 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 17) : (spec i).receiverStart = start 10 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 17) : next (donor i) ≠ 10 := by
  fin_cases i <;> decide +kernel

def catalogBankR10 (i : Fin 17) : CatalogBank roster next frameR10 (10 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 10) (label_readback 10) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR10 : CatalogMiddle roster next frameR10 (10 : Fin 17) (Fin 36) (Fin 17) (Fin 53) where
  unit := unitBlockR10
  bank := catalogBankR10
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

private theorem maskPaint (i : Fin 17) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 10 := by
  fin_cases i <;> decide +kernel

def maskR10 (i : Fin 17) : CatalogMaskTrace (middleR10.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR10.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 17) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 53) (i : Fin 17) (h : middleR10.decode s = .inr i)
    (k : Fin (middleR10.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR10.bank i).order (.inl (.inr k))).val]! =
      start (middleR10.bank i).donor + coreWidth (middleR10.bank i).donor
        + (maskR10 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR10.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR10.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR10
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R10


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R10
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R10
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 36) (j : Fin 29) :
    some (unitBlockR10.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 29, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 17) (j : Fin 29) :
    ((catalogBankR10 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR10 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot17_76_147_R10.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 53) (j : Fin 29) :
    (middleR10.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR10,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR10,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR10 (s : Fin 53) (j : Fin 29) : R10.rawTag s j = middleR10.tag s j :=
  rawBands.tag_eq_of_readback 10 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR10.tag middleTagValue s j

#print axioms tagAgreeR10
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R10


namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R10
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1776147_receiver10 :
    Nonempty (PairedReceiptCertificate (b:=76) (c:=147) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (10 : Fin 17)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR10 tagAgreeR10 maskR10 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1776147_receiver10
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R10
