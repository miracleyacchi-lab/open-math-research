import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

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

def rawRow (i : Fin 46) : List (Option ℕ) :=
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

