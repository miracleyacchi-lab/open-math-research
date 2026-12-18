import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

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

def rawRow (i : Fin 53) : List (Option ℕ) :=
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

