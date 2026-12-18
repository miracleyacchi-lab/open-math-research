import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R0

def spec (i : Fin 21) : BankSpec :=
  match i.val with
  | 0 => ⟨704,751,0,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[196,197,198,199,200,201,202,203,204,205,691],[]⟩
  | 1 => ⟨704,751,0,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[206,207,208,209,210,211,212,213,214,215,692],[]⟩
  | 2 => ⟨704,751,0,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[216,217,218,219,220,221,222,223,224,225,226],[]⟩
  | 3 => ⟨704,751,0,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[227,228,229,230,231,232,233,234,235,236,237],[]⟩
  | 4 => ⟨704,751,0,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[238,239,240,241,242,243,244,245,246,247,248],[]⟩
  | 5 => ⟨704,751,0,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[249,250,251,252,253,254,255,256,257,258,259],[]⟩
  | 6 => ⟨704,751,0,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[260,261,262,263,264,265,266,267,268,269,270],[]⟩
  | 7 => ⟨704,751,0,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[271,272,273,274,275,276,277,278,279,280,281],[]⟩
  | 8 => ⟨704,751,0,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[282,283,284,285,286,287,288,289,290,291,292],[]⟩
  | 9 => ⟨704,751,0,29,[42,29,30,31,32,33,34,35,36,37],[13,14,15,16,17],[424,425,426,427,428,429,430,431,432,675,670,671,672,673,674],[]⟩
  | 10 => ⟨704,751,0,29,[46,29,30,31,32,33,34,35,36,37,42],[17],[433,434,435,436,437,438,439,440,441,442,443,444,674,670,671,672,673,675],[]⟩
  | 11 => ⟨657,704,0,29,[44,36,38,39,40,41,42,43],[15,16,17],[484,485,486,487,488,489,490,491,492],[38,29,30,31,32,33,34,35,36,37]⟩
  | 12 => ⟨657,704,0,29,[45,36,38,39,40,41,42,43,44],[16,17],[493,494,495,496,497,498,499,500,501],[39,29,30,31,32,33,34,35,36,37]⟩
  | 13 => ⟨657,704,0,29,[46,36,38,39,40,41,42,43,44,45],[17],[502,503,504,505,506,507,508,509,510],[40,29,30,31,32,33,34,35,36,37]⟩
  | 14 => ⟨657,704,0,29,[36],[7,8,9,10,11,12,13,14,15,16,17],[525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542],[]⟩
  | 15 => ⟨657,704,0,29,[38,36],[9,10,11,12,13,14,15,16,17],[543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561],[]⟩
  | 16 => ⟨657,704,0,29,[39,36,38],[10,11,12,13,14,15,16,17],[562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580],[]⟩
  | 17 => ⟨657,704,0,29,[40,36,38,39],[11,12,13,14,15,16,17],[581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599],[]⟩
  | 18 => ⟨657,704,0,29,[41,36,38,39,40],[12,13,14,15,16,17],[600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618],[]⟩
  | 19 => ⟨657,704,0,29,[42,36,38,39,40,41],[13,14,15,16,17],[619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637],[]⟩
  | 20 => ⟨657,704,0,29,[43,36,38,39,40,41,42],[14,15,16,17],[638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 21) : List ℕ :=
  match i.val with
  | 0 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,29]
  | 1 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,29]
  | 2 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10]
  | 3 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10]
  | 4 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10]
  | 5 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10]
  | 6 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10]
  | 7 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10]
  | 8 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10]
  | 9 => [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,0,1,2,3,4,5,6,7,8,24,25,26,27,28,29]
  | 10 => [12,13,14,15,16,17,18,19,20,21,22,23,0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29]
  | 11 => [19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 13 => [19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 14 => [18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 15 => [19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 16 => [19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 17 => [19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 18 => [19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 19 => [19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 20 => [19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => []

def rawRow (i : Fin 54) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 660]
  | 1 => [some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 705,some 704,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 661]
  | 2 => [some 66,some 67,some 68,some 69,some 70,some 71,some 72,some 73,some 74,some 75,some 706,some 704,some 705,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 662]
  | 3 => [some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 707,some 704,some 705,some 706,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 663]
  | 4 => [some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 708,some 704,some 705,some 706,some 707,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 664]
  | 5 => [some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 709,some 704,some 705,some 706,some 707,some 708,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 665]
  | 6 => [some 106,some 107,some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 710,some 704,some 705,some 706,some 707,some 708,some 709,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 666]
  | 7 => [some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 711,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 667]
  | 8 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 712,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 668]
  | 9 => [some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 145,some 713,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 669]
  | 10 => [some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 714,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 686]
  | 11 => [some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 715,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 687]
  | 12 => [some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 716,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 717,some 718,some 719,some 720,some 721,some 722,some 688]
  | 13 => [some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 185,some 717,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 718,some 719,some 720,some 721,some 722,some 689]
  | 14 => [some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 718,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 719,some 720,some 721,some 722,some 690]
  | 15 => [some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 733,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 691]
  | 16 => [some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 734,some 733,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 692]
  | 17 => [some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 735,some 733,some 734,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 736,some 733,some 734,some 735,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 737,some 733,some 734,some 735,some 736,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 738,some 733,some 734,some 735,some 736,some 737,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 739,some 733,some 734,some 735,some 736,some 737,some 738,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 740,some 733,some 734,some 735,some 736,some 737,some 738,some 739,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 741,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 719,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 676,some 670,some 671,some 672,some 673,some 674]
  | 25 => [some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 308,some 720,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 677,some 670,some 671,some 672,some 673,some 674]
  | 26 => [some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 721,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 678,some 670,some 671,some 672,some 673,some 674]
  | 27 => [some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 722,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 679,some 670,some 671,some 672,some 673,some 674]
  | 28 => [some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 723,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 680,some 670,some 671,some 672,some 673,some 674]
  | 29 => [some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 724,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 681,some 670,some 671,some 672,some 673,some 674]
  | 30 => [some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 725,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 682,some 670,some 671,some 672,some 673,some 674]
  | 31 => [some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 726,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 683,some 670,some 671,some 672,some 673,some 674]
  | 32 => [some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 727,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 684,some 670,some 671,some 672,some 673,some 674]
  | 33 => [some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 728,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 685,some 670,some 671,some 672,some 673,some 674]
  | 34 => [some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 729,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 694,some 693]
  | 35 => [some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 730,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 657]
  | 36 => [some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 731,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 658]
  | 37 => [some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 732,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 659]
  | 38 => [some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 746,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,none,none,none,none,none,some 675,some 670,some 671,some 672,some 673,some 674]
  | 39 => [some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 750,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 746,none,some 674,some 670,some 671,some 672,some 673,some 675]
  | 40 => [some 445,some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 747,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 746,some 671,some 670,some 672,some 673,some 674,some 675]
  | 41 => [some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 748,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 746,some 672,some 670,some 671,some 673,some 674,some 675]
  | 42 => [some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 749,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 746,some 673,some 670,some 671,some 672,some 674,some 675]
  | 43 => [some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 742,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 701,some 693,some 695,some 696,some 697,some 698,some 699,some 700,none,none,none]
  | 44 => [some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 743,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 702,some 693,some 695,some 696,some 697,some 698,some 699,some 700,some 701,none,none]
  | 45 => [some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 744,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 703,some 693,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,none]
  | 46 => [some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 745,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 670,some 671,some 672,some 673,some 674,some 675]
  | 47 => [some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 693,none,none,none,none,none,none,none,none,none,none,none]
  | 48 => [some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 695,some 693,none,none,none,none,none,none,none,none,none]
  | 49 => [some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 696,some 693,some 695,none,none,none,none,none,none,none,none]
  | 50 => [some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 697,some 693,some 695,some 696,none,none,none,none,none,none,none]
  | 51 => [some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 698,some 693,some 695,some 696,some 697,none,none,none,none,none,none]
  | 52 => [some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 699,some 693,some 695,some 696,some 697,some 698,none,none,none,none,none]
  | 53 => [some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 700,some 693,some 695,some 696,some 697,some 698,some 699,none,none,none,none]
  | _ => []

def donorMass (i : Fin 21) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 21) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 21) : ℕ := (#[15,15,15,15,15,15,15,15,15,15,15,14,14,14,14,14,14,14,14,14,14] : Array ℕ)[i.val]!
def offset (i : Fin 21) : ℕ := (#[0,1,2,3,4,5,6,7,8,13,17,15,16,17,7,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 21) : ℕ := (#[15,16,17,18,19,20,21,22,23,38,39,43,44,45,47,48,49,50,51,52,53] : Array ℕ)[i.val]!

def rawTag (i : Fin 21) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 54,Nat.mod_lt _ (by decide : 0 < 54)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 21) : BankOK 798 76 (donorMass i) (successorMass i) 46
    (donorMass i-(76-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 21) : (receipt i).length=30 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 21) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 21) : (receipt i).all (fun j => j<30)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 21) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R0

