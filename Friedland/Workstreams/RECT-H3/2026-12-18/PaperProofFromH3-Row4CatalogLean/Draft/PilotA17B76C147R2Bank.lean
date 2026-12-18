import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R2

def spec (i : Fin 22) : BankSpec :=
  match i.val with
  | 0 => ⟨0,46,93,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[416,417,418,419,420,421,422,423,424,425,766],[]⟩
  | 1 => ⟨0,46,93,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[426,427,428,429,430,431,432,433,434,435,781],[]⟩
  | 2 => ⟨0,46,93,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[436,437,438,439,440,441,442,443,444,445,782],[]⟩
  | 3 => ⟨0,46,93,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[446,447,448,449,450,451,452,453,454,455,783],[]⟩
  | 4 => ⟨0,46,93,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16],[456,457,458,459,460,461,462,463,464,465,784],[]⟩
  | 5 => ⟨0,46,93,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16],[466,467,468,469,470,471,472,473,474,475,785],[]⟩
  | 6 => ⟨0,46,93,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16],[476,477,478,479,480,481,482,483,484,485,786],[]⟩
  | 7 => ⟨0,46,93,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16],[486,487,488,489,490,491,492,493,494,495,787],[]⟩
  | 8 => ⟨0,46,93,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16],[496,497,498,499,500,501,502,503,504,505,788],[]⟩
  | 9 => ⟨0,46,93,29,[38,29,30,31,32,33,34,35,36,37],[9,10,11,12,13,14,15,16],[506,507,508,509,510,511,512,513,514,515,789],[]⟩
  | 10 => ⟨0,46,93,29,[39,29,30,31,32,33,34,35,36,37,38],[10,11,12,13,14,15,16],[516,517,518,519,520,521,522,523,524,525,790],[]⟩
  | 11 => ⟨0,46,93,29,[40,29,30,31,32,33,34,35,36,37,38,39],[11,12,13,14,15,16],[526,527,528,529,530,531,532,533,534,535,536],[]⟩
  | 12 => ⟨0,46,93,29,[41,29,30,31,32,33,34,35,36,37,38,39,40],[12,13,14,15,16],[537,538,539,540,541,542,543,544,545,546,547],[]⟩
  | 13 => ⟨0,46,93,29,[42,29,30,31,32,33,34,35,36,37,38,39,40,41],[13,14,15,16],[548,549,550,551,552,553,554,555,556,557,558],[]⟩
  | 14 => ⟨0,46,93,29,[43,29,30,31,32,33,34,35,36,37,38,39,40,41,42],[14,15,16],[559,560,561,562,563,564,565,566,567,568,569],[]⟩
  | 15 => ⟨0,46,93,29,[44,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],[15,16],[570,571,572,573,574,575,576,577,578,579,580],[]⟩
  | 16 => ⟨0,46,93,29,[45,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44],[16],[581,582,583,584,585,586,587,588,589,590,591],[]⟩
  | 17 => ⟨751,0,93,30,[40],[10,11,12,13,14,15,16],[592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612],[]⟩
  | 18 => ⟨751,0,93,30,[42,40],[12,13,14,15,16],[613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634],[]⟩
  | 19 => ⟨751,0,93,30,[43,40,42],[13,14,15,16],[635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656],[]⟩
  | 20 => ⟨751,0,93,30,[44,40,42,43],[14,15,16],[657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678],[]⟩
  | 21 => ⟨751,0,93,30,[45,40,42,43,44],[15,16],[679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 22) : List ℕ :=
  match i.val with
  | 0 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 1 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 2 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 3 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 4 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 5 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 6 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 7 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 8 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 9 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 10 => [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,28]
  | 11 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 12 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 13 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 14 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 15 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 16 => [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10]
  | 17 => [21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 18 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 19 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 20 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | 21 => [22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 768,some 767]
  | 1 => [some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 156,some 157,some 1,some 0,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 769,some 767]
  | 2 => [some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 2,some 0,some 1,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 770,some 767]
  | 3 => [some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 3,some 0,some 1,some 2,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 771,some 767]
  | 4 => [some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 4,some 0,some 1,some 2,some 3,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 772,some 767]
  | 5 => [some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 5,some 0,some 1,some 2,some 3,some 4,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 773,some 767]
  | 6 => [some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 6,some 0,some 1,some 2,some 3,some 4,some 5,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 774,some 767]
  | 7 => [some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 7,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 775,some 767]
  | 8 => [some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 8,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 776,some 767]
  | 9 => [some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 9,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 777,some 767]
  | 10 => [some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 10,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 778,some 767]
  | 11 => [some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 11,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 12,some 13,some 14,some 15,some 16,some 17,some 779,some 767]
  | 12 => [some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 12,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 13,some 14,some 15,some 16,some 17,some 780,some 767]
  | 13 => [some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 13,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 14,some 15,some 16,some 17,some 792,some 791]
  | 14 => [some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 14,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 15,some 16,some 17,some 751]
  | 15 => [some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 15,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 16,some 17,some 752]
  | 16 => [some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 16,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 17,some 753]
  | 17 => [some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 17,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 754]
  | 18 => [some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 18,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 755]
  | 19 => [some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 19,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 756]
  | 20 => [some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 20,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 757]
  | 21 => [some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 21,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 758]
  | 22 => [some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 22,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 759]
  | 23 => [some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 23,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 760]
  | 24 => [some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 24,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 761]
  | 25 => [some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 25,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 762]
  | 26 => [some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 26,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 763]
  | 27 => [some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 27,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 764]
  | 28 => [some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 28,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 765]
  | 29 => [some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 425,some 29,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 766]
  | 30 => [some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 30,some 29,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 781]
  | 31 => [some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 31,some 29,some 30,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 782]
  | 32 => [some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 32,some 29,some 30,some 31,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 783]
  | 33 => [some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 33,some 29,some 30,some 31,some 32,none,none,none,none,none,none,none,none,none,none,none,none,none,some 784]
  | 34 => [some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 475,some 34,some 29,some 30,some 31,some 32,some 33,none,none,none,none,none,none,none,none,none,none,none,none,some 785]
  | 35 => [some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 35,some 29,some 30,some 31,some 32,some 33,some 34,none,none,none,none,none,none,none,none,none,none,none,some 786]
  | 36 => [some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 36,some 29,some 30,some 31,some 32,some 33,some 34,some 35,none,none,none,none,none,none,none,none,none,none,some 787]
  | 37 => [some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 37,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,none,none,none,none,none,none,none,none,none,some 788]
  | 38 => [some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 38,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,none,none,none,none,none,none,none,none,some 789]
  | 39 => [some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 39,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,none,none,none,none,none,none,none,some 790]
  | 40 => [some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 40,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,none,none,none,none,none,none]
  | 41 => [some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 41,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,none,none,none,none,none]
  | 42 => [some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 42,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,none,none,none,none]
  | 43 => [some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 43,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,none,none,none]
  | 44 => [some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 44,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,none,none]
  | 45 => [some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 45,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,none]
  | 46 => [some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 791,none,none,none,none,none,none,none]
  | 47 => [some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 793,some 791,none,none,none,none,none]
  | 48 => [some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 794,some 791,some 793,none,none,none,none]
  | 49 => [some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 795,some 791,some 793,some 794,none,none,none]
  | 50 => [some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 796,some 791,some 793,some 794,some 795,none,none]
  | 51 => [some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 797,some 791,some 793,some 794,some 795,some 796]
  | 52 => [some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 767,some 768]
  | _ => []

def donorMass (i : Fin 22) : ℕ := (#[46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 22) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,46,46,46,46,46] : Array ℕ)[i.val]!
def owner (i : Fin 22) : ℕ := (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,16,16,16,16] : Array ℕ)[i.val]!
def offset (i : Fin 22) : ℕ := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,10,12,13,14,15] : Array ℕ)[i.val]!
def seat (i : Fin 22) : ℕ := (#[29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50] : Array ℕ)[i.val]!

def rawTag (i : Fin 22) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 53,Nat.mod_lt _ (by decide : 0 < 53)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 22) : BankOK 798 76 (donorMass i) (successorMass i) 47
    (donorMass i-(76-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 22) : (receipt i).length=29 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 22) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 22) : (receipt i).all (fun j => j<29)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 22) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R2

