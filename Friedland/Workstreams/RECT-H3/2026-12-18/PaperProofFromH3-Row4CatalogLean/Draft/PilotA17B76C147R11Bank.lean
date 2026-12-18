import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split186.Pilot17_76_147_R11

def spec (i : Fin 19) : BankSpec :=
  match i.val with
  | 0 => ⟨422,469,516,29,[29],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[135,136,137,138,139,140,141,142,143,410],[]⟩
  | 1 => ⟨422,469,516,29,[30,29],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[144,145,146,147,148,149,150,151,152,411],[]⟩
  | 2 => ⟨422,469,516,29,[31,29,30],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[153,154,155,156,157,158,159,160,161,412],[]⟩
  | 3 => ⟨422,469,516,29,[32,29,30,31],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[162,163,164,165,166,167,168,169,170,171],[]⟩
  | 4 => ⟨422,469,516,29,[33,29,30,31,32],[4,5,6,7,8,9,10,11,12,13,14,15,16,17],[172,173,174,175,176,177,178,179,180,181],[]⟩
  | 5 => ⟨422,469,516,29,[34,29,30,31,32,33],[5,6,7,8,9,10,11,12,13,14,15,16,17],[182,183,184,185,186,187,188,189,190,191],[]⟩
  | 6 => ⟨422,469,516,29,[35,29,30,31,32,33,34],[6,7,8,9,10,11,12,13,14,15,16,17],[192,193,194,195,196,197,198,199,200,201],[]⟩
  | 7 => ⟨422,469,516,29,[36,29,30,31,32,33,34,35],[7,8,9,10,11,12,13,14,15,16,17],[202,203,204,205,206,207,208,209,210,211],[]⟩
  | 8 => ⟨422,469,516,29,[37,29,30,31,32,33,34,35,36],[8,9,10,11,12,13,14,15,16,17],[212,213,214,215,216,217,218,219,220,221],[]⟩
  | 9 => ⟨422,469,516,29,[44,29,30,31,32,33,34,35,36,37],[15,16,17],[564,565,566,567,568,569,570,571,572,573,574,575,576,396,391,392],[]⟩
  | 10 => ⟨422,469,516,29,[46,29,30,31,32,33,34,35,36,37,44],[17],[577,578,579,580,581,582,583,584,585,586,587,588,589,590,395,391,392],[]⟩
  | 11 => ⟨375,422,516,29,[44,38,39,40,41,42,43],[15,16,17],[606,607,608,609,610,611,612,613,614],[38,29,30,31,32,33,34,35,36,37]⟩
  | 12 => ⟨375,422,516,29,[46,38,39,40,41,42,43,44],[17],[615,616,617,618,619,620,621,622,623,624],[39,29,30,31,32,33,34,35,36,37]⟩
  | 13 => ⟨375,422,516,29,[38],[9,10,11,12,13,14,15,16,17],[684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702],[]⟩
  | 14 => ⟨375,422,516,29,[39,38],[10,11,12,13,14,15,16,17],[703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721],[]⟩
  | 15 => ⟨375,422,516,29,[40,38,39],[11,12,13,14,15,16,17],[722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740],[]⟩
  | 16 => ⟨375,422,516,29,[41,38,39,40],[12,13,14,15,16,17],[741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759],[]⟩
  | 17 => ⟨375,422,516,29,[42,38,39,40,41],[13,14,15,16,17],[760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778],[]⟩
  | 18 => ⟨375,422,516,29,[43,38,39,40,41,42],[14,15,16,17],[779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 19) : List ℕ :=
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
  | 9 => [13,14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,10,11,12,26,27,28]
  | 10 => [14,15,16,17,18,19,20,21,22,23,24,25,0,1,2,3,4,5,6,7,8,9,10,11,12,13,26,27,28]
  | 11 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 12 => [20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 13 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 14 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 15 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 16 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 17 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 18 => [19,20,21,22,23,24,25,26,27,28,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => []

def rawRow (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 382]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 423,some 422,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 383]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 424,some 422,some 423,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 384]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 425,some 422,some 423,some 424,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 385]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 426,some 422,some 423,some 424,some 425,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 386]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 427,some 422,some 423,some 424,some 425,some 426,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 387]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 428,some 422,some 423,some 424,some 425,some 426,some 427,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 388]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 429,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 389]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 430,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 390]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 431,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 404]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 432,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 405]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 433,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 406]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 434,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 435,some 436,some 437,some 438,some 439,some 440,some 407]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 435,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 436,some 437,some 438,some 439,some 440,some 408]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 436,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 437,some 438,some 439,some 440,some 409]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 451,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 410]
  | 16 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 452,some 451,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 411]
  | 17 => [some 153,some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 453,some 451,some 452,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 412]
  | 18 => [some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 454,some 451,some 452,some 453,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 455,some 451,some 452,some 453,some 454,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 456,some 451,some 452,some 453,some 454,some 455,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 457,some 451,some 452,some 453,some 454,some 455,some 456,none,none,none,none,none,none,none,none,none,none,none,none]
  | 22 => [some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 458,some 451,some 452,some 453,some 454,some 455,some 456,some 457,none,none,none,none,none,none,none,none,none,none,none]
  | 23 => [some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 459,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,none,none,none,none,none,none,none,none,none,none]
  | 24 => [some 222,some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 437,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 397,some 391,some 392]
  | 25 => [some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 438,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 398,some 391,some 392]
  | 26 => [some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 439,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 399,some 391,some 392]
  | 27 => [some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 440,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 400,some 391,some 392]
  | 28 => [some 262,some 263,some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 441,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 401,some 391,some 392]
  | 29 => [some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 442,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 402,some 391,some 392]
  | 30 => [some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 443,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 403,some 391,some 392]
  | 31 => [some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 444,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 375]
  | 32 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 445,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 376]
  | 33 => [some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 446,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 377]
  | 34 => [some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 447,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 378]
  | 35 => [some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 448,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 379]
  | 36 => [some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 449,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 380]
  | 37 => [some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 563,some 450,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 381]
  | 38 => [some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 466,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,none,none,none,some 396,some 391,some 392]
  | 39 => [some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 468,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 466,none,some 395,some 391,some 392]
  | 40 => [some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 605,some 467,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 466,some 394,some 391,some 392]
  | 41 => [some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 460,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 419,some 413,some 414,some 415,some 416,some 417,some 418,none,none,none]
  | 42 => [some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 461,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 421,some 413,some 414,some 415,some 416,some 417,some 418,some 419,none]
  | 43 => [some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 462,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 420,some 413,some 414,some 415,some 416,some 417,some 418,some 419]
  | 44 => [some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 463,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 391,some 392,some 393]
  | 45 => [some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 464,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 392,some 391,some 393]
  | 46 => [some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 465,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 393,some 391,some 392]
  | 47 => [some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 413,none,none,none,none,none,none,none,none,none]
  | 48 => [some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 414,some 413,none,none,none,none,none,none,none,none]
  | 49 => [some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 415,some 413,some 414,none,none,none,none,none,none,none]
  | 50 => [some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 416,some 413,some 414,some 415,none,none,none,none,none,none]
  | 51 => [some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 417,some 413,some 414,some 415,some 416,none,none,none,none,none]
  | 52 => [some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 418,some 413,some 414,some 415,some 416,some 417,none,none,none,none]
  | _ => []

def donorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 19) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 19) : ℕ := (#[9,9,9,9,9,9,9,9,9,9,9,8,8,8,8,8,8,8,8] : Array ℕ)[i.val]!
def offset (i : Fin 19) : ℕ := (#[0,1,2,3,4,5,6,7,8,15,17,15,17,9,10,11,12,13,14] : Array ℕ)[i.val]!
def seat (i : Fin 19) : ℕ := (#[15,16,17,18,19,20,21,22,23,38,39,41,42,47,48,49,50,51,52] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot17_76_147_R11

