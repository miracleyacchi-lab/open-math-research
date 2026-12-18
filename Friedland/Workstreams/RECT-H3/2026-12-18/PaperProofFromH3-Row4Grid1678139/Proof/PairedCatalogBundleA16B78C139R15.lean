import PairedInputA16B78C139
import PairedInputA16B78C139Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R15
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 45) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626]
  | 1 => [some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 611,some 610,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626]
  | 2 => [some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 612,some 610,some 611,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626]
  | 3 => [some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 613,some 610,some 611,some 612,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626]
  | 4 => [some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 614,some 610,some 611,some 612,some 613,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626]
  | 5 => [some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 615,some 610,some 611,some 612,some 613,some 614,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626]
  | 6 => [some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 616,some 610,some 611,some 612,some 613,some 614,some 615,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626]
  | 7 => [some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 628,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 8 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 629,some 628,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 9 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 630,some 628,some 629,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 10 => [some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 631,some 628,some 629,some 630,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 636,some 628,some 629,some 630,some 631,none,none,none,none,none,none,none,none]
  | 12 => [some 172,some 173,some 174,some 175,some 176,some 617,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 566,some 647,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 13 => [some 177,some 178,some 179,some 180,some 181,some 618,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 567,some 648,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 14 => [some 182,some 183,some 184,some 185,some 186,some 619,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 568,some 649,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 15 => [some 187,some 188,some 189,some 190,some 191,some 620,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 569,some 650,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 651,some 652,some 653,some 654,some 655,some 656]
  | 16 => [some 192,some 193,some 194,some 195,some 196,some 621,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 581,some 651,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 652,some 653,some 654,some 655,some 656]
  | 17 => [some 197,some 198,some 199,some 200,some 201,some 622,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 582,some 652,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 653,some 654,some 655,some 656]
  | 18 => [some 202,some 203,some 204,some 205,some 206,some 623,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 583,some 653,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 654,some 655,some 656]
  | 19 => [some 207,some 208,some 209,some 210,some 211,some 624,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 584,some 654,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 655,some 656]
  | 20 => [some 212,some 213,some 214,some 215,some 216,some 217,some 625,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 644,some 640,some 641,some 642,some 643,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 21 => [some 218,some 219,some 220,some 221,some 222,some 223,some 626,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 645,some 640,some 641,some 642,some 643,some 644,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 22 => [some 224,some 225,some 226,some 227,some 228,some 229,some 627,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 646,some 640,some 641,some 642,some 643,some 644,some 645,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 23 => [some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 637,some 628,some 629,some 630,some 631,some 636,some 563,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 24 => [some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 638,some 628,some 629,some 630,some 631,some 636,some 564,some 641,some 640,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 25 => [some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 639,some 628,some 629,some 630,some 631,some 636,some 565,some 642,some 640,some 641,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 26 => [some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 632,some 628,some 629,some 630,some 631,some 579,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577]
  | 27 => [some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 633,some 628,some 629,some 630,some 631,some 580,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577]
  | 28 => [some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 634,some 628,some 629,some 630,some 631,some 592,some 585,some 587,some 588,some 589,some 590,some 591]
  | 29 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 635,some 628,some 629,some 630,some 631,some 586,some 585,some 643,some 640,some 641,some 642,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656]
  | 30 => [some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 585,none,none,none,none,none,none,none,none,none,none,none,none]
  | 31 => [some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 587,some 585,none,none,none,none,none,none,none,none,none,none]
  | 32 => [some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 588,some 585,some 587,none,none,none,none,none,none,none,none,none]
  | 33 => [some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 589,some 585,some 587,some 588,none,none,none,none,none,none,none,none]
  | 34 => [some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 590,some 585,some 587,some 588,some 589,none,none,none,none,none,none,none]
  | 35 => [some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 591,some 585,some 587,some 588,some 589,some 590,none,none,none,none,none,none]
  | 36 => [some 424,some 425,some 426,some 427,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 656,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655]
  | 37 => [some 428,some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 571,some 570,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579]
  | 38 => [some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 572,some 570,some 571,some 573,some 574,some 575,some 576,some 577,some 578,some 579]
  | 39 => [some 470,some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 573,some 570,some 571,some 572,some 574,some 575,some 576,some 577,some 578,some 579]
  | 40 => [some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 574,some 570,some 571,some 572,some 573,some 575,some 576,some 577,some 578,some 579]
  | 41 => [some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 575,some 570,some 571,some 572,some 573,some 574,some 576,some 577,some 578,some 579]
  | 42 => [some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 576,some 570,some 571,some 572,some 573,some 574,some 575,some 577,some 578,some 579]
  | 43 => [some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 577,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 578,some 579]
  | 44 => [some 605,some 606,some 607,some 608,some 609,some 578,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 655,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 656]
  | _ => []

def thirdLabels (i : Fin 45) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,611,611,611,611,611,611,611,611,611,611,611,611,611,611,611,611,611]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,612,612,612,612,612,612,612,612,612,612,612,612,612,612,612,612,612]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,613,613,613,613,613,613,613,613,613,613,613,613,613,613,613,613,613]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,614,614,614,614,614,614,614,614,614,614,614,614,614,614,614,614,614]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,615,615,615,615,615,615,615,615,615,615,615,615,615,615,615,615,615]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,616,616,616,616,616,616,616,616,616,616,616,616,616,616,616,616,616]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,628,628,628,628,628,628,628,628,628,628,628,628,628,628,628,628,628]
  | 8 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629]
  | 9 => [126,127,128,129,130,131,132,133,134,135,136,137,138,139,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630]
  | 10 => [140,141,142,143,144,145,146,147,148,149,150,151,152,153,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631]
  | 11 => [154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,636,636,636,636,636,636,636,636,636,636,636,636,636]
  | 12 => [172,173,174,175,176,617,617,617,617,617,617,617,617,566,647,647,647,647,647,647,647,647,647,647,647,647,647,647,647,647,647]
  | 13 => [177,178,179,180,181,618,618,618,618,618,618,618,618,567,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648,648]
  | 14 => [182,183,184,185,186,619,619,619,619,619,619,619,619,568,649,649,649,649,649,649,649,649,649,649,649,649,649,649,649,649,649]
  | 15 => [187,188,189,190,191,620,620,620,620,620,620,620,620,569,650,650,650,650,650,650,650,650,650,650,650,650,650,650,650,650,650]
  | 16 => [192,193,194,195,196,621,621,621,621,621,621,621,621,581,651,651,651,651,651,651,651,651,651,651,651,651,651,651,651,651,651]
  | 17 => [197,198,199,200,201,622,622,622,622,622,622,622,622,582,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652,652]
  | 18 => [202,203,204,205,206,623,623,623,623,623,623,623,623,583,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653,653]
  | 19 => [207,208,209,210,211,624,624,624,624,624,624,624,624,584,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654,654]
  | 20 => [212,213,214,215,216,217,625,625,625,625,625,625,625,625,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644]
  | 21 => [218,219,220,221,222,223,626,626,626,626,626,626,626,626,645,645,645,645,645,645,645,645,645,645,645,645,645,645,645,645,645]
  | 22 => [224,225,226,227,228,229,627,627,627,627,627,627,627,627,646,646,646,646,646,646,646,646,646,646,646,646,646,646,646,646,646]
  | 23 => [230,231,232,233,234,235,236,637,637,637,637,637,637,563,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640]
  | 24 => [237,238,239,240,241,242,243,638,638,638,638,638,638,564,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641]
  | 25 => [244,245,246,247,248,249,250,639,639,639,639,639,639,565,642,642,642,642,642,642,642,642,642,642,642,642,642,642,642,642,642]
  | 26 => [251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,632,632,632,632,632,579,579,579,579,579,579,579,579,579]
  | 27 => [268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,633,633,633,633,633,580,580,580,580,580,580,580,580,580]
  | 28 => [285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,634,634,634,634,634,592,592,592,592,592,592,592]
  | 29 => [304,305,306,307,308,309,310,635,635,635,635,635,586,586,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643]
  | 30 => [311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,585,585,585,585,585,585,585,585,585,585,585,585,585]
  | 31 => [329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,587,587,587,587,587,587,587,587,587,587,587,587]
  | 32 => [348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,588,588,588,588,588,588,588,588,588,588,588,588]
  | 33 => [367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,589,589,589,589,589,589,589,589,589,589,589,589]
  | 34 => [386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,590,590,590,590,590,590,590,590,590,590,590,590]
  | 35 => [405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,591,591,591,591,591,591,591,591,591,591,591,591]
  | 36 => [424,425,426,427,570,570,570,570,570,570,570,570,570,570,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656,656]
  | 37 => [428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,571,571,571,571,571,571,571,571,571,571]
  | 38 => [449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,572,572,572,572,572,572,572,572,572,572]
  | 39 => [470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,573,573,573,573,573,573,573,573,573,573]
  | 40 => [491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,574,574,574,574,574,574,574,574,574,574]
  | 41 => [512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,575,575,575,575,575,575,575,575,575,575]
  | 42 => [533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,576,576,576,576,576,576,576,576,576,576]
  | 43 => [554,555,556,557,558,559,560,561,562,593,594,595,596,597,598,599,600,601,602,603,604,577,577,577,577,577,577,577,577,577,577]
  | 44 => [605,606,607,608,609,578,578,578,578,578,578,578,578,578,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655,655]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257282852399214341694423040,2515179687399399878054645825,3772769643518096686921031810,5030359524715191569828556995,6287949405893995046015877380,7545539287072794056527728965,8803129168251593065949327750,11318001901829606417065083400,12575898736829791953425306185,13833488692948488762291692170,15091078499187389972267971275,18863848216510763294279390028,23874557900485462103123100688,26409387504736478856504751315,30182152350966495214587962774,32697336909477552399004567064,33954926716869375113587959450,35212511875681691253364078299,35212516673006372263797311260,37727696435363970212829714269,38985286316542483349227825054,40242876122763370160694622175,41480816237006948576381765664,41500466078900367310903973985,42758055960079166320325306465,44015645841257965329729595554,46530825528657360739944511715,46530825603615563348589304165,47788415484794362358010636709,49046005365973161366341183910,50303595245980738530903488999,50303595247151960376853301800,51561185128330759386274634345,52818775009509558395678923369,54076364890670057063774333610,51541223383819057352314632939,43995684095974789515980753642,55333949974542475404105399004,22616656117071257233044802348,31419733938958486555521013011,54842396822279412331549398551,36,0,0,0,0,0] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 139 mass next (15 : Fin 16) :=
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
      (pivotBlock T ((markRows (b:=139) (thirdHead roster next noFixed 15)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 15))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R15


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R15
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 45) : (rawLabels s).length=31 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (15 : Fin 16) 751)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 45) (j : Fin 31) : Option (Fin 751) :=
  rawBands.tag (15 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 78 mass)
    (x : RawVar 751 78 → ℂ) (z : ListOf 751 139) (hx : ChartsAt roster next F x)
    (s : Fin 45) (j : Fin 31) {m : Fin 751} (hm : rawTag s j=some m) :
    box (axis (15 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (15 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R15


namespace RectangularH3.SmallWide.Split186.Pilot16_78_139_R15

def spec (i : Fin 11) : BankSpec :=
  match i.val with
  | 0 => ⟨610,657,704,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[98,99,100,101,102,103,104,105,106,107,108,109,110,111],[]⟩
  | 1 => ⟨610,657,704,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[112,113,114,115,116,117,118,119,120,121,122,123,124,125],[]⟩
  | 2 => ⟨610,657,704,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[126,127,128,129,130,131,132,133,134,135,136,137,138,139],[]⟩
  | 3 => ⟨610,657,704,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15],[140,141,142,143,144,145,146,147,148,149,150,151,152,153],[]⟩
  | 4 => ⟨610,657,704,18,[26,18,19,20,21],[8,9,10,11,12,13,14,15],[154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171],[]⟩
  | 5 => ⟨563,610,704,18,[22],[4,5,6,7,8,9,10,11,12,13,14,15],[311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328],[]⟩
  | 6 => ⟨563,610,704,18,[24,22],[6,7,8,9,10,11,12,13,14,15],[329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347],[]⟩
  | 7 => ⟨563,610,704,18,[25,22,24],[7,8,9,10,11,12,13,14,15],[348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366],[]⟩
  | 8 => ⟨563,610,704,18,[26,22,24,25],[8,9,10,11,12,13,14,15],[367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385],[]⟩
  | 9 => ⟨563,610,704,18,[27,22,24,25,26],[9,10,11,12,13,14,15],[386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404],[]⟩
  | 10 => ⟨563,610,704,18,[28,22,24,25,26,27],[10,11,12,13,14,15],[405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 11) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 5 => [18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 6 => [19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 7 => [19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 8 => [19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 9 => [19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 10 => [19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | _ => []

def rawRow (i : Fin 45) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B78C139.R15.rawLabels i

def donorMass (i : Fin 11) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 11) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 11) : ℕ := (#[13,13,13,13,13,12,12,12,12,12,12] : Array ℕ)[i.val]!
def offset (i : Fin 11) : ℕ := (#[0,1,2,3,8,4,6,7,8,9,10] : Array ℕ)[i.val]!
def seat (i : Fin 11) : ℕ := (#[7,8,9,10,11,30,31,32,33,34,35] : Array ℕ)[i.val]!

def rawTag (i : Fin 11) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 45,Nat.mod_lt _ (by decide : 0 < 45)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 11) : BankOK 751 78 (donorMass i) (successorMass i) 47
    (donorMass i-(78-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 11) : (receipt i).length=31 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 11) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 11) : (receipt i).all (fun j => j<31)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 11) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_78_139_R15



namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R15
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R15
noncomputable section

def unitSeat (i : Fin 34) : Fin 45 := (#[0,1,2,3,4,5,6,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def bankSeat (i : Fin 11) : Fin 45 := ⟨RectangularH3.SmallWide.Split186.Pilot16_78_139_R15.seat i % 45,Nat.mod_lt _ (by decide : 0 < 45)⟩
def maskedTailNat (i : Fin 11) : ℕ := (#[0,1,2,3,8,4,6,7,8,9,10] : Array ℕ)[i.val]!
def middleDecode (s : Fin 45) : Fin 34 ⊕ Fin 11 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33] : Array (Fin 34 ⊕ Fin 11))[s.val]!

theorem seat_readback (s : Fin 45) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,611,610,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,612,610,611,613,614,615,616,617,618,619,620,621,622,623,624,625,626]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,613,610,611,612,614,615,616,617,618,619,620,621,622,623,624,625,626]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,614,610,611,612,613,615,616,617,618,619,620,621,622,623,624,625,626]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,615,610,611,612,613,614,616,617,618,619,620,621,622,623,624,625,626]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,616,610,611,612,613,614,615,617,618,619,620,621,622,623,624,625,626]
  | 7 => [172,173,174,175,176,617,610,611,612,613,614,615,616,566,647,640,641,642,643,644,645,646,648,649,650,651,652,653,654,655,656]
  | 8 => [177,178,179,180,181,618,610,611,612,613,614,615,616,567,648,640,641,642,643,644,645,646,647,649,650,651,652,653,654,655,656]
  | 9 => [182,183,184,185,186,619,610,611,612,613,614,615,616,568,649,640,641,642,643,644,645,646,647,648,650,651,652,653,654,655,656]
  | 10 => [187,188,189,190,191,620,610,611,612,613,614,615,616,569,650,640,641,642,643,644,645,646,647,648,649,651,652,653,654,655,656]
  | 11 => [192,193,194,195,196,621,610,611,612,613,614,615,616,581,651,640,641,642,643,644,645,646,647,648,649,650,652,653,654,655,656]
  | 12 => [197,198,199,200,201,622,610,611,612,613,614,615,616,582,652,640,641,642,643,644,645,646,647,648,649,650,651,653,654,655,656]
  | 13 => [202,203,204,205,206,623,610,611,612,613,614,615,616,583,653,640,641,642,643,644,645,646,647,648,649,650,651,652,654,655,656]
  | 14 => [207,208,209,210,211,624,610,611,612,613,614,615,616,584,654,640,641,642,643,644,645,646,647,648,649,650,651,652,653,655,656]
  | 15 => [212,213,214,215,216,217,625,610,611,612,613,614,615,616,644,640,641,642,643,645,646,647,648,649,650,651,652,653,654,655,656]
  | 16 => [218,219,220,221,222,223,626,610,611,612,613,614,615,616,645,640,641,642,643,644,646,647,648,649,650,651,652,653,654,655,656]
  | 17 => [224,225,226,227,228,229,627,610,611,612,613,614,615,616,646,640,641,642,643,644,645,647,648,649,650,651,652,653,654,655,656]
  | 18 => [230,231,232,233,234,235,236,637,628,629,630,631,636,563,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656]
  | 19 => [237,238,239,240,241,242,243,638,628,629,630,631,636,564,641,640,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656]
  | 20 => [244,245,246,247,248,249,250,639,628,629,630,631,636,565,642,640,641,643,644,645,646,647,648,649,650,651,652,653,654,655,656]
  | 21 => [251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,632,628,629,630,631,579,570,571,572,573,574,575,576,577]
  | 22 => [268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,633,628,629,630,631,580,570,571,572,573,574,575,576,577]
  | 23 => [285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,634,628,629,630,631,592,585,587,588,589,590,591]
  | 24 => [304,305,306,307,308,309,310,635,628,629,630,631,586,585,643,640,641,642,644,645,646,647,648,649,650,651,652,653,654,655,656]
  | 25 => [424,425,426,427,570,571,572,573,574,575,576,577,578,579,656,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655]
  | 26 => [428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,571,570,572,573,574,575,576,577,578,579]
  | 27 => [449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,572,570,571,573,574,575,576,577,578,579]
  | 28 => [470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,573,570,571,572,574,575,576,577,578,579]
  | 29 => [491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,574,570,571,572,573,575,576,577,578,579]
  | 30 => [512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,575,570,571,572,573,574,576,577,578,579]
  | 31 => [533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,576,570,571,572,573,574,575,577,578,579]
  | 32 => [554,555,556,557,558,559,560,561,562,593,594,595,596,597,598,599,600,601,602,603,604,577,570,571,572,573,574,575,576,578,579]
  | 33 => [605,606,607,608,609,578,570,571,572,573,574,575,576,577,655,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,656]
  | _ => []


abbrev frameR15 : MidFrames 78 mass := catalogFrames massFits massOverlap (15 : Fin 16)

private theorem unitOK (i : Fin 34) : UnitListOK 751 (start 15) (mass 15) 31 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR15 : UnitBlock (I:=Fin 34) (b:=78) (lab roster (15 : Fin 16)) :=
  listedUnitBlock (lab roster 15) (label_readback 15) unitLabel unitOK

def donor (i : Fin 11) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 11) :
    CatalogBankOK (r:=751) (b:=78) (M:=mass) (next:=next) (donor i) (15 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 751 78 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(78-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 11) : (spec i).receiverStart = start 15 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 11) : next (donor i) ≠ 15 := by
  fin_cases i <;> decide +kernel

def catalogBankR15 (i : Fin 11) : CatalogBank roster next frameR15 (15 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 15) (label_readback 15) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR15 : CatalogMiddle roster next frameR15 (15 : Fin 16) (Fin 34) (Fin 11) (Fin 45) where
  unit := unitBlockR15
  bank := catalogBankR15
  decode := middleDecode

private theorem bankCutoff (i : Fin 11) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 11) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 11) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 11) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 11) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 11) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 15 := by
  fin_cases i <;> decide +kernel

def maskR15 (i : Fin 11) : CatalogMaskTrace (middleR15.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR15.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 11) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 45) (i : Fin 11) (h : middleR15.decode s = .inr i)
    (k : Fin (middleR15.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR15.bank i).order (.inl (.inr k))).val]! =
      start (middleR15.bank i).donor + coreWidth (middleR15.bank i).donor
        + (maskR15 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR15.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR15.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR15
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R15


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R15
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R15
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 31) :
    some (unitBlockR15.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 31, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 11) (j : Fin 31) :
    ((catalogBankR15 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR15 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_78_139_R15.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 45) (j : Fin 31) :
    (middleR15.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR15,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR15,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR15 (s : Fin 45) (j : Fin 31) : R15.rawTag s j = middleR15.tag s j :=
  rawBands.tag_eq_of_readback 15 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR15.tag middleTagValue s j

#print axioms tagAgreeR15
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R15


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R15
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1678139_receiver15 :
    Nonempty (PairedReceiptCertificate (b:=78) (c:=139) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (15 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR15 tagAgreeR15 maskR15 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1678139_receiver15
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R15
