import PairedInputA16B81C145
import PairedInputA16B81C145Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R14
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 47) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604]
  | 1 => [some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 588,some 587,some 589,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604]
  | 2 => [some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 589,some 587,some 588,some 590,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604]
  | 3 => [some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 590,some 587,some 588,some 589,some 591,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604]
  | 4 => [some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 591,some 587,some 588,some 589,some 590,some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604]
  | 5 => [some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 592,some 587,some 588,some 589,some 590,some 591,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604]
  | 6 => [some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 593,some 587,some 588,some 589,some 590,some 591,some 592,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604]
  | 7 => [some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 605,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 8 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 606,some 605,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 9 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 607,some 605,some 606,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 10 => [some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 608,some 605,some 606,some 607,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 609,some 605,some 606,some 607,some 608,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 610,some 605,some 606,some 607,some 608,some 609,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 182,some 183,some 184,some 185,some 602,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 603,some 604,some 634,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 635]
  | 14 => [some 186,some 187,some 188,some 189,some 190,some 603,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 602,some 623,some 618,some 619,some 620,some 621,some 622,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 15 => [some 191,some 192,some 193,some 194,some 195,some 604,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 602,some 624,some 618,some 619,some 620,some 621,some 622,some 623,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 16 => [some 196,some 197,some 198,some 199,some 200,some 594,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 543,some 625,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 17 => [some 201,some 202,some 203,some 204,some 205,some 595,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 544,some 626,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 18 => [some 206,some 207,some 208,some 209,some 210,some 596,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 545,some 627,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 19 => [some 211,some 212,some 213,some 214,some 215,some 597,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 556,some 628,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 20 => [some 216,some 217,some 218,some 219,some 220,some 598,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 557,some 629,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 630,some 631,some 632,some 633,some 634,some 635]
  | 21 => [some 221,some 222,some 223,some 224,some 225,some 599,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 558,some 630,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 631,some 632,some 633,some 634,some 635]
  | 22 => [some 226,some 227,some 228,some 229,some 230,some 600,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 559,some 631,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 632,some 633,some 634,some 635]
  | 23 => [some 231,some 232,some 233,some 234,some 235,some 601,some 587,some 588,some 589,some 590,some 591,some 592,some 593,some 560,some 632,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 633,some 634,some 635]
  | 24 => [some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 611,some 605,some 606,some 607,some 608,some 609,some 610,some 555,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554]
  | 25 => [some 251,some 252,some 253,some 254,some 255,some 612,some 605,some 606,some 607,some 608,some 609,some 610,some 562,some 561,some 633,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 634,some 635]
  | 26 => [some 256,some 257,some 258,some 259,some 260,some 261,some 613,some 605,some 606,some 607,some 608,some 609,some 610,some 538,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 27 => [some 262,some 263,some 264,some 265,some 266,some 267,some 614,some 605,some 606,some 607,some 608,some 609,some 610,some 539,some 619,some 618,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 28 => [some 268,some 269,some 270,some 271,some 272,some 273,some 615,some 605,some 606,some 607,some 608,some 609,some 610,some 540,some 620,some 618,some 619,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 29 => [some 274,some 275,some 276,some 277,some 278,some 279,some 616,some 605,some 606,some 607,some 608,some 609,some 610,some 541,some 621,some 618,some 619,some 620,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 30 => [some 280,some 281,some 282,some 283,some 284,some 285,some 617,some 605,some 606,some 607,some 608,some 609,some 610,some 542,some 622,some 618,some 619,some 620,some 621,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635]
  | 31 => [some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 561,none,none,none,none,none,none,none,none,none,none,none,none]
  | 32 => [some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 563,some 561,none,none,none,none,none,none,none,none,none,none]
  | 33 => [some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 564,some 561,some 563,none,none,none,none,none,none,none,none,none]
  | 34 => [some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 565,some 561,some 563,some 564,none,none,none,none,none,none,none,none]
  | 35 => [some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 566,some 561,some 563,some 564,some 565,none,none,none,none,none,none,none]
  | 36 => [some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 567,some 561,some 563,some 564,some 565,some 566,none,none,none,none,none,none]
  | 37 => [some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421,some 422,some 423,some 424,some 568,some 561,some 563,some 564,some 565,some 566,some 567,none,none,none,none,none]
  | 38 => [some 425,some 426,some 427,some 428,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 635,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634]
  | 39 => [some 429,some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 448,some 449,some 450,some 547,some 546,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 40 => [some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 548,some 546,some 547,some 549,some 550,some 551,some 552,some 553,some 554,some 555]
  | 41 => [some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 549,some 546,some 547,some 548,some 550,some 551,some 552,some 553,some 554,some 555]
  | 42 => [some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 550,some 546,some 547,some 548,some 549,some 551,some 552,some 553,some 554,some 555]
  | 43 => [some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 569,some 551,some 546,some 547,some 548,some 549,some 550,some 552,some 553,some 554,some 555]
  | 44 => [some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 581,some 582,some 583,some 584,some 585,some 586,some 734,some 735,some 736,some 737,some 738,some 552,some 546,some 547,some 548,some 549,some 550,some 551,some 553,some 554,some 555]
  | 45 => [some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 553,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 554,some 555]
  | 46 => [some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 554,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 555]
  | _ => []

def thirdLabels (i : Fin 47) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,587,587,587,587,587,587,587,587,587,587,587,587,587,587,587,587,587,587]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,588,588,588,588,588,588,588,588,588,588,588,588,588,588,588,588,588,588]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,589,589,589,589,589,589,589,589,589,589,589,589,589,589,589,589,589,589]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,590,590,590,590,590,590,590,590,590,590,590,590,590,590,590,590,590,590]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,591,591,591,591,591,591,591,591,591,591,591,591,591,591,591,591,591,591]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,592,592,592,592,592,592,592,592,592,592,592,592,592,592,592,592,592,592]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,593,593,593,593,593,593,593,593,593,593,593,593,593,593,593,593,593,593]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,605,605,605,605,605,605,605,605,605,605,605,605,605,605,605,605,605,605]
  | 8 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,606,606,606,606,606,606,606,606,606,606,606,606,606,606,606,606,606,606]
  | 9 => [126,127,128,129,130,131,132,133,134,135,136,137,138,139,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607,607]
  | 10 => [140,141,142,143,144,145,146,147,148,149,150,151,152,153,608,608,608,608,608,608,608,608,608,608,608,608,608,608,608,608,608,608]
  | 11 => [154,155,156,157,158,159,160,161,162,163,164,165,166,167,609,609,609,609,609,609,609,609,609,609,609,609,609,609,609,609,609,609]
  | 12 => [168,169,170,171,172,173,174,175,176,177,178,179,180,181,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610]
  | 13 => [182,183,184,185,602,602,602,602,602,602,602,602,602,602,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634,634]
  | 14 => [186,187,188,189,190,603,603,603,603,603,603,603,603,603,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623,623]
  | 15 => [191,192,193,194,195,604,604,604,604,604,604,604,604,604,624,624,624,624,624,624,624,624,624,624,624,624,624,624,624,624,624,624]
  | 16 => [196,197,198,199,200,594,594,594,594,594,594,594,594,543,625,625,625,625,625,625,625,625,625,625,625,625,625,625,625,625,625,625]
  | 17 => [201,202,203,204,205,595,595,595,595,595,595,595,595,544,626,626,626,626,626,626,626,626,626,626,626,626,626,626,626,626,626,626]
  | 18 => [206,207,208,209,210,596,596,596,596,596,596,596,596,545,627,627,627,627,627,627,627,627,627,627,627,627,627,627,627,627,627,627]
  | 19 => [211,212,213,214,215,597,597,597,597,597,597,597,597,556,628,628,628,628,628,628,628,628,628,628,628,628,628,628,628,628,628,628]
  | 20 => [216,217,218,219,220,598,598,598,598,598,598,598,598,557,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629,629]
  | 21 => [221,222,223,224,225,599,599,599,599,599,599,599,599,558,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630,630]
  | 22 => [226,227,228,229,230,600,600,600,600,600,600,600,600,559,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631,631]
  | 23 => [231,232,233,234,235,601,601,601,601,601,601,601,601,560,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632,632]
  | 24 => [236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,611,611,611,611,611,611,611,555,555,555,555,555,555,555,555,555,555]
  | 25 => [251,252,253,254,255,612,612,612,612,612,612,612,562,562,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633,633]
  | 26 => [256,257,258,259,260,261,613,613,613,613,613,613,613,538,618,618,618,618,618,618,618,618,618,618,618,618,618,618,618,618,618,618]
  | 27 => [262,263,264,265,266,267,614,614,614,614,614,614,614,539,619,619,619,619,619,619,619,619,619,619,619,619,619,619,619,619,619,619]
  | 28 => [268,269,270,271,272,273,615,615,615,615,615,615,615,540,620,620,620,620,620,620,620,620,620,620,620,620,620,620,620,620,620,620]
  | 29 => [274,275,276,277,278,279,616,616,616,616,616,616,616,541,621,621,621,621,621,621,621,621,621,621,621,621,621,621,621,621,621,621]
  | 30 => [280,281,282,283,284,285,617,617,617,617,617,617,617,542,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622]
  | 31 => [286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,561,561,561,561,561,561,561,561,561,561,561,561,561]
  | 32 => [305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,563,563,563,563,563,563,563,563,563,563,563,563]
  | 33 => [325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,564,564,564,564,564,564,564,564,564,564,564,564]
  | 34 => [345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,565,565,565,565,565,565,565,565,565,565,565,565]
  | 35 => [365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,566,566,566,566,566,566,566,566,566,566,566,566]
  | 36 => [385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,567,567,567,567,567,567,567,567,567,567,567,567]
  | 37 => [405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,568,568,568,568,568,568,568,568,568,568,568,568]
  | 38 => [425,426,427,428,546,546,546,546,546,546,546,546,546,546,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635,635]
  | 39 => [429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,547,547,547,547,547,547,547,547,547,547]
  | 40 => [451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,548,548,548,548,548,548,548,548,548,548]
  | 41 => [473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,549,549,549,549,549,549,549,549,549,549]
  | 42 => [495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,550,550,550,550,550,550,550,550,550,550]
  | 43 => [517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,569,551,551,551,551,551,551,551,551,551,551]
  | 44 => [570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,734,735,736,737,738,552,552,552,552,552,552,552,552,552,552]
  | 45 => [739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,553,553,553,553,553,553,553,553,553,553]
  | 46 => [761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,554,554,554,554,554,554,554,554,554,554]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257282852399214341694423040,2515179687399399878054645825,3772769643518096686921031810,5030359524715191569828556995,6287949405893995046015877380,7545539287072794056527728965,8803129168251593065949327750,11318001901829606417065083400,12575898736829791953425306185,13833488692948488762291692170,15091078574145583645199217355,18844198375770266064364028684,22636310832438511559023326159,26409382707430093719557973138,30182157073332978015513699669,31439747028298753389583500824,35212516598048174121918506650,38984979287763180156477626140,38985286316542769292061308895,40242876197721568301482641439,41500466078900367310886930464,42758055960078880377491822689,44015641043933284319313406114,44015645841257965329746639075,45273235722436764339167971619,46530825603615563348572260644,49046000568648194414165252453,49046005365973161367431969255,50303595247151960376853297639,51561185128330473443441150504,52799125167616139661173758569,52818775009509558395695966890,54076364890688357405100255914,20396223983446066571984681707,27647016118475174286471357585,55333954771847135877419603927,5010397833293074706006723372,11298390362586928711091945861,17920343904637111103119213258,2819350010872872899599,0,0,0,0,0,55320445505565431034554613760,56591544653045955423959960364,57849134534224468490547813229,903892727097261788021582766] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 145 mass next (14 : Fin 16) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 47) : thirdData.check start 783 32 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 47) (j : Fin 32) : Fin 783 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 47) (j : Fin 32) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 47) : (thirdLabels i).length=32 := (thirdChecks i).1

theorem third (T : Fin 98 ⊕ Fin 47 ≃ Fin 145) :
    ∃ q : RawVar 783 145 → ℂ,
      (pivotBlock T ((markRows (b:=145) (thirdHead roster next noFixed 14)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 14))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R14


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R14
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 47) : (rawLabels s).length=32 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (14 : Fin 16) 783)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 47) (j : Fin 32) : Option (Fin 783) :=
  rawBands.tag (14 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 81 mass)
    (x : RawVar 783 81 → ℂ) (z : ListOf 783 145) (hx : ChartsAt roster next F x)
    (s : Fin 47) (j : Fin 32) {m : Fin 783} (hm : rawTag s j=some m) :
    box (axis (14 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (14 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R14


namespace RectangularH3.SmallWide.Split186.Pilot16_81_145_R14

def spec (i : Fin 13) : BankSpec :=
  match i.val with
  | 0 => ⟨587,636,685,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[98,99,100,101,102,103,104,105,106,107,108,109,110,111],[]⟩
  | 1 => ⟨587,636,685,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[112,113,114,115,116,117,118,119,120,121,122,123,124,125],[]⟩
  | 2 => ⟨587,636,685,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[126,127,128,129,130,131,132,133,134,135,136,137,138,139],[]⟩
  | 3 => ⟨587,636,685,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[140,141,142,143,144,145,146,147,148,149,150,151,152,153],[]⟩
  | 4 => ⟨587,636,685,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15,16],[154,155,156,157,158,159,160,161,162,163,164,165,166,167],[]⟩
  | 5 => ⟨587,636,685,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15,16],[168,169,170,171,172,173,174,175,176,177,178,179,180,181],[]⟩
  | 6 => ⟨538,587,685,18,[23],[5,6,7,8,9,10,11,12,13,14,15,16],[286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304],[]⟩
  | 7 => ⟨538,587,685,18,[25,23],[7,8,9,10,11,12,13,14,15,16],[305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324],[]⟩
  | 8 => ⟨538,587,685,18,[26,23,25],[8,9,10,11,12,13,14,15,16],[325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344],[]⟩
  | 9 => ⟨538,587,685,18,[27,23,25,26],[9,10,11,12,13,14,15,16],[345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364],[]⟩
  | 10 => ⟨538,587,685,18,[28,23,25,26,27],[10,11,12,13,14,15,16],[365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384],[]⟩
  | 11 => ⟨538,587,685,18,[29,23,25,26,27,28],[11,12,13,14,15,16],[385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404],[]⟩
  | 12 => ⟨538,587,685,18,[30,23,25,26,27,28,29],[12,13,14,15,16],[405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 13) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 6 => [19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  | 7 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 8 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 9 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 10 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 11 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | 12 => [20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
  | _ => []

def rawRow (i : Fin 47) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B81C145.R14.rawLabels i

def donorMass (i : Fin 13) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def successorMass (i : Fin 13) : ℕ := (#[49,49,49,49,49,49,49,49,49,49,49,49,49] : Array ℕ)[i.val]!
def owner (i : Fin 13) : ℕ := (#[12,12,12,12,12,12,11,11,11,11,11,11,11] : Array ℕ)[i.val]!
def offset (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,5,7,8,9,10,11,12] : Array ℕ)[i.val]!
def seat (i : Fin 13) : ℕ := (#[7,8,9,10,11,12,31,32,33,34,35,36,37] : Array ℕ)[i.val]!

def rawTag (i : Fin 13) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩)[j]!)


set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin 13) : BankOK 783 81 (donorMass i) (successorMass i) 49
    (donorMass i-(81-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin 13) : (receipt i).length=32 := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin 13) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin 13) : (receipt i).all (fun j => j<32)=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin 13) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.Pilot16_81_145_R14



namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R14
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R14
noncomputable section

def unitSeat (i : Fin 34) : Fin 47 := (#[0,1,2,3,4,5,6,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,38,39,40,41,42,43,44,45,46] : Array (Fin 47))[i.val]!
def bankSeat (i : Fin 13) : Fin 47 := ⟨RectangularH3.SmallWide.Split186.Pilot16_81_145_R14.seat i % 47,Nat.mod_lt _ (by decide : 0 < 47)⟩
def maskedTailNat (i : Fin 13) : ℕ := (#[0,1,2,3,4,5,5,7,8,9,10,11,12] : Array ℕ)[i.val]!
def middleDecode (s : Fin 47) : Fin 34 ⊕ Fin 13 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11,.inr 12,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33] : Array (Fin 34 ⊕ Fin 13))[s.val]!

theorem seat_readback (s : Fin 47) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,588,587,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,589,587,588,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,590,587,588,589,591,592,593,594,595,596,597,598,599,600,601,602,603,604]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,591,587,588,589,590,592,593,594,595,596,597,598,599,600,601,602,603,604]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,592,587,588,589,590,591,593,594,595,596,597,598,599,600,601,602,603,604]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,593,587,588,589,590,591,592,594,595,596,597,598,599,600,601,602,603,604]
  | 7 => [182,183,184,185,602,587,588,589,590,591,592,593,603,604,634,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,635]
  | 8 => [186,187,188,189,190,603,587,588,589,590,591,592,593,602,623,618,619,620,621,622,624,625,626,627,628,629,630,631,632,633,634,635]
  | 9 => [191,192,193,194,195,604,587,588,589,590,591,592,593,602,624,618,619,620,621,622,623,625,626,627,628,629,630,631,632,633,634,635]
  | 10 => [196,197,198,199,200,594,587,588,589,590,591,592,593,543,625,618,619,620,621,622,623,624,626,627,628,629,630,631,632,633,634,635]
  | 11 => [201,202,203,204,205,595,587,588,589,590,591,592,593,544,626,618,619,620,621,622,623,624,625,627,628,629,630,631,632,633,634,635]
  | 12 => [206,207,208,209,210,596,587,588,589,590,591,592,593,545,627,618,619,620,621,622,623,624,625,626,628,629,630,631,632,633,634,635]
  | 13 => [211,212,213,214,215,597,587,588,589,590,591,592,593,556,628,618,619,620,621,622,623,624,625,626,627,629,630,631,632,633,634,635]
  | 14 => [216,217,218,219,220,598,587,588,589,590,591,592,593,557,629,618,619,620,621,622,623,624,625,626,627,628,630,631,632,633,634,635]
  | 15 => [221,222,223,224,225,599,587,588,589,590,591,592,593,558,630,618,619,620,621,622,623,624,625,626,627,628,629,631,632,633,634,635]
  | 16 => [226,227,228,229,230,600,587,588,589,590,591,592,593,559,631,618,619,620,621,622,623,624,625,626,627,628,629,630,632,633,634,635]
  | 17 => [231,232,233,234,235,601,587,588,589,590,591,592,593,560,632,618,619,620,621,622,623,624,625,626,627,628,629,630,631,633,634,635]
  | 18 => [236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,611,605,606,607,608,609,610,555,546,547,548,549,550,551,552,553,554]
  | 19 => [251,252,253,254,255,612,605,606,607,608,609,610,562,561,633,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,634,635]
  | 20 => [256,257,258,259,260,261,613,605,606,607,608,609,610,538,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635]
  | 21 => [262,263,264,265,266,267,614,605,606,607,608,609,610,539,619,618,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635]
  | 22 => [268,269,270,271,272,273,615,605,606,607,608,609,610,540,620,618,619,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635]
  | 23 => [274,275,276,277,278,279,616,605,606,607,608,609,610,541,621,618,619,620,622,623,624,625,626,627,628,629,630,631,632,633,634,635]
  | 24 => [280,281,282,283,284,285,617,605,606,607,608,609,610,542,622,618,619,620,621,623,624,625,626,627,628,629,630,631,632,633,634,635]
  | 25 => [425,426,427,428,546,547,548,549,550,551,552,553,554,555,635,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634]
  | 26 => [429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,547,546,548,549,550,551,552,553,554,555]
  | 27 => [451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,548,546,547,549,550,551,552,553,554,555]
  | 28 => [473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,549,546,547,548,550,551,552,553,554,555]
  | 29 => [495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,550,546,547,548,549,551,552,553,554,555]
  | 30 => [517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,569,551,546,547,548,549,550,552,553,554,555]
  | 31 => [570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,734,735,736,737,738,552,546,547,548,549,550,551,553,554,555]
  | 32 => [739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,553,546,547,548,549,550,551,552,554,555]
  | 33 => [761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,554,546,547,548,549,550,551,552,553,555]
  | _ => []


abbrev frameR14 : MidFrames 81 mass := catalogFrames massFits massOverlap (14 : Fin 16)

private theorem unitOK (i : Fin 34) : UnitListOK 783 (start 14) (mass 14) 32 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR14 : UnitBlock (I:=Fin 34) (b:=81) (lab roster (14 : Fin 16)) :=
  listedUnitBlock (lab roster 14) (label_readback 14) unitLabel unitOK

def donor (i : Fin 13) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 13) :
    CatalogBankOK (r:=783) (b:=81) (M:=mass) (next:=next) (donor i) (14 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 783 81 (mass (donor i)) (mass (next (donor i))) 49
    (mass (donor i)-(81-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 13) : (spec i).receiverStart = start 14 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 13) : next (donor i) ≠ 14 := by
  fin_cases i <;> decide +kernel

def catalogBankR14 (i : Fin 13) : CatalogBank roster next frameR14 (14 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 14) (label_readback 14) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR14 : CatalogMiddle roster next frameR14 (14 : Fin 16) (Fin 34) (Fin 13) (Fin 47) where
  unit := unitBlockR14
  bank := catalogBankR14
  decode := middleDecode

private theorem bankCutoff (i : Fin 13) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 13) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 13) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 13) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 13) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 13) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 14 := by
  fin_cases i <;> decide +kernel

def maskR14 (i : Fin 13) : CatalogMaskTrace (middleR14.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR14.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 13) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 47) (i : Fin 13) (h : middleR14.decode s = .inr i)
    (k : Fin (middleR14.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR14.bank i).order (.inl (.inr k))).val]! =
      start (middleR14.bank i).donor + coreWidth (middleR14.bank i).donor
        + (maskR14 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR14.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR14.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR14
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R14


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R14
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_81_145_R14
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 32) :
    some (unitBlockR14.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 32, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 13) (j : Fin 32) :
    ((catalogBankR14 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR14 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_81_145_R14.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 47) (j : Fin 32) :
    (middleR14.tag s j).map Fin.val = (rawLabels s)[j.val]! := by
  have hs := seat_readback s
  cases h : middleDecode s with
  | inl i =>
    rw [h] at hs
    change unitSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR14,h,Sum.elim_inl,Option.map_some,hs]
      using unitTag i j
  | inr i =>
    rw [h] at hs
    change bankSeat i=s at hs
    simpa only [CatalogMiddle.tag,middleR14,h,Sum.elim_inr,hs] using bankTag i j

theorem tagAgreeR14 (s : Fin 47) (j : Fin 32) : R14.rawTag s j = middleR14.tag s j :=
  rawBands.tag_eq_of_readback 14 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR14.tag middleTagValue s j

#print axioms tagAgreeR14
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R14


namespace RectangularH3.SmallWide.Paired186.InputA16B81C145.R14
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1681145_receiver14 :
    Nonempty (PairedReceiptCertificate (b:=81) (c:=145) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (14 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR14 tagAgreeR14 maskR14 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1681145_receiver14
end RectangularH3.SmallWide.Paired186.InputA16B81C145.R14
