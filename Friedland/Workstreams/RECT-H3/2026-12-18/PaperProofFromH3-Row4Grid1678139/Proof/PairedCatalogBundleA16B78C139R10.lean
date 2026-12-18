import PairedInputA16B78C139
import PairedInputA16B78C139Bands
import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases
import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import SplitR2UnitMiddle171
import PairedCatalogTagValue190


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R10
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 45) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391]
  | 1 => [some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 376,some 375,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391]
  | 2 => [some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 377,some 375,some 376,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391]
  | 3 => [some 42,some 43,some 44,some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 378,some 375,some 376,some 377,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391]
  | 4 => [some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 379,some 375,some 376,some 377,some 378,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391]
  | 5 => [some 70,some 71,some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 380,some 375,some 376,some 377,some 378,some 379,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391]
  | 6 => [some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 381,some 375,some 376,some 377,some 378,some 379,some 380,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391]
  | 7 => [some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 108,some 109,some 110,some 111,some 382,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391]
  | 8 => [some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 383,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391]
  | 9 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 393,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 10 => [some 140,some 141,some 142,some 143,some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 394,some 393,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 11 => [some 154,some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 395,some 393,some 394,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 12 => [some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 396,some 393,some 394,some 395,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 13 => [some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 397,some 393,some 394,some 395,some 396,none,none,none,none,none,none,none,none,none,none,none,none]
  | 14 => [some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 208,some 209,some 398,some 393,some 394,some 395,some 396,some 397,none,none,none,none,none,none,none,none,none,none,none]
  | 15 => [some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 402,some 393,some 394,some 395,some 396,some 397,some 398,none,none,none,none,none,none,none,some 352]
  | 16 => [some 226,some 227,some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 384,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 334]
  | 17 => [some 246,some 247,some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 385,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 335]
  | 18 => [some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 386,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 336]
  | 19 => [some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 387,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 346]
  | 20 => [some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 388,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 347]
  | 21 => [some 326,some 327,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 516,some 389,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 348]
  | 22 => [some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 390,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 349]
  | 23 => [some 537,some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 391,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 350]
  | 24 => [some 557,some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 392,some 375,some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 351]
  | 25 => [some 577,some 578,some 579,some 580,some 581,some 403,some 393,some 394,some 395,some 396,some 397,some 398,some 402,some 332,some 419,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 420,some 421]
  | 26 => [some 582,some 583,some 584,some 585,some 586,some 404,some 393,some 394,some 395,some 396,some 397,some 398,some 402,some 333,some 420,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 421]
  | 27 => [some 587,some 588,some 589,some 590,some 591,some 592,some 399,some 393,some 394,some 395,some 396,some 397,some 398,some 329,some 410,some 405,some 406,some 407,some 408,some 409,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | 28 => [some 593,some 594,some 595,some 596,some 597,some 598,some 400,some 393,some 394,some 395,some 396,some 397,some 398,some 330,some 411,some 405,some 406,some 407,some 408,some 409,some 410,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | 29 => [some 599,some 600,some 601,some 602,some 603,some 604,some 401,some 393,some 394,some 395,some 396,some 397,some 398,some 331,some 412,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | 30 => [some 605,some 606,some 607,some 608,some 353,none,none,none,none,none,none,none,none,none,some 421,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420]
  | 31 => [some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 354,some 353,none,none,none,none,none,none,none,none]
  | 32 => [some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 355,some 353,some 354,none,none,none,none,none,none,none]
  | 33 => [some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 356,some 353,some 354,some 355,none,none,none,none,none,none]
  | 34 => [some 672,some 673,some 674,some 675,some 676,some 677,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 413,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | 35 => [some 678,some 679,some 680,some 681,some 682,some 683,some 338,some 337,some 339,some 340,some 341,some 342,some 343,some 344,some 414,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | 36 => [some 684,some 685,some 686,some 687,some 688,some 689,some 339,some 337,some 338,some 340,some 341,some 342,some 343,some 344,some 415,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 416,some 417,some 418,some 419,some 420,some 421]
  | 37 => [some 690,some 691,some 692,some 693,some 694,some 695,some 340,some 337,some 338,some 339,some 341,some 342,some 343,some 344,some 416,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 417,some 418,some 419,some 420,some 421]
  | 38 => [some 696,some 697,some 698,some 699,some 700,some 701,some 341,some 337,some 338,some 339,some 340,some 342,some 343,some 344,some 417,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 418,some 419,some 420,some 421]
  | 39 => [some 702,some 703,some 704,some 705,some 706,some 707,some 342,some 337,some 338,some 339,some 340,some 341,some 343,some 344,some 418,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 419,some 420,some 421]
  | 40 => [some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 343,some 337,some 338,some 339,some 340,some 341,some 342,some 407,some 405,some 406,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | 41 => [some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 344,some 337,some 338,some 339,some 340,some 341,some 342,some 408,some 405,some 406,some 407,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | 42 => [some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 345,some 337,some 338,some 339,some 340,some 341,some 342,some 409,some 405,some 406,some 407,some 408,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | 43 => [some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 357,some 353,some 354,some 355,some 356,some 406,some 405,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | 44 => [some 738,some 739,some 740,some 741,some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 328,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 421]
  | _ => []

def thirdLabels (i : Fin 45) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375,375]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376,376]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377,377]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378,378]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380,380]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,381]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382,382]
  | 8 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383,383]
  | 9 => [126,127,128,129,130,131,132,133,134,135,136,137,138,139,393,393,393,393,393,393,393,393,393,393,393,393,393,393,393,393,393]
  | 10 => [140,141,142,143,144,145,146,147,148,149,150,151,152,153,394,394,394,394,394,394,394,394,394,394,394,394,394,394,394,394,394]
  | 11 => [154,155,156,157,158,159,160,161,162,163,164,165,166,167,395,395,395,395,395,395,395,395,395,395,395,395,395,395,395,395,395]
  | 12 => [168,169,170,171,172,173,174,175,176,177,178,179,180,181,396,396,396,396,396,396,396,396,396,396,396,396,396,396,396,396,396]
  | 13 => [182,183,184,185,186,187,188,189,190,191,192,193,194,195,397,397,397,397,397,397,397,397,397,397,397,397,397,397,397,397,397]
  | 14 => [196,197,198,199,200,201,202,203,204,205,206,207,208,209,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398]
  | 15 => [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,402,402,402,402,402,402,402,402,402,402,402,402,402,402,352]
  | 16 => [226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,384,384,384,384,384,384,384,384,384,384,334]
  | 17 => [246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,385,385,385,385,385,385,385,385,385,385,335]
  | 18 => [266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,386,386,386,386,386,386,386,386,386,386,336]
  | 19 => [286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,387,387,387,387,387,387,387,387,387,387,346]
  | 20 => [306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,388,388,388,388,388,388,388,388,388,388,347]
  | 21 => [326,327,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,516,389,389,389,389,389,389,389,389,389,389,348]
  | 22 => [517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,390,390,390,390,390,390,390,390,390,390,349]
  | 23 => [537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,391,391,391,391,391,391,391,391,391,391,350]
  | 24 => [557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,392,392,392,392,392,392,392,392,392,392,351]
  | 25 => [577,578,579,580,581,403,403,403,403,403,403,403,403,332,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419,419]
  | 26 => [582,583,584,585,586,404,404,404,404,404,404,404,404,333,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420,420]
  | 27 => [587,588,589,590,591,592,399,399,399,399,399,399,399,329,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410,410]
  | 28 => [593,594,595,596,597,598,400,400,400,400,400,400,400,330,411,411,411,411,411,411,411,411,411,411,411,411,411,411,411,411,411]
  | 29 => [599,600,601,602,603,604,401,401,401,401,401,401,401,331,412,412,412,412,412,412,412,412,412,412,412,412,412,412,412,412,412]
  | 30 => [605,606,607,608,353,353,353,353,353,353,353,353,353,353,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421,421]
  | 31 => [609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,354,354,354,354,354,354,354,354,354,354]
  | 32 => [630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,355,355,355,355,355,355,355,355,355,355]
  | 33 => [651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,356,356,356,356,356,356,356,356,356,356]
  | 34 => [672,673,674,675,676,677,337,337,337,337,337,337,337,337,413,413,413,413,413,413,413,413,413,413,413,413,413,413,413,413,413]
  | 35 => [678,679,680,681,682,683,338,338,338,338,338,338,338,338,414,414,414,414,414,414,414,414,414,414,414,414,414,414,414,414,414]
  | 36 => [684,685,686,687,688,689,339,339,339,339,339,339,339,339,415,415,415,415,415,415,415,415,415,415,415,415,415,415,415,415,415]
  | 37 => [690,691,692,693,694,695,340,340,340,340,340,340,340,340,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416,416]
  | 38 => [696,697,698,699,700,701,341,341,341,341,341,341,341,341,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417]
  | 39 => [702,703,704,705,706,707,342,342,342,342,342,342,342,342,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418,418]
  | 40 => [708,709,710,711,712,713,714,343,343,343,343,343,343,343,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407,407]
  | 41 => [715,716,717,718,719,720,721,344,344,344,344,344,344,344,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408,408]
  | 42 => [722,723,724,725,726,727,728,345,345,345,345,345,345,345,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409,409]
  | 43 => [729,730,731,732,733,734,735,736,737,357,357,357,357,357,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406,406]
  | 44 => [738,739,740,741,742,743,744,745,746,747,748,749,750,328,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405,405]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257282852399214341694423040,2515179687399399878054645825,3772769643518096686921031810,5030359524715191569828556995,6287949405893995046015877380,7545539287072794056527728965,8803129168251593065949327750,11318001901829606417065083400,12575898736829791953425306185,13833488692948488762291692170,15091078574145583645199217355,16348668455324387121386537740,17606258336503186131898389325,18863848217681985141319988110,20121438098860784150741320655,21379027980039583159071867920,22636617861200081828241019985,23893900713617596511278408850,23894207742397181179005318355,25151797623575980188426650835,21362443927265358734708262164,30162195404584689195971393682,26409387504754779221674555279,10040757305284698389932758357,33699166944965428303073453136,45253254789285150817683568476,32655178149,0,0,0,0,0,27666977385933578207246680064,28924567267112091273857164694,30182152350966495215678748119,30182157148291176226111981080,33954926790656351407335380568,37727691638039289202396481307,38985286316542769292061308894,40242876197721568300391856095,41500466077729145464954161184,41500466078900367310903973985,45273235647478566197289167010,49045698337193572231848286500,51561185127159537540324555239,54076364890688071462283815529,864593043310424318977166059] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 139 mass next (10 : Fin 16) :=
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
      (pivotBlock T ((markRows (b:=139) (thirdHead roster next noFixed 10)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 10))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R10


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R10
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
noncomputable section

set_option maxHeartbeats 5000000 in
theorem rawChecks (s : Fin 45) : (rawLabels s).length=31 ∧
    ((rawLabels s).zip (thirdLabels s)).all (rawBands.checkCell (10 : Fin 16) 751)=true := by
  fin_cases s <;> decide +kernel

def rawTag (s : Fin 45) (j : Fin 31) : Option (Fin 751) :=
  rawBands.tag (10 : Fin 16) rawLabels thirdLabels (by decide) rawChecks s j

theorem raw_origin (F : MidFrames 78 mass)
    (x : RawVar 751 78 → ℂ) (z : ListOf 751 139) (hx : ChartsAt roster next F x)
    (s : Fin 45) (j : Fin 31) {m : Fin 751} (hm : rawTag s j=some m) :
    box (axis (10 : Fin 16)) (middleRaw x m) (z (mark s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z :=
  rawBands.zip_tangent roster ink label_readback ink_readback
    (10 : Fin 16) rawLabels thirdLabels mark (by decide) rawChecks thirdLength mark_readback F x z hx s j hm

#print axioms raw_origin
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R10


namespace RectangularH3.SmallWide.Split186.Pilot16_78_139_R10

def spec (i : Fin 11) : BankSpec :=
  match i.val with
  | 0 => ⟨375,422,469,18,[18],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[126,127,128,129,130,131,132,133,134,135,136,137,138,139],[]⟩
  | 1 => ⟨375,422,469,18,[19,18],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[140,141,142,143,144,145,146,147,148,149,150,151,152,153],[]⟩
  | 2 => ⟨375,422,469,18,[20,18,19],[2,3,4,5,6,7,8,9,10,11,12,13,14,15],[154,155,156,157,158,159,160,161,162,163,164,165,166,167],[]⟩
  | 3 => ⟨375,422,469,18,[21,18,19,20],[3,4,5,6,7,8,9,10,11,12,13,14,15],[168,169,170,171,172,173,174,175,176,177,178,179,180,181],[]⟩
  | 4 => ⟨375,422,469,18,[22,18,19,20,21],[4,5,6,7,8,9,10,11,12,13,14,15],[182,183,184,185,186,187,188,189,190,191,192,193,194,195],[]⟩
  | 5 => ⟨375,422,469,18,[23,18,19,20,21,22],[5,6,7,8,9,10,11,12,13,14,15],[196,197,198,199,200,201,202,203,204,205,206,207,208,209],[]⟩
  | 6 => ⟨375,422,469,18,[27,18,19,20,21,22,23],[9,10,11,12,13,14,15],[210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,352],[]⟩
  | 7 => ⟨328,375,469,18,[25],[7,8,9,10,11,12,13,14,15],[605,606,607,608],[46,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]⟩
  | 8 => ⟨328,375,469,18,[26,25],[8,9,10,11,12,13,14,15],[609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629],[]⟩
  | 9 => ⟨328,375,469,18,[27,25,26],[9,10,11,12,13,14,15],[630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650],[]⟩
  | 10 => ⟨328,375,469,18,[28,25,26,27],[10,11,12,13,14,15],[651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671],[]⟩
  | _ => ⟨0,0,0,0,[],[],[],[]⟩

def receipt (i : Fin 11) : List ℕ :=
  match i.val with
  | 0 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 2 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 4 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 5 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 6 => [16,17,18,19,20,21,22,23,24,25,26,27,28,29,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,30]
  | 7 => [4,5,6,7,8,9,10,11,12,13,0,1,2,3,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
  | 8 => [21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 9 => [21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | 10 => [21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  | _ => []

def rawRow (i : Fin 45) : List (Option ℕ) := RectangularH3.SmallWide.Paired186.InputA16B78C139.R10.rawLabels i

def donorMass (i : Fin 11) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def successorMass (i : Fin 11) : ℕ := (#[47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[i.val]!
def owner (i : Fin 11) : ℕ := (#[8,8,8,8,8,8,8,7,7,7,7] : Array ℕ)[i.val]!
def offset (i : Fin 11) : ℕ := (#[0,1,2,3,4,5,9,7,8,9,10] : Array ℕ)[i.val]!
def seat (i : Fin 11) : ℕ := (#[9,10,11,12,13,14,15,30,31,32,33] : Array ℕ)[i.val]!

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
end RectangularH3.SmallWide.Split186.Pilot16_78_139_R10



namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R10
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R10
noncomputable section

def unitSeat (i : Fin 34) : Fin 45 := (#[0,1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,25,26,27,28,29,34,35,36,37,38,39,40,41,42,43,44] : Array (Fin 45))[i.val]!
def bankSeat (i : Fin 11) : Fin 45 := ⟨RectangularH3.SmallWide.Split186.Pilot16_78_139_R10.seat i % 45,Nat.mod_lt _ (by decide : 0 < 45)⟩
def maskedTailNat (i : Fin 11) : ℕ := (#[0,1,2,3,4,5,9,7,8,9,10] : Array ℕ)[i.val]!
def middleDecode (s : Fin 45) : Fin 34 ⊕ Fin 11 :=
  (#[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inl 9,.inl 10,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inr 7,.inr 8,.inr 9,.inr 10,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,.inl 31,.inl 32,.inl 33] : Array (Fin 34 ⊕ Fin 11))[s.val]!

theorem seat_readback (s : Fin 45) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 34) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391]
  | 1 => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,376,375,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391]
  | 2 => [28,29,30,31,32,33,34,35,36,37,38,39,40,41,377,375,376,378,379,380,381,382,383,384,385,386,387,388,389,390,391]
  | 3 => [42,43,44,45,46,47,48,49,50,51,52,53,54,55,378,375,376,377,379,380,381,382,383,384,385,386,387,388,389,390,391]
  | 4 => [56,57,58,59,60,61,62,63,64,65,66,67,68,69,379,375,376,377,378,380,381,382,383,384,385,386,387,388,389,390,391]
  | 5 => [70,71,72,73,74,75,76,77,78,79,80,81,82,83,380,375,376,377,378,379,381,382,383,384,385,386,387,388,389,390,391]
  | 6 => [84,85,86,87,88,89,90,91,92,93,94,95,96,97,381,375,376,377,378,379,380,382,383,384,385,386,387,388,389,390,391]
  | 7 => [98,99,100,101,102,103,104,105,106,107,108,109,110,111,382,375,376,377,378,379,380,381,383,384,385,386,387,388,389,390,391]
  | 8 => [112,113,114,115,116,117,118,119,120,121,122,123,124,125,383,375,376,377,378,379,380,381,382,384,385,386,387,388,389,390,391]
  | 9 => [226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,384,375,376,377,378,379,380,381,382,383,334]
  | 10 => [246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,385,375,376,377,378,379,380,381,382,383,335]
  | 11 => [266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,386,375,376,377,378,379,380,381,382,383,336]
  | 12 => [286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,387,375,376,377,378,379,380,381,382,383,346]
  | 13 => [306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,388,375,376,377,378,379,380,381,382,383,347]
  | 14 => [326,327,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,516,389,375,376,377,378,379,380,381,382,383,348]
  | 15 => [517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,390,375,376,377,378,379,380,381,382,383,349]
  | 16 => [537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,391,375,376,377,378,379,380,381,382,383,350]
  | 17 => [557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,392,375,376,377,378,379,380,381,382,383,351]
  | 18 => [577,578,579,580,581,403,393,394,395,396,397,398,402,332,419,405,406,407,408,409,410,411,412,413,414,415,416,417,418,420,421]
  | 19 => [582,583,584,585,586,404,393,394,395,396,397,398,402,333,420,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,421]
  | 20 => [587,588,589,590,591,592,399,393,394,395,396,397,398,329,410,405,406,407,408,409,411,412,413,414,415,416,417,418,419,420,421]
  | 21 => [593,594,595,596,597,598,400,393,394,395,396,397,398,330,411,405,406,407,408,409,410,412,413,414,415,416,417,418,419,420,421]
  | 22 => [599,600,601,602,603,604,401,393,394,395,396,397,398,331,412,405,406,407,408,409,410,411,413,414,415,416,417,418,419,420,421]
  | 23 => [672,673,674,675,676,677,337,338,339,340,341,342,343,344,413,405,406,407,408,409,410,411,412,414,415,416,417,418,419,420,421]
  | 24 => [678,679,680,681,682,683,338,337,339,340,341,342,343,344,414,405,406,407,408,409,410,411,412,413,415,416,417,418,419,420,421]
  | 25 => [684,685,686,687,688,689,339,337,338,340,341,342,343,344,415,405,406,407,408,409,410,411,412,413,414,416,417,418,419,420,421]
  | 26 => [690,691,692,693,694,695,340,337,338,339,341,342,343,344,416,405,406,407,408,409,410,411,412,413,414,415,417,418,419,420,421]
  | 27 => [696,697,698,699,700,701,341,337,338,339,340,342,343,344,417,405,406,407,408,409,410,411,412,413,414,415,416,418,419,420,421]
  | 28 => [702,703,704,705,706,707,342,337,338,339,340,341,343,344,418,405,406,407,408,409,410,411,412,413,414,415,416,417,419,420,421]
  | 29 => [708,709,710,711,712,713,714,343,337,338,339,340,341,342,407,405,406,408,409,410,411,412,413,414,415,416,417,418,419,420,421]
  | 30 => [715,716,717,718,719,720,721,344,337,338,339,340,341,342,408,405,406,407,409,410,411,412,413,414,415,416,417,418,419,420,421]
  | 31 => [722,723,724,725,726,727,728,345,337,338,339,340,341,342,409,405,406,407,408,410,411,412,413,414,415,416,417,418,419,420,421]
  | 32 => [729,730,731,732,733,734,735,736,737,357,353,354,355,356,406,405,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421]
  | 33 => [738,739,740,741,742,743,744,745,746,747,748,749,750,328,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421]
  | _ => []


abbrev frameR10 : MidFrames 78 mass := catalogFrames massFits massOverlap (10 : Fin 16)

private theorem unitOK (i : Fin 34) : UnitListOK 751 (start 10) (mass 10) 31 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR10 : UnitBlock (I:=Fin 34) (b:=78) (lab roster (10 : Fin 16)) :=
  listedUnitBlock (lab roster 10) (label_readback 10) unitLabel unitOK

def donor (i : Fin 11) : Fin 16 :=
  ⟨owner i % 16,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 11) :
    CatalogBankOK (r:=751) (b:=78) (M:=mass) (next:=next) (donor i) (10 : Fin 16) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 751 78 (mass (donor i)) (mass (next (donor i))) 47
    (mass (donor i)-(78-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 11) : (spec i).receiverStart = start 10 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 11) : next (donor i) ≠ 10 := by
  fin_cases i <;> decide +kernel

def catalogBankR10 (i : Fin 11) : CatalogBank roster next frameR10 (10 : Fin 16) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 10) (label_readback 10) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR10 : CatalogMiddle roster next frameR10 (10 : Fin 16) (Fin 34) (Fin 11) (Fin 45) where
  unit := unitBlockR10
  bank := catalogBankR10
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

private theorem maskPaint (i : Fin 11) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 10 := by
  fin_cases i <;> decide +kernel

def maskR10 (i : Fin 11) : CatalogMaskTrace (middleR10.bank i) coreWidth tailWidth ink where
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

private theorem mask_ordered_eval_check (i : Fin 11) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 45) (i : Fin 11) (h : middleR10.decode s = .inr i)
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
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R10


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R10
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot16_78_139_R10
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem unitTag (i : Fin 34) (j : Fin 31) :
    some (unitBlockR10.labels i j).val = (rawLabels (unitSeat i))[j.val]! := by
  have hj : j.val < (unitLabel i).length := Nat.lt_of_lt_of_eq j.isLt (unitOK i).length_eq.symm
  change some ((unitLabel i)[j.val]'hj)=_
  rw [← getElem!_pos (unitLabel i) j.val hj]
  have hall : ∀ q : Fin 31, some (unitLabel i)[q.val]! = (rawLabels (unitSeat i))[q.val]! := by
    fin_cases i <;> decide +kernel
  exact hall j

set_option maxHeartbeats 1500000 in
private theorem bankTag (i : Fin 11) (j : Fin 31) :
    ((catalogBankR10 i).tag j).map Fin.val = (rawLabels (bankSeat i))[j.val]! := by
  let D := catalogBankR10 i
  let u := D.order.symm j
  have horder : (D.order u).val=(receipt i)[bankCanonicalIndex u]! :=
    bankReceiptOrder_val D.ok (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i) u
  rw [show D.order u=j from Equiv.apply_symm_apply _ _] at horder
  have htag : Pilot16_78_139_R10.rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := tagCheck i u
  rw [← horder,bankCanonicalTag_eq D.ok] at htag
  change (bankRawLabel D.ok u).map Fin.val = _
  exact htag.symm

theorem middleTagValue (s : Fin 45) (j : Fin 31) :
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

theorem tagAgreeR10 (s : Fin 45) (j : Fin 31) : R10.rawTag s j = middleR10.tag s j :=
  rawBands.tag_eq_of_readback 10 rawLabels thirdLabels (by decide) rawChecks thirdLength
    middleR10.tag middleTagValue s j

#print axioms tagAgreeR10
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R10


namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R10
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split186

/-- A complete actual receiver for a new rectangular format using only
the ordered integer input and common generic proof modules. -/
theorem pilot1678139_receiver10 :
    Nonempty (PairedReceiptCertificate (b:=78) (c:=139) roster next
      (withSplitAddress roster coreWidth tailWidth ink) (10 : Fin 16)) := by
  refine catalog_receiver_from_receipt rawBands label_readback ink_readback
    noFixed (by decide) (fun o => massOverlap o (next o))
    (by decide +kernel) (by decide +kernel) thirdData thirdChecks rawLabels rawChecks
    middleR10 tagAgreeR10 maskR10 ?_
  intro s j i h k hk
  have hh := mask_forward_eval s i h k
  rw [← hk, Equiv.apply_symm_apply] at hh
  exact (mark_readback s j).trans hh

#print axioms pilot1678139_receiver10
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R10
