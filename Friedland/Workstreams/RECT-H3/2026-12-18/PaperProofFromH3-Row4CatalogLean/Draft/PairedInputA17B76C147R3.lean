import PairedInputA17B76C147

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R3
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 195,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 10]
  | 1 => [some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 47,some 46,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 11]
  | 2 => [some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 48,some 46,some 47,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 12]
  | 3 => [some 214,some 215,some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 49,some 46,some 47,some 48,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 13]
  | 4 => [some 223,some 224,some 225,some 226,some 227,some 228,some 229,some 230,some 231,some 50,some 46,some 47,some 48,some 49,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 14]
  | 5 => [some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 240,some 51,some 46,some 47,some 48,some 49,some 50,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 15]
  | 6 => [some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 52,some 46,some 47,some 48,some 49,some 50,some 51,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 16]
  | 7 => [some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 53,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 17]
  | 8 => [some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 54,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 18]
  | 9 => [some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 55,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 19]
  | 10 => [some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 56,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 20]
  | 11 => [some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 57,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 58,some 59,some 60,some 61,some 62,some 63,some 64,some 21]
  | 12 => [some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 58,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 59,some 60,some 61,some 62,some 63,some 64,some 22]
  | 13 => [some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 59,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 60,some 61,some 62,some 63,some 64,some 23]
  | 14 => [some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 60,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 61,some 62,some 63,some 64,some 24]
  | 15 => [some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 61,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 62,some 63,some 64,some 25]
  | 16 => [some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 62,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 63,some 64,some 26]
  | 17 => [some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 63,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 64,some 27]
  | 18 => [some 349,some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 64,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 28]
  | 19 => [some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 65,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 29]
  | 20 => [some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 66,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 30]
  | 21 => [some 376,some 377,some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 67,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 31]
  | 22 => [some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 68,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 32]
  | 23 => [some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 69,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 33]
  | 24 => [some 403,some 404,some 405,some 406,some 407,some 408,some 409,some 410,some 411,some 70,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 34]
  | 25 => [some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 420,some 71,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 35]
  | 26 => [some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 72,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 36]
  | 27 => [some 430,some 431,some 432,some 433,some 434,some 435,some 436,some 437,some 438,some 73,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 37]
  | 28 => [some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 74,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 63,some 38]
  | 29 => [some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 75,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 39]
  | 30 => [some 457,some 458,some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 76,some 75,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 40]
  | 31 => [some 466,some 467,some 468,some 469,some 470,some 471,some 472,some 473,some 474,some 77,some 75,some 76,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 41]
  | 32 => [some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 78,some 75,some 76,some 77,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 42]
  | 33 => [some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 79,some 75,some 76,some 77,some 78,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 43]
  | 34 => [some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 80,some 75,some 76,some 77,some 78,some 79,none,none,none,none,none,none,none,none,none,none,none,none,none,some 44]
  | 35 => [some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 81,some 75,some 76,some 77,some 78,some 79,some 80,none,none,none,none,none,none,none,none,none,none,none,none,some 45]
  | 36 => [some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 82,some 75,some 76,some 77,some 78,some 79,some 80,some 81,none,none,none,none,none,none,none,none,none,none,none]
  | 37 => [some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 83,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,none,none,none,none,none,none,none,none,none,none]
  | 38 => [some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 539,some 540,some 84,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,none,none,none,none,none,none,none,none,none]
  | 39 => [some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 85,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,none,none,none,none,none,none,none,none]
  | 40 => [some 551,some 552,some 553,some 554,some 555,some 556,some 557,some 558,some 559,some 560,some 86,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,none,none,none,none,none,none,none]
  | 41 => [some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 569,some 570,some 87,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,none,none,none,none,none,none]
  | 42 => [some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 88,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,none,none,none,none,none]
  | 43 => [some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 91,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,none,none,some 9]
  | 44 => [some 592,some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 92,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 91,some 8]
  | 45 => [some 604,some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 89,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 6]
  | 46 => [some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 90,some 75,some 76,some 77,some 78,some 79,some 80,some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 7]
  | 47 => [some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 637,some 638,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 647,some 648,some 649,some 650,some 651,some 652,some 653,some 654,some 655,some 656,some 657,some 0]
  | 48 => [some 658,some 659,some 660,some 661,some 662,some 663,some 664,some 665,some 666,some 667,some 668,some 669,some 670,some 671,some 672,some 673,some 674,some 675,some 676,some 677,some 678,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 1]
  | 49 => [some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 694,some 695,some 696,some 697,some 698,some 699,some 700,some 701,some 702,some 703,some 704,some 705,some 706,some 707,some 708,some 709,some 710,some 711,some 712,some 713,some 2]
  | 50 => [some 714,some 715,some 716,some 717,some 718,some 719,some 720,some 721,some 722,some 723,some 724,some 725,some 726,some 727,some 728,some 729,some 730,some 731,some 732,some 733,some 734,some 735,some 736,some 737,some 738,some 739,some 740,some 741,some 3]
  | 51 => [some 742,some 743,some 744,some 745,some 746,some 747,some 748,some 749,some 750,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 4]
  | 52 => [some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 5]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [187,188,189,190,191,192,193,194,195,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,10]
  | 1 => [196,197,198,199,200,201,202,203,204,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,11]
  | 2 => [205,206,207,208,209,210,211,212,213,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,12]
  | 3 => [214,215,216,217,218,219,220,221,222,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,13]
  | 4 => [223,224,225,226,227,228,229,230,231,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,14]
  | 5 => [232,233,234,235,236,237,238,239,240,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,15]
  | 6 => [241,242,243,244,245,246,247,248,249,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,16]
  | 7 => [250,251,252,253,254,255,256,257,258,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,17]
  | 8 => [259,260,261,262,263,264,265,266,267,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,18]
  | 9 => [268,269,270,271,272,273,274,275,276,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,19]
  | 10 => [277,278,279,280,281,282,283,284,285,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,20]
  | 11 => [286,287,288,289,290,291,292,293,294,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,21]
  | 12 => [295,296,297,298,299,300,301,302,303,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,22]
  | 13 => [304,305,306,307,308,309,310,311,312,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,23]
  | 14 => [313,314,315,316,317,318,319,320,321,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,24]
  | 15 => [322,323,324,325,326,327,328,329,330,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,25]
  | 16 => [331,332,333,334,335,336,337,338,339,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,26]
  | 17 => [340,341,342,343,344,345,346,347,348,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,27]
  | 18 => [349,350,351,352,353,354,355,356,357,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,28]
  | 19 => [358,359,360,361,362,363,364,365,366,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,29]
  | 20 => [367,368,369,370,371,372,373,374,375,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,30]
  | 21 => [376,377,378,379,380,381,382,383,384,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,31]
  | 22 => [385,386,387,388,389,390,391,392,393,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,32]
  | 23 => [394,395,396,397,398,399,400,401,402,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,33]
  | 24 => [403,404,405,406,407,408,409,410,411,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,34]
  | 25 => [412,413,414,415,416,417,418,419,420,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,35]
  | 26 => [421,422,423,424,425,426,427,428,429,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,36]
  | 27 => [430,431,432,433,434,435,436,437,438,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,37]
  | 28 => [439,440,441,442,443,444,445,446,447,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,38]
  | 29 => [448,449,450,451,452,453,454,455,456,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,39]
  | 30 => [457,458,459,460,461,462,463,464,465,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,40]
  | 31 => [466,467,468,469,470,471,472,473,474,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,41]
  | 32 => [475,476,477,478,479,480,481,482,483,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,42]
  | 33 => [484,485,486,487,488,489,490,491,492,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,43]
  | 34 => [493,494,495,496,497,498,499,500,501,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,44]
  | 35 => [502,503,504,505,506,507,508,509,510,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,45]
  | 36 => [511,512,513,514,515,516,517,518,519,520,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82]
  | 37 => [521,522,523,524,525,526,527,528,529,530,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83]
  | 38 => [531,532,533,534,535,536,537,538,539,540,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84]
  | 39 => [541,542,543,544,545,546,547,548,549,550,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85]
  | 40 => [551,552,553,554,555,556,557,558,559,560,86,86,86,86,86,86,86,86,86,86,86,86,86,86,86,86,86,86,86]
  | 41 => [561,562,563,564,565,566,567,568,569,570,87,87,87,87,87,87,87,87,87,87,87,87,87,87,87,87,87,87,87]
  | 42 => [571,572,573,574,575,576,577,578,579,580,88,88,88,88,88,88,88,88,88,88,88,88,88,88,88,88,88,88,88]
  | 43 => [581,582,583,584,585,586,587,588,589,590,591,91,91,91,91,91,91,91,91,91,91,91,91,91,91,91,91,91,9]
  | 44 => [592,593,594,595,596,597,598,599,600,601,602,603,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,8]
  | 45 => [604,605,606,607,608,609,610,611,612,613,614,615,616,89,89,89,89,89,89,89,89,89,89,89,89,89,89,89,6]
  | 46 => [617,618,619,620,621,622,623,624,625,626,627,628,629,90,90,90,90,90,90,90,90,90,90,90,90,90,90,90,7]
  | 47 => [630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,0]
  | 48 => [658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,1]
  | 49 => [686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,2]
  | 50 => [714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,3]
  | 51 => [742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,4]
  | 52 => [770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,5]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[6267987662554100141788961839,26389425760609083975476216262,1248681173098151825218307542,21359066235893887937790886082,41480504334754672088532206802,211010822269147505117410,0,0,0,0,0,0,2515174965032917008409165824,5010709682821777302072336514,6287949405893990579249889540,8803129168233292724606361989,11318308855650992944003969479,13833181664187204435890704969,15091078574145588043245728459,17606258336502900189065171789,20121438097689562304791507854,22636613063893701159150486544,25132147781682561452813657234,26409387504754774729991210260,28924567267094076875347682709,31439746954511777094745290199,33954619763047988586632025689,35212516673006372193987049179,37727696435363684339806492509,40242876196550346455532828574,42758051162754485309891807264,45253585880543345603554977954,46530825603615277405755820324,49046000568648480356998732133,50303595247151960307043039719,52818775008338336549746154088,54076364890688357405100255914,56591544578087757283171945260,57849134534224468490547813229,59106724415403553441711844270,59106724415403553442802629615,60364314296582352452223962095,61621597148981566793918385200,61621904177761151461645294705,62879494058921650129723661425,62879494058939950471066627250,64137083940118749479397174450,64137083940118749480487959795,65394673821297548489909292275,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (3 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 3)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 3))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R3
