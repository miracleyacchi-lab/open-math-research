import PairedInputA17B71C128

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 44) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 84,some 85,some 86,some 87,some 88,some 89,some 90,some 91,some 92,some 93,some 94,some 95,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 650,some 651]
  | 1 => [some 96,some 97,some 98,some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 680,some 679,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 651,some 650]
  | 2 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 117,some 118,some 119,some 681,some 679,some 680,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 652,some 650]
  | 3 => [some 120,some 121,some 122,some 123,some 124,some 125,some 126,some 127,some 128,some 129,some 130,some 131,some 682,some 679,some 680,some 681,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 653,some 650]
  | 4 => [some 132,some 133,some 134,some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 683,some 679,some 680,some 681,some 682,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 654,some 650]
  | 5 => [some 144,some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 155,some 684,some 679,some 680,some 681,some 682,some 683,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 655,some 650]
  | 6 => [some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 165,some 166,some 167,some 685,some 679,some 680,some 681,some 682,some 683,some 684,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 656,some 650]
  | 7 => [some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 175,some 176,some 177,some 178,some 179,some 686,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 687,some 688,some 689,some 690,some 691,some 692,some 693,some 657,some 650]
  | 8 => [some 180,some 181,some 182,some 183,some 184,some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 687,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 688,some 689,some 690,some 691,some 692,some 693,some 658,some 650]
  | 9 => [some 192,some 193,some 194,some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 688,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 689,some 690,some 691,some 692,some 693,some 659,some 650]
  | 10 => [some 204,some 205,some 206,some 207,some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 689,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 690,some 691,some 692,some 693,some 660,some 650]
  | 11 => [some 216,some 217,some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 690,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 691,some 692,some 693,some 661,some 650]
  | 12 => [some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 238,some 239,some 691,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 692,some 693,some 662,some 650]
  | 13 => [some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 248,some 249,some 250,some 251,some 692,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 693,some 663,some 650]
  | 14 => [some 252,some 253,some 254,some 255,some 256,some 257,some 258,some 259,some 260,some 261,some 262,some 263,some 693,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 664,some 650]
  | 15 => [some 264,some 265,some 266,some 267,some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 694,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 637]
  | 16 => [some 277,some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 695,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 638]
  | 17 => [some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 696,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 639]
  | 18 => [some 303,some 304,some 305,some 306,some 307,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 697,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 640]
  | 19 => [some 316,some 317,some 318,some 319,some 320,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 698,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 641]
  | 20 => [some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 699,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 642]
  | 21 => [some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 350,some 351,some 352,some 353,some 354,some 700,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 643]
  | 22 => [some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 364,some 365,some 366,some 367,some 701,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 644]
  | 23 => [some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 378,some 379,some 380,some 702,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 645]
  | 24 => [some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 392,some 393,some 703,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 646]
  | 25 => [some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 406,some 704,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 647]
  | 26 => [some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 705,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 648]
  | 27 => [some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 706,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 649]
  | 28 => [some 433,some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 707,some 679,some 680,some 681,some 682,some 683,some 684,some 685,some 686,some 687,some 688,some 689,some 690,some 691,some 692,some 665]
  | 29 => [some 446,some 447,some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 708,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 666]
  | 30 => [some 459,some 460,some 461,some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 471,some 709,some 708,none,none,none,none,none,none,none,none,none,none,none,none,none,some 667]
  | 31 => [some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 480,some 481,some 482,some 483,some 484,some 710,some 708,some 709,none,none,none,none,none,none,none,none,none,none,none,none,some 668]
  | 32 => [some 485,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 711,some 708,some 709,some 710,none,none,none,none,none,none,none,none,none,none,none,some 669]
  | 33 => [some 498,some 499,some 500,some 501,some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 712,some 708,some 709,some 710,some 711,none,none,none,none,none,none,none,none,none,none,some 670]
  | 34 => [some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 520,some 521,some 522,some 523,some 524,some 713,some 708,some 709,some 710,some 711,some 712,none,none,none,none,none,none,none,none,none]
  | 35 => [some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 538,some 714,some 708,some 709,some 710,some 711,some 712,some 713,none,none,none,none,none,none,none,none]
  | 36 => [some 719,some 708,some 709,some 710,some 711,some 712,some 713,some 714,none,none,none,some 678,some 671,some 672,some 673,some 674,some 675,some 676,some 677,none,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547]
  | 37 => [some 721,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 719,none,some 677,some 671,some 672,some 673,some 674,some 675,some 676,none,none,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 556,some 557]
  | 38 => [some 558,some 559,some 560,some 561,some 562,some 563,some 564,some 565,some 566,some 567,some 568,some 720,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 719,some 676,some 671,some 672,some 673,some 674,some 675,none,none,none]
  | 39 => [some 569,some 570,some 571,some 572,some 573,some 574,some 575,some 576,some 577,some 578,some 579,some 580,some 715,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 672,some 671,none,none,none,none,none,none,none]
  | 40 => [some 581,some 582,some 583,some 584,some 585,some 586,some 587,some 588,some 589,some 590,some 591,some 592,some 716,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 673,some 671,some 672,none,none,none,none,none,none]
  | 41 => [some 593,some 594,some 595,some 596,some 597,some 598,some 599,some 600,some 601,some 602,some 603,some 604,some 717,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 674,some 671,some 672,some 673,none,none,none,none,none]
  | 42 => [some 605,some 606,some 607,some 608,some 609,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 718,some 708,some 709,some 710,some 711,some 712,some 713,some 714,some 675,some 671,some 672,some 673,some 674,none,none,none,none]
  | 43 => [some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 629,some 630,some 631,some 632,some 633,some 634,some 635,some 636,some 671,none,none,none,none,none,none,none,none]
  | _ => []

def thirdLabels (i : Fin 44) : List ℕ :=
  match i.val with
  | 0 => [84,85,86,87,88,89,90,91,92,93,94,95,679,679,679,679,679,679,679,679,679,679,679,679,679,679,679,650,650]
  | 1 => [96,97,98,99,100,101,102,103,104,105,106,107,680,680,680,680,680,680,680,680,680,680,680,680,680,680,680,651,651]
  | 2 => [108,109,110,111,112,113,114,115,116,117,118,119,681,681,681,681,681,681,681,681,681,681,681,681,681,681,681,652,652]
  | 3 => [120,121,122,123,124,125,126,127,128,129,130,131,682,682,682,682,682,682,682,682,682,682,682,682,682,682,682,653,653]
  | 4 => [132,133,134,135,136,137,138,139,140,141,142,143,683,683,683,683,683,683,683,683,683,683,683,683,683,683,683,654,654]
  | 5 => [144,145,146,147,148,149,150,151,152,153,154,155,684,684,684,684,684,684,684,684,684,684,684,684,684,684,684,655,655]
  | 6 => [156,157,158,159,160,161,162,163,164,165,166,167,685,685,685,685,685,685,685,685,685,685,685,685,685,685,685,656,656]
  | 7 => [168,169,170,171,172,173,174,175,176,177,178,179,686,686,686,686,686,686,686,686,686,686,686,686,686,686,686,657,657]
  | 8 => [180,181,182,183,184,185,186,187,188,189,190,191,687,687,687,687,687,687,687,687,687,687,687,687,687,687,687,658,658]
  | 9 => [192,193,194,195,196,197,198,199,200,201,202,203,688,688,688,688,688,688,688,688,688,688,688,688,688,688,688,659,659]
  | 10 => [204,205,206,207,208,209,210,211,212,213,214,215,689,689,689,689,689,689,689,689,689,689,689,689,689,689,689,660,660]
  | 11 => [216,217,218,219,220,221,222,223,224,225,226,227,690,690,690,690,690,690,690,690,690,690,690,690,690,690,690,661,661]
  | 12 => [228,229,230,231,232,233,234,235,236,237,238,239,691,691,691,691,691,691,691,691,691,691,691,691,691,691,691,662,662]
  | 13 => [240,241,242,243,244,245,246,247,248,249,250,251,692,692,692,692,692,692,692,692,692,692,692,692,692,692,692,663,663]
  | 14 => [252,253,254,255,256,257,258,259,260,261,262,263,693,693,693,693,693,693,693,693,693,693,693,693,693,693,693,664,664]
  | 15 => [264,265,266,267,268,269,270,271,272,273,274,275,276,694,694,694,694,694,694,694,694,694,694,694,694,694,694,694,637]
  | 16 => [277,278,279,280,281,282,283,284,285,286,287,288,289,695,695,695,695,695,695,695,695,695,695,695,695,695,695,695,638]
  | 17 => [290,291,292,293,294,295,296,297,298,299,300,301,302,696,696,696,696,696,696,696,696,696,696,696,696,696,696,696,639]
  | 18 => [303,304,305,306,307,308,309,310,311,312,313,314,315,697,697,697,697,697,697,697,697,697,697,697,697,697,697,697,640]
  | 19 => [316,317,318,319,320,321,322,323,324,325,326,327,328,698,698,698,698,698,698,698,698,698,698,698,698,698,698,698,641]
  | 20 => [329,330,331,332,333,334,335,336,337,338,339,340,341,699,699,699,699,699,699,699,699,699,699,699,699,699,699,699,642]
  | 21 => [342,343,344,345,346,347,348,349,350,351,352,353,354,700,700,700,700,700,700,700,700,700,700,700,700,700,700,700,643]
  | 22 => [355,356,357,358,359,360,361,362,363,364,365,366,367,701,701,701,701,701,701,701,701,701,701,701,701,701,701,701,644]
  | 23 => [368,369,370,371,372,373,374,375,376,377,378,379,380,702,702,702,702,702,702,702,702,702,702,702,702,702,702,702,645]
  | 24 => [381,382,383,384,385,386,387,388,389,390,391,392,393,703,703,703,703,703,703,703,703,703,703,703,703,703,703,703,646]
  | 25 => [394,395,396,397,398,399,400,401,402,403,404,405,406,704,704,704,704,704,704,704,704,704,704,704,704,704,704,704,647]
  | 26 => [407,408,409,410,411,412,413,414,415,416,417,418,419,705,705,705,705,705,705,705,705,705,705,705,705,705,705,705,648]
  | 27 => [420,421,422,423,424,425,426,427,428,429,430,431,432,706,706,706,706,706,706,706,706,706,706,706,706,706,706,706,649]
  | 28 => [433,434,435,436,437,438,439,440,441,442,443,444,445,707,707,707,707,707,707,707,707,707,707,707,707,707,707,707,665]
  | 29 => [446,447,448,449,450,451,452,453,454,455,456,457,458,708,708,708,708,708,708,708,708,708,708,708,708,708,708,708,666]
  | 30 => [459,460,461,462,463,464,465,466,467,468,469,470,471,709,709,709,709,709,709,709,709,709,709,709,709,709,709,709,667]
  | 31 => [472,473,474,475,476,477,478,479,480,481,482,483,484,710,710,710,710,710,710,710,710,710,710,710,710,710,710,710,668]
  | 32 => [485,486,487,488,489,490,491,492,493,494,495,496,497,711,711,711,711,711,711,711,711,711,711,711,711,711,711,711,669]
  | 33 => [498,499,500,501,502,503,504,505,506,507,508,509,510,712,712,712,712,712,712,712,712,712,712,712,712,712,712,712,670]
  | 34 => [511,512,513,514,515,516,517,518,519,520,521,522,523,524,713,713,713,713,713,713,713,713,713,713,713,713,713,713,713]
  | 35 => [525,526,527,528,529,530,531,532,533,534,535,536,537,538,714,714,714,714,714,714,714,714,714,714,714,714,714,714,714]
  | 36 => [719,719,719,719,719,719,719,719,719,719,719,678,678,678,678,678,678,678,678,678,539,540,541,542,543,544,545,546,547]
  | 37 => [721,721,721,721,721,721,721,721,721,721,677,677,677,677,677,677,677,677,677,548,549,550,551,552,553,554,555,556,557]
  | 38 => [558,559,560,561,562,563,564,565,566,567,568,720,720,720,720,720,720,720,720,720,676,676,676,676,676,676,676,676,676]
  | 39 => [569,570,571,572,573,574,575,576,577,578,579,580,715,715,715,715,715,715,715,715,672,672,672,672,672,672,672,672,672]
  | 40 => [581,582,583,584,585,586,587,588,589,590,591,592,716,716,716,716,716,716,716,716,673,673,673,673,673,673,673,673,673]
  | 41 => [593,594,595,596,597,598,599,600,601,602,603,604,717,717,717,717,717,717,717,717,674,674,674,674,674,674,674,674,674]
  | 42 => [605,606,607,608,609,610,611,612,613,614,615,616,718,718,718,718,718,718,718,718,675,675,675,675,675,675,675,675,675]
  | 43 => [617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,671,671,671,671,671,671,671,671,671]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[0,0,0,0,0,0,2515179687399399878054645825,3772769643536392560407224450,5030359524715196037685063875,7545539212114595915739976005,8803129168251588598092554630,10060719049430392075370394055,12575898736829791953425306185,13833488692966784635777884810,15091078574145588113055724235,17606258261544987991110636365,18863848217681980673463214990,20121438098860784150724277199,22616968019324963435061777424,23894207667438983038217299090,25151797623575694245593167059,26409387504754779196757198100,27666977385933578207269311829,30182152350966495215678748119,31439747029451674894190347800,32697336910648774175144384089,33954926791827573254375712410,36469799525405586605491734299,37727696434192748436690163549,38985286316542764824204535710,40242876197721568301465597919,42738406118185747585803098144,44015641043933284319313406114,45273235721265542493218158819,47788108456014777690283460900,49046005365972875424598485414,50303595247151960376836258279,52818770212184877385262733928,54076364890688071462283815594,21359205434457648050044058347,6267987662260709382337938642,53879554569498176315210367430,10040757305284699438195579431,30162195404145481003740213897,45390822868031334720602224281,2406] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 128 mass next (1 : Fin 17) :=
  ⟨thirdLabels,rawSlot⟩
set_option maxHeartbeats 5000000 in
theorem thirdChecks (i : Fin 44) : thirdData.check start 722 29 i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel
def mark (i : Fin 44) (j : Fin 29) : Fin 722 := thirdData.mark thirdChecks i j
theorem mark_readback (i : Fin 44) (j : Fin 29) :
    (mark i j).val=(thirdLabels i)[j.val]! := thirdData.mark_readback thirdChecks i j
theorem thirdLength (i : Fin 44) : (thirdLabels i).length=29 := (thirdChecks i).1

theorem third (T : Fin 84 ⊕ Fin 44 ≃ Fin 128) :
    ∃ q : RawVar 722 128 → ℂ,
      (pivotBlock T ((markRows (b:=128) (thirdHead roster next noFixed 1)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 1))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1
