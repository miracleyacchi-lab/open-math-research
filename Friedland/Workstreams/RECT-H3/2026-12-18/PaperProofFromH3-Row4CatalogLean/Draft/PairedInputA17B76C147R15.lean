import PairedInputA17B76C147

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R15
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section

def rawLabels (i : Fin 53) : List (Option ℕ) :=
  match i.val with
  | 0 => [some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 570]
  | 1 => [some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 611,some 610,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 571]
  | 2 => [some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 612,some 610,some 611,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 572]
  | 3 => [some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,some 35,some 613,some 610,some 611,some 612,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 573]
  | 4 => [some 36,some 37,some 38,some 39,some 40,some 41,some 42,some 43,some 44,some 614,some 610,some 611,some 612,some 613,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 574]
  | 5 => [some 45,some 46,some 47,some 48,some 49,some 50,some 51,some 52,some 53,some 615,some 610,some 611,some 612,some 613,some 614,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 575]
  | 6 => [some 54,some 55,some 56,some 57,some 58,some 59,some 60,some 61,some 62,some 616,some 610,some 611,some 612,some 613,some 614,some 615,some 617,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 576]
  | 7 => [some 63,some 64,some 65,some 66,some 67,some 68,some 69,some 70,some 71,some 617,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 618,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 592]
  | 8 => [some 72,some 73,some 74,some 75,some 76,some 77,some 78,some 79,some 80,some 618,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 619,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 593]
  | 9 => [some 81,some 82,some 83,some 84,some 85,some 86,some 87,some 88,some 89,some 619,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 620,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 594]
  | 10 => [some 90,some 91,some 92,some 93,some 94,some 95,some 96,some 97,some 98,some 620,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 621,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 595]
  | 11 => [some 99,some 100,some 101,some 102,some 103,some 104,some 105,some 106,some 107,some 621,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 622,some 623,some 624,some 625,some 626,some 627,some 628,some 596]
  | 12 => [some 108,some 109,some 110,some 111,some 112,some 113,some 114,some 115,some 116,some 622,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 623,some 624,some 625,some 626,some 627,some 628,some 597]
  | 13 => [some 117,some 118,some 119,some 120,some 121,some 122,some 123,some 124,some 125,some 639,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 598]
  | 14 => [some 126,some 127,some 128,some 129,some 130,some 131,some 132,some 133,some 134,some 640,some 639,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 599]
  | 15 => [some 135,some 136,some 137,some 138,some 139,some 140,some 141,some 142,some 143,some 144,some 641,some 639,some 640,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 16 => [some 145,some 146,some 147,some 148,some 149,some 150,some 151,some 152,some 153,some 154,some 642,some 639,some 640,some 641,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 17 => [some 155,some 156,some 157,some 158,some 159,some 160,some 161,some 162,some 163,some 164,some 643,some 639,some 640,some 641,some 642,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 18 => [some 165,some 166,some 167,some 168,some 169,some 170,some 171,some 172,some 173,some 174,some 644,some 639,some 640,some 641,some 642,some 643,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 19 => [some 175,some 176,some 177,some 178,some 179,some 180,some 181,some 182,some 183,some 184,some 645,some 639,some 640,some 641,some 642,some 643,some 644,none,none,none,none,none,none,none,none,none,none,none,none]
  | 20 => [some 185,some 186,some 187,some 188,some 189,some 190,some 191,some 192,some 193,some 194,some 646,some 639,some 640,some 641,some 642,some 643,some 644,some 645,none,none,none,none,none,none,none,none,none,none,none]
  | 21 => [some 195,some 196,some 197,some 198,some 199,some 200,some 201,some 202,some 203,some 204,some 205,some 206,some 207,some 651,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,none,none,none,none,none,none,some 569]
  | 22 => [some 208,some 209,some 210,some 211,some 212,some 213,some 214,some 215,some 216,some 217,some 623,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 582,some 577,some 578,some 579,some 580]
  | 23 => [some 218,some 219,some 220,some 221,some 222,some 223,some 224,some 225,some 226,some 227,some 624,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 583,some 577,some 578,some 579,some 580]
  | 24 => [some 228,some 229,some 230,some 231,some 232,some 233,some 234,some 235,some 236,some 237,some 625,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 584,some 577,some 578,some 579,some 580]
  | 25 => [some 238,some 239,some 240,some 241,some 242,some 243,some 244,some 245,some 246,some 247,some 626,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 585,some 577,some 578,some 579,some 580]
  | 26 => [some 248,some 249,some 250,some 251,some 252,some 253,some 254,some 255,some 256,some 257,some 627,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 586,some 577,some 578,some 579,some 580]
  | 27 => [some 258,some 259,some 260,some 261,some 262,some 263,some 264,some 265,some 266,some 267,some 628,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 587,some 577,some 578,some 579,some 580]
  | 28 => [some 268,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 629,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 588,some 577,some 578,some 579,some 580]
  | 29 => [some 278,some 279,some 280,some 281,some 282,some 283,some 284,some 285,some 286,some 287,some 630,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 589,some 577,some 578,some 579,some 580]
  | 30 => [some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 295,some 296,some 297,some 631,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 590,some 577,some 578,some 579,some 580]
  | 31 => [some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 632,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 591,some 577,some 578,some 579,some 580]
  | 32 => [some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 321,some 633,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 563]
  | 33 => [some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 334,some 335,some 634,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 564]
  | 34 => [some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 347,some 348,some 349,some 635,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 565]
  | 35 => [some 350,some 351,some 352,some 353,some 354,some 355,some 356,some 357,some 358,some 359,some 360,some 361,some 362,some 363,some 636,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 566]
  | 36 => [some 364,some 365,some 366,some 367,some 368,some 369,some 370,some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 637,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 567]
  | 37 => [some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 385,some 386,some 387,some 388,some 389,some 390,some 391,some 638,some 610,some 611,some 612,some 613,some 614,some 615,some 616,some 617,some 618,some 619,some 620,some 621,some 622,some 568]
  | 38 => [some 392,some 393,some 394,some 395,some 396,some 397,some 398,some 399,some 400,some 401,some 402,some 403,some 404,some 405,some 652,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 651,some 577,some 578,some 579,some 580,some 581]
  | 39 => [some 406,some 407,some 408,some 409,some 410,some 411,some 412,some 413,some 414,some 415,some 416,some 417,some 418,some 419,some 653,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 651,some 578,some 577,some 579,some 580,some 581]
  | 40 => [some 420,some 421,some 422,some 423,some 424,some 425,some 426,some 427,some 428,some 429,some 430,some 431,some 432,some 433,some 654,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 651,some 579,some 577,some 578,some 580,some 581]
  | 41 => [some 434,some 435,some 436,some 437,some 438,some 439,some 440,some 441,some 442,some 443,some 444,some 445,some 446,some 447,some 655,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 651,some 580,some 577,some 578,some 579,some 581]
  | 42 => [some 448,some 449,some 450,some 451,some 452,some 453,some 454,some 455,some 456,some 457,some 458,some 459,some 460,some 461,some 656,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 651,some 581,some 577,some 578,some 579,some 580]
  | 43 => [some 462,some 463,some 464,some 465,some 466,some 467,some 468,some 469,some 470,some 647,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 606,some 600,some 601,some 602,some 603,some 604,some 605,none,none,none,none]
  | 44 => [some 471,some 472,some 473,some 474,some 475,some 476,some 477,some 478,some 479,some 648,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 607,some 600,some 601,some 602,some 603,some 604,some 605,some 606,none,none,none]
  | 45 => [some 480,some 481,some 482,some 483,some 484,some 485,some 486,some 487,some 488,some 489,some 490,some 649,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 608,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607]
  | 46 => [some 491,some 492,some 493,some 494,some 495,some 496,some 497,some 498,some 499,some 500,some 501,some 650,some 639,some 640,some 641,some 642,some 643,some 644,some 645,some 646,some 609,some 600,some 601,some 602,some 603,some 604,some 605,some 606,some 607]
  | 47 => [some 502,some 503,some 504,some 505,some 506,some 507,some 508,some 509,some 510,some 511,some 512,some 513,some 514,some 515,some 516,some 517,some 518,some 519,some 600,none,none,none,none,none,none,none,none,none,none]
  | 48 => [some 520,some 521,some 522,some 523,some 524,some 525,some 526,some 527,some 528,some 529,some 530,some 531,some 532,some 533,some 534,some 535,some 536,some 537,some 601,some 600,none,none,none,none,none,none,none,none,none]
  | 49 => [some 538,some 539,some 540,some 541,some 542,some 543,some 544,some 545,some 546,some 547,some 548,some 549,some 550,some 551,some 552,some 553,some 554,some 555,some 602,some 600,some 601,none,none,none,none,none,none,none,none]
  | 50 => [some 556,some 557,some 558,some 559,some 560,some 561,some 562,some 751,some 752,some 753,some 754,some 755,some 756,some 757,some 758,some 759,some 760,some 761,some 603,some 600,some 601,some 602,none,none,none,none,none,none,none]
  | 51 => [some 762,some 763,some 764,some 765,some 766,some 767,some 768,some 769,some 770,some 771,some 772,some 773,some 774,some 775,some 776,some 777,some 778,some 779,some 604,some 600,some 601,some 602,some 603,none,none,none,none,none,none]
  | 52 => [some 780,some 781,some 782,some 783,some 784,some 785,some 786,some 787,some 788,some 789,some 790,some 791,some 792,some 793,some 794,some 795,some 796,some 797,some 605,some 600,some 601,some 602,some 603,some 604,none,none,none,none,none]
  | _ => []

def thirdLabels (i : Fin 53) : List ℕ :=
  match i.val with
  | 0 => [0,1,2,3,4,5,6,7,8,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610,570]
  | 1 => [9,10,11,12,13,14,15,16,17,611,611,611,611,611,611,611,611,611,611,611,611,611,611,611,611,611,611,611,571]
  | 2 => [18,19,20,21,22,23,24,25,26,612,612,612,612,612,612,612,612,612,612,612,612,612,612,612,612,612,612,612,572]
  | 3 => [27,28,29,30,31,32,33,34,35,613,613,613,613,613,613,613,613,613,613,613,613,613,613,613,613,613,613,613,573]
  | 4 => [36,37,38,39,40,41,42,43,44,614,614,614,614,614,614,614,614,614,614,614,614,614,614,614,614,614,614,614,574]
  | 5 => [45,46,47,48,49,50,51,52,53,615,615,615,615,615,615,615,615,615,615,615,615,615,615,615,615,615,615,615,575]
  | 6 => [54,55,56,57,58,59,60,61,62,616,616,616,616,616,616,616,616,616,616,616,616,616,616,616,616,616,616,616,576]
  | 7 => [63,64,65,66,67,68,69,70,71,617,617,617,617,617,617,617,617,617,617,617,617,617,617,617,617,617,617,617,592]
  | 8 => [72,73,74,75,76,77,78,79,80,618,618,618,618,618,618,618,618,618,618,618,618,618,618,618,618,618,618,618,593]
  | 9 => [81,82,83,84,85,86,87,88,89,619,619,619,619,619,619,619,619,619,619,619,619,619,619,619,619,619,619,619,594]
  | 10 => [90,91,92,93,94,95,96,97,98,620,620,620,620,620,620,620,620,620,620,620,620,620,620,620,620,620,620,620,595]
  | 11 => [99,100,101,102,103,104,105,106,107,621,621,621,621,621,621,621,621,621,621,621,621,621,621,621,621,621,621,621,596]
  | 12 => [108,109,110,111,112,113,114,115,116,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622,597]
  | 13 => [117,118,119,120,121,122,123,124,125,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,639,598]
  | 14 => [126,127,128,129,130,131,132,133,134,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,640,599]
  | 15 => [135,136,137,138,139,140,141,142,143,144,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641,641]
  | 16 => [145,146,147,148,149,150,151,152,153,154,642,642,642,642,642,642,642,642,642,642,642,642,642,642,642,642,642,642,642]
  | 17 => [155,156,157,158,159,160,161,162,163,164,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643,643]
  | 18 => [165,166,167,168,169,170,171,172,173,174,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644,644]
  | 19 => [175,176,177,178,179,180,181,182,183,184,645,645,645,645,645,645,645,645,645,645,645,645,645,645,645,645,645,645,645]
  | 20 => [185,186,187,188,189,190,191,192,193,194,646,646,646,646,646,646,646,646,646,646,646,646,646,646,646,646,646,646,646]
  | 21 => [195,196,197,198,199,200,201,202,203,204,205,206,207,651,651,651,651,651,651,651,651,651,651,651,651,651,651,651,569]
  | 22 => [208,209,210,211,212,213,214,215,216,217,623,623,623,623,623,623,623,623,623,623,623,623,623,623,582,582,582,582,582]
  | 23 => [218,219,220,221,222,223,224,225,226,227,624,624,624,624,624,624,624,624,624,624,624,624,624,624,583,583,583,583,583]
  | 24 => [228,229,230,231,232,233,234,235,236,237,625,625,625,625,625,625,625,625,625,625,625,625,625,625,584,584,584,584,584]
  | 25 => [238,239,240,241,242,243,244,245,246,247,626,626,626,626,626,626,626,626,626,626,626,626,626,626,585,585,585,585,585]
  | 26 => [248,249,250,251,252,253,254,255,256,257,627,627,627,627,627,627,627,627,627,627,627,627,627,627,586,586,586,586,586]
  | 27 => [258,259,260,261,262,263,264,265,266,267,628,628,628,628,628,628,628,628,628,628,628,628,628,628,587,587,587,587,587]
  | 28 => [268,269,270,271,272,273,274,275,276,277,629,629,629,629,629,629,629,629,629,629,629,629,629,629,588,588,588,588,588]
  | 29 => [278,279,280,281,282,283,284,285,286,287,630,630,630,630,630,630,630,630,630,630,630,630,630,630,589,589,589,589,589]
  | 30 => [288,289,290,291,292,293,294,295,296,297,631,631,631,631,631,631,631,631,631,631,631,631,631,631,590,590,590,590,590]
  | 31 => [298,299,300,301,302,303,304,305,306,307,632,632,632,632,632,632,632,632,632,632,632,632,632,632,591,591,591,591,591]
  | 32 => [308,309,310,311,312,313,314,315,316,317,318,319,320,321,633,633,633,633,633,633,633,633,633,633,633,633,633,633,563]
  | 33 => [322,323,324,325,326,327,328,329,330,331,332,333,334,335,634,634,634,634,634,634,634,634,634,634,634,634,634,634,564]
  | 34 => [336,337,338,339,340,341,342,343,344,345,346,347,348,349,635,635,635,635,635,635,635,635,635,635,635,635,635,635,565]
  | 35 => [350,351,352,353,354,355,356,357,358,359,360,361,362,363,636,636,636,636,636,636,636,636,636,636,636,636,636,636,566]
  | 36 => [364,365,366,367,368,369,370,371,372,373,374,375,376,377,637,637,637,637,637,637,637,637,637,637,637,637,637,637,567]
  | 37 => [378,379,380,381,382,383,384,385,386,387,388,389,390,391,638,638,638,638,638,638,638,638,638,638,638,638,638,638,568]
  | 38 => [392,393,394,395,396,397,398,399,400,401,402,403,404,405,652,652,652,652,652,652,652,652,652,652,577,577,577,577,577]
  | 39 => [406,407,408,409,410,411,412,413,414,415,416,417,418,419,653,653,653,653,653,653,653,653,653,653,578,578,578,578,578]
  | 40 => [420,421,422,423,424,425,426,427,428,429,430,431,432,433,654,654,654,654,654,654,654,654,654,654,579,579,579,579,579]
  | 41 => [434,435,436,437,438,439,440,441,442,443,444,445,446,447,655,655,655,655,655,655,655,655,655,655,580,580,580,580,580]
  | 42 => [448,449,450,451,452,453,454,455,456,457,458,459,460,461,656,656,656,656,656,656,656,656,656,656,581,581,581,581,581]
  | 43 => [462,463,464,465,466,467,468,469,470,647,647,647,647,647,647,647,647,647,606,606,606,606,606,606,606,606,606,606,606]
  | 44 => [471,472,473,474,475,476,477,478,479,648,648,648,648,648,648,648,648,648,607,607,607,607,607,607,607,607,607,607,607]
  | 45 => [480,481,482,483,484,485,486,487,488,489,490,649,649,649,649,649,649,649,649,649,608,608,608,608,608,608,608,608,608]
  | 46 => [491,492,493,494,495,496,497,498,499,500,501,650,650,650,650,650,650,650,650,650,609,609,609,609,609,609,609,609,609]
  | 47 => [502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,600,600,600,600,600,600,600,600,600,600,600]
  | 48 => [520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,601,601,601,601,601,601,601,601,601,601,601]
  | 49 => [538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,602,602,602,602,602,602,602,602,602,602,602]
  | 50 => [556,557,558,559,560,561,562,751,752,753,754,755,756,757,758,759,760,761,603,603,603,603,603,603,603,603,603,603,603]
  | 51 => [762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,604,604,604,604,604,604,604,604,604,604,604]
  | 52 => [780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,605,605,605,605,605,605,605,605,605,605,605]
  | _ => []
def rawSlot (x : ℕ) : ℕ :=
  (#[1257589881178513066587848704,3772769642365175182314184769,6287944608569314036673163459,8783479326358174330336334149,10060719049430387607513887175,12575898811769689752870359624,15091078499187389972267967114,17605951307723601464154702604,18863848217681985071509726094,21379027978868361314212840463,23874557900503762444466066513,25151797623575694245593167059,26409387504754779197847979284,28924567267094076875347682710,31439440000690390567806137815,32697336910648769777097872985,35212516598048174123009291930,36470106554185171272127858460,38985286316524468950718343070,40242876197721568301482375135,41500466078900367310903973920,44015338812478380662019729570,45273235647478566198379952355,46530825603597263007246338340,47788415484794357890153863525,49046005365973161366341183910,50303595247151960376853035495,51561185128330759386274634280,54076057861908772737390389930,55333954771867156344728369899,57849134533053532587431484269,59106724415403553441711844270,60364314296582347984367188975,61621904177742851120302328880,62879493983981752330278607985,6267987662155768362449448114,38965324572397074092596033926,55317063315517164898019217927,27470167064747114374197676973,16819952758514160263160763927,51541222215305660370163925966,42,0,0,0,0,61897001964269013744956211200,64137083940100449139144993970,65394673746339350349121273075,15965496538402721799294260] : Array ℕ)[x/16]! / 64^(x%16) % 64
def thirdData : ThirdReceipt 147 mass next (15 : Fin 17) :=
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
      (pivotBlock T ((markRows (b:=147) (thirdHead roster next noFixed 15)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed 15))).map (eval q))=axis i :=
  thirdData.specialize thirdChecks roster label_readback noFixed T (by decide)

#print axioms third
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R15
