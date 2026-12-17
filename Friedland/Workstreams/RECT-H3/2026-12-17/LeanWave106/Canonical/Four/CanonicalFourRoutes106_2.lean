import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part2 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part3 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part4 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part3) (Route.bc part3))
private theorem part5 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part6 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part5) (Route.bc part5)))
private theorem part7 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part5) (Route.bc part6))
private theorem part8 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part3) (Route.bc part7))
private theorem part9 : Route 1 3 9 0 12 5 0 :=
  (Route.split 1 3 4 5 0 0 6 6 2 3 0 part4 part8)
private theorem part10 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part11 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part5)
private theorem part12 : Route 1 1 9 0 4 5 0 :=
  (Route.split 1 1 4 5 0 0 2 2 2 3 0 part10 part11)
private theorem part13 : Route 1 2 9 0 8 5 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 4 4 0 0 5 (Route.bc part12) (Route.bc part12)))
private theorem part14 : Route 1 4 9 0 16 5 0 :=
  (Route.bc (Route.split 1 9 2 2 0 0 8 8 0 0 5 (Route.bc part13) (Route.bc part13)))
private theorem part15 : Route 1 7 9 0 28 5 0 :=
  (Route.bc (Route.split 1 9 3 4 0 0 12 16 0 0 5 (Route.bc part9) (Route.bc part14)))
private theorem part16 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part3))))
private theorem part17 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part18 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part19 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part17 part18)
private theorem part20 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part16 part19)
private theorem part21 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part22 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part18)
private theorem part23 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part24 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part23)
private theorem part25 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part24) (Route.bc part1))
private theorem part26 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part25)
private theorem part27 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part28 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part26)) (Route.bc part27))
private theorem part29 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part22)) (Route.bc part28))
private theorem part30 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part17)) part27)
private theorem part31 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part30) (Route.bc part30)))
private theorem part32 : Route 2 5 7 1 15 0 4 :=
  (Route.split 2 5 3 4 1 0 5 10 0 0 4 (Route.bc part29) (Route.bc part31))
private theorem part33 : Route 2 7 9 1 27 8 0 :=
  (Route.split 2 7 4 5 0 1 12 15 4 4 0 (Route.bc part21) (Route.bc part32))
private theorem part34 : Route 3 7 9 1 27 13 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 1 5 8 0 0 27 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part33)))))
private theorem part35 : Route 6 7 9 2 26 26 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 1 13 13 0 0 26 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34)))))
private theorem part36 : Route 4 7 9 2 26 16 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 8 8 0 0 26 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))))
private theorem part37 : Route 7 7 9 3 25 29 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 1 2 13 16 0 0 25 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part36)))))
private theorem part38 : Route 7 9 13 5 55 0 23 :=
  (Route.split 7 9 6 7 2 3 26 29 0 0 23 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part37)))
private theorem part39 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part40 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part39) (Route.bc part39))
private theorem part41 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part40)) part27)
private theorem part42 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part41) (Route.bc part41))
private theorem part43 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19))))
private theorem part44 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part43))))
private theorem part45 : Route 4 4 6 0 1 14 6 :=
  (Route.split 4 4 2 4 0 0 0 1 5 9 6 (Route.bc (Route.ab part42)) (Route.bc part44))
private theorem part46 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part47 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part2)))
private theorem part49 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part48))
private theorem part50 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part47)) (Route.bc part49))
private theorem part51 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part52 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 1 0 1 4 1 0 5 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part51)))
private theorem part53 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part52)))
private theorem part54 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part42)) part53)
private theorem part55 : Route 4 4 13 1 2 29 5 :=
  (Route.split 4 4 6 7 0 1 1 1 14 15 5 part45 part54)
private theorem part56 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part16 part16)
private theorem part57 : Route 2 2 13 0 1 12 2 :=
  (Route.split 2 2 6 7 0 0 0 1 6 6 2 part56 part20)
private theorem part58 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part22 part16)
private theorem part59 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part17 part48)
private theorem part60 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part16 part59)
private theorem part61 : Route 2 2 13 1 1 11 1 :=
  (Route.split 2 2 6 7 0 1 1 0 5 6 1 part58 part60)
private theorem part62 : Route 2 4 13 1 2 11 3 :=
  (Route.bc (Route.split 2 13 2 2 0 1 1 1 2 1 11 (Route.bc part57) (Route.bc part61)))
private theorem part63 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part27) (Route.bc part27))
private theorem part64 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part27) part63)
private theorem part65 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part3)) (Route.bc part27))
private theorem part66 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part65 part63)
private theorem part67 : Route 2 3 13 0 18 1 3 :=
  (Route.split 2 3 6 7 0 0 9 9 0 1 3 part64 part66)
private theorem part68 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part69 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part68)) part1)
private theorem part70 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part69) (Route.bc part5)))
private theorem part71 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part70)) (Route.bc part27))
private theorem part72 : Route 2 3 6 0 8 1 3 :=
  (Route.split 2 3 3 3 0 0 5 3 0 1 3 part71 part65)
private theorem part73 : Route 2 3 7 1 9 0 2 :=
  (Route.split 2 3 3 4 1 0 3 6 0 0 2 part28 part63)
private theorem part74 : Route 2 3 13 1 17 1 2 :=
  (Route.split 2 3 6 7 0 1 8 9 1 0 2 part72 part73)
private theorem part75 : Route 3 4 13 1 2 17 5 :=
  (Route.bc (Route.split 3 13 2 2 0 1 1 1 3 2 17 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part74))))
private theorem part76 : Route 4 5 13 2 28 1 8 :=
  (Route.bc (Route.split 4 13 2 3 1 1 11 17 3 5 1 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part75))))
private theorem part77 : Route 4 9 13 3 57 0 13 :=
  (Route.bc (Route.split 4 13 4 5 1 2 29 28 5 8 0 (Route.bc (Route.ab part55)) (Route.bc part76)))
private theorem part78 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part2) (Route.bc part2))
private theorem part79 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part78) (Route.bc part78))
private theorem part80 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part18) (Route.ab (Route.bc part18)))
private theorem part81 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part80) (Route.bc (Route.ab part41)))
private theorem part82 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part81)))))
private theorem part83 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part5)) (Route.bc part26))
private theorem part84 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part46) part83)
private theorem part85 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part5)) (Route.bc part46))
private theorem part86 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part3) (Route.bc part85))
private theorem part87 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part86)))))
private theorem part88 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part86)))))
private theorem part89 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part88))))
private theorem part90 : Route 3 4 9 1 14 13 0 :=
  (Route.split 3 4 4 5 0 1 8 6 5 8 0 (Route.bc part82) part89)
private theorem part91 : Route 4 6 9 2 26 13 0 :=
  (Route.bc (Route.split 4 9 3 3 1 1 13 13 0 0 13 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part90))))
private theorem part92 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part11) (Route.bc part11)))
private theorem part93 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part94 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part23 part68)
private theorem part95 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part94)
private theorem part96 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part93 part95)
private theorem part97 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part96) (Route.bc (Route.ab part11))))
private theorem part98 : Route 2 2 5 1 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 1 3 1 0 0 3 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part97)))))
private theorem part99 : Route 2 4 5 1 8 4 0 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 5 0 0 4 (Route.bc part98) (Route.bc part30)))
private theorem part100 : Route 2 4 9 1 14 8 0 :=
  (Route.split 2 4 4 5 0 1 6 8 4 4 0 (Route.bc part43) part99)
private theorem part101 : Route 4 4 9 2 13 16 0 :=
  (Route.ab (Route.bc (Route.split 4 9 2 2 1 1 8 8 0 0 13 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100)))))
private theorem part102 : Route 4 7 9 3 29 12 0 :=
  (Route.bc (Route.split 4 9 3 4 1 2 13 16 0 0 12 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part101))))
private theorem part103 : Route 4 9 13 5 55 0 10 :=
  (Route.split 4 9 6 7 2 3 26 29 0 0 10 (Route.bc part91) (Route.bc part102))
private theorem part104 : Route 8 9 13 8 52 0 23 :=
  (Route.ab (Route.bc (Route.split 9 13 4 4 3 5 0 0 13 10 52 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part103)))))
private theorem part105 : Route 9 13 15 13 0 46 47 :=
  (Route.split 9 13 7 8 5 8 0 0 23 23 47 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part104)))
private theorem part106 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part39)
private theorem part107 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part106) (Route.bc part106)))
private theorem part108 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part106) (Route.bc part107))
private theorem part109 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part108)) (Route.bc (Route.ab (Route.bc part108))))))
private theorem part110 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part109)))
private theorem part111 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8)))))
private theorem part112 : Route 3 3 5 0 6 9 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 3 6 0 0 6 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part111)))))
private theorem part113 : Route 3 3 9 0 12 15 0 :=
  (Route.split 3 3 4 5 0 0 6 6 6 9 0 part110 part112)
private theorem part114 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part68)))
private theorem part115 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part114)))
private theorem part116 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part115)
private theorem part117 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part116))))
private theorem part118 : Route 2 3 4 0 6 3 1 :=
  (Route.split 2 3 2 2 0 0 4 2 1 2 1 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part22)))
private theorem part119 : Route 3 3 4 0 5 6 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 3 0 1 6 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part118))))
private theorem part120 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part29)))))
private theorem part121 : Route 3 3 9 1 11 12 0 :=
  (Route.split 3 3 4 5 0 1 6 5 5 7 0 (Route.ab part119) part120)
private theorem part122 : Route 3 6 9 1 27 11 0 :=
  (Route.bc (Route.split 3 9 3 3 0 1 15 12 0 0 11 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part121))))
private theorem part123 : Route 6 7 9 3 24 25 0 :=
  (Route.bc (Route.split 6 9 3 4 1 2 11 13 0 0 25 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part91))))
private theorem part124 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part39 part1)
private theorem part125 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part106 part124)
private theorem part126 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part125) (Route.bc part125)))
private theorem part127 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part125) (Route.bc part126)))
private theorem part128 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part65))))
private theorem part129 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part6) (Route.bc part6))
private theorem part130 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part3)) (Route.bc (Route.ab part26))))
private theorem part131 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part27) (Route.bc part130))
private theorem part132 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part131))))
private theorem part133 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part128 part132)
private theorem part134 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part133))))
private theorem part135 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51)))
private theorem part136 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part2 part2)
private theorem part137 : Route 2 2 4 0 0 4 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part136))))
private theorem part138 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part137))))
private theorem part139 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part81)))
private theorem part140 : Route 4 4 7 0 1 13 8 :=
  (Route.split 4 4 3 4 0 0 0 1 6 7 8 (Route.bc (Route.ab part135)) part139)
private theorem part141 : Route 4 7 7 1 3 12 12 :=
  (Route.split 4 7 3 4 1 0 2 1 4 8 12 (Route.bc (Route.ab part134)) (Route.bc part140))
private theorem part142 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part111))))
private theorem part143 : Route 3 5 7 2 17 0 4 :=
  (Route.split 3 5 3 4 1 1 7 10 0 0 4 (Route.bc (Route.ab part120)) (Route.bc part142))
private theorem part144 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part20) (Route.bc part20)))
private theorem part145 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part85)))))
private theorem part146 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part145)))
private theorem part147 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part129)))))
private theorem part148 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part147))))
private theorem part149 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc part146) (Route.bc part148))
private theorem part150 : Route 4 5 7 1 18 1 7 :=
  (Route.bc (Route.split 4 7 2 3 0 1 6 12 4 3 1 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part149))))
private theorem part151 : Route 5 7 7 3 1 11 16 :=
  (Route.split 5 7 3 4 2 1 0 1 4 7 16 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part150)))
private theorem part152 : Route 7 7 9 4 23 28 0 :=
  (Route.split 7 7 4 5 1 3 12 11 12 16 0 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part151)))
private theorem part153 : Route 7 9 13 7 53 0 20 :=
  (Route.split 7 9 6 7 3 4 25 28 0 0 20 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part152)))
private theorem part154 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41)))
private theorem part155 : Route 2 4 6 0 15 0 3 :=
  (Route.split 2 4 2 4 0 0 5 10 0 0 3 (Route.bc (Route.ab part41)) part154)
private theorem part156 : Route 4 4 6 0 0 15 6 :=
  (Route.bc (Route.split 4 6 2 2 0 0 0 0 3 3 15 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part155))))
private theorem part157 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 1 part130 part22)
private theorem part158 : Route 1 1 6 0 1 5 0 :=
  (Route.split 1 1 3 3 0 0 0 1 3 2 0 part106 part5)
private theorem part159 : Route 1 2 6 0 10 1 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 5 5 0 0 1 (Route.bc (Route.ab part158)) (Route.bc (Route.ab part158))))
private theorem part160 : Route 2 2 6 0 2 10 0 :=
  (Route.bc (Route.split 2 6 1 1 0 0 1 1 0 0 10 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part159))))
private theorem part161 : Route 2 4 6 1 14 1 1 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 10 1 0 1 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part160))))
private theorem part162 : Route 4 4 6 1 1 14 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 0 1 3 1 14 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part161))))
private theorem part163 : Route 4 6 6 1 1 7 14 :=
  (Route.split 4 6 2 4 0 1 0 1 3 4 14 (Route.bc (Route.ab part155)) (Route.bc part162))
private theorem part164 : Route 4 6 10 1 1 13 14 :=
  (Route.split 4 6 4 6 0 1 0 1 6 7 14 (Route.bc part156) part163)
private theorem part165 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part3)) (Route.bc part130))
private theorem part166 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part65 part165)
private theorem part167 : Route 3 4 6 2 6 2 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 2 2 2 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part166))))
private theorem part168 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part18) (Route.bc part18))
private theorem part169 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part124) (Route.bc part124)))
private theorem part170 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169)))))
private theorem part171 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part170)))
private theorem part172 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part171)))
private theorem part173 : Route 4 4 6 0 1 8 10 :=
  (Route.split 4 4 2 4 0 0 0 1 3 5 10 (Route.bc (Route.ab part154)) part172)
private theorem part174 : Route 4 6 7 2 3 14 6 :=
  (Route.split 4 6 3 4 2 0 2 1 4 10 6 (Route.bc (Route.ab part167)) (Route.bc part173))
private theorem part175 : Route 4 7 10 3 4 11 13 :=
  (Route.split 4 7 4 6 1 2 1 3 5 6 13 (Route.bc part54) (Route.bc part174))
private theorem part176 : Route 4 10 13 4 5 27 10 :=
  (Route.split 4 10 6 7 1 3 1 4 14 13 10 (Route.bc part164) (Route.bc part175))
private theorem part177 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part58) (Route.bc part58)))
private theorem part178 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part50)))
private theorem part179 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part63)) part178)
private theorem part180 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part179))))
private theorem part181 : Route 4 5 7 2 14 0 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 0 0 4 4 14 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part32)))))
private theorem part182 : Route 4 5 13 3 26 1 7 :=
  (Route.split 4 5 6 7 1 2 12 14 1 0 7 part180 part181)
private theorem part183 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part58) (Route.bc part157)))
private theorem part184 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part58) (Route.bc part183)))
private theorem part185 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part16) (Route.bc part16))
private theorem part186 : Route 2 3 7 0 0 7 3 :=
  (Route.split 2 3 3 4 0 0 0 0 3 4 3 part109 part185)
private theorem part187 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part16) (Route.bc part130))
private theorem part188 : Route 2 3 7 1 0 6 2 :=
  (Route.split 2 3 3 4 0 1 0 0 3 3 2 part109 part187)
private theorem part189 : Route 2 6 7 1 0 6 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 0 0 3 2 6 (Route.bc part186) (Route.bc part188)))
private theorem part190 : Route 2 6 13 2 3 10 4 :=
  (Route.split 2 6 6 7 1 1 3 0 4 6 4 part184 part189)
private theorem part191 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part7)) (Route.bc (Route.ab (Route.bc part7))))))
private theorem part192 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part191 part145)
private theorem part193 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part192))))
private theorem part194 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part64)) (Route.bc part193))
private theorem part195 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part66))))
private theorem part196 : Route 3 6 7 0 3 9 9 :=
  (Route.bc (Route.split 3 7 2 4 0 0 1 2 3 6 9 (Route.bc (Route.ab part66)) (Route.bc part195)))
private theorem part197 : Route 3 6 13 0 5 17 9 :=
  (Route.split 3 6 6 7 0 0 2 3 8 9 9 part194 part196)
private theorem part198 : Route 5 6 13 2 3 27 13 :=
  (Route.ab (Route.bc (Route.split 6 13 2 3 2 0 10 17 4 9 3 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part197)))))
private theorem part199 : Route 5 10 13 5 4 24 20 :=
  (Route.bc (Route.split 5 13 4 6 3 2 1 3 7 13 24 (Route.bc (Route.ab part182)) (Route.bc part198)))
private theorem part200 : Route 9 10 13 9 0 51 30 :=
  (Route.ab (Route.bc (Route.split 10 13 4 5 4 5 27 24 10 20 0 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part199)))))
private theorem part201 : Route 9 13 17 16 0 50 44 :=
  (Route.split 9 13 7 10 7 9 0 0 20 30 44 (Route.bc (Route.ab part153)) (Route.bc part200))
private theorem part202 : Route 9 13 32 29 0 96 31 :=
  (Route.split 9 13 15 17 13 16 0 0 46 50 31 part105 part201)
private theorem part203 : Route 2 7 9 0 28 10 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 1 0 0 5 5 0 0 28 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15)))))
private theorem part204 : Route 4 7 9 1 27 18 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 0 1 10 8 0 0 27 (Route.bc (Route.ab part203)) (Route.bc (Route.ab part33)))))
private theorem part205 : Route 7 8 9 3 34 25 0 :=
  (Route.bc (Route.split 7 9 4 4 2 1 16 18 0 0 25 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part204))))
private theorem part206 : Route 7 9 15 6 63 0 22 :=
  (Route.split 7 9 7 8 3 3 29 34 0 0 22 (Route.bc (Route.ab part37)) (Route.bc part205))
private theorem part207 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part17 part130)
private theorem part208 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part17 part22)
private theorem part209 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part207)) (Route.bc (Route.ab part208))))
private theorem part210 : Route 4 4 5 2 0 7 6 :=
  (Route.bc (Route.split 4 5 2 2 1 1 0 0 3 3 7 (Route.bc (Route.ab part209)) (Route.bc (Route.ab part209))))
private theorem part211 : Route 4 4 5 0 1 9 8 :=
  (Route.split 4 4 2 3 0 0 0 1 4 5 8 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part82)))
private theorem part212 : Route 4 5 8 2 1 14 7 :=
  (Route.split 4 5 4 4 2 0 0 1 6 8 7 (Route.bc part210) (Route.bc part211))
private theorem part213 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part22)) (Route.bc part65))
private theorem part214 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part87))))
private theorem part215 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part214)))
private theorem part216 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part92) (Route.bc part8))
private theorem part217 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part216)))))
private theorem part218 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part27) part65)
private theorem part219 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part208)) (Route.bc part218)))
private theorem part220 : Route 3 5 5 0 10 1 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 2 0 0 0 1 3 5 10 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part219)))))
private theorem part221 : Route 5 5 5 0 1 10 14 :=
  (Route.bc (Route.split 5 5 2 3 0 0 0 1 6 8 10 (Route.bc (Route.ab part217)) (Route.bc (Route.ab part220))))
private theorem part222 : Route 5 5 8 1 2 14 13 :=
  (Route.split 5 5 3 5 1 0 1 1 4 10 13 (Route.bc (Route.ab part215)) part221)
private theorem part223 : Route 5 8 9 3 28 20 0 :=
  (Route.split 5 8 4 5 2 1 14 14 7 13 0 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part222)))
private theorem part224 : Route 8 9 10 6 40 0 25 :=
  (Route.split 8 9 5 5 3 3 20 20 0 0 25 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part223)))
private theorem part225 : Route 8 9 15 9 60 0 22 :=
  (Route.split 8 9 5 10 3 6 20 40 0 0 22 (Route.bc (Route.ab part223)) part224)
private theorem part226 : Route 9 15 15 15 0 44 54 :=
  (Route.split 9 15 7 8 6 9 0 0 22 22 54 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part225)))
private theorem part227 : Route 2 4 7 1 12 0 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 6 6 1 2 0 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part20))))
private theorem part228 : Route 4 5 7 2 2 11 7 :=
  (Route.bc (Route.split 4 7 2 3 1 1 0 2 3 4 11 (Route.bc (Route.ab part227)) (Route.bc (Route.ab part134))))
private theorem part229 : Route 4 7 9 2 3 15 11 :=
  (Route.split 4 7 4 5 0 2 1 2 8 7 11 (Route.bc part140) (Route.bc part228))
private theorem part230 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part98))))
private theorem part231 : Route 3 5 5 2 8 0 6 :=
  (Route.split 3 5 2 3 1 1 3 5 0 0 6 (Route.bc (Route.ab part230)) (Route.bc part120))
private theorem part232 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab part217)) (Route.bc (Route.ab part219)))))
private theorem part233 : Route 5 5 7 2 1 17 8 :=
  (Route.split 5 5 3 4 2 0 0 1 6 11 8 (Route.bc (Route.ab part231)) (Route.bc (Route.ab part232)))
private theorem part234 : Route 5 7 9 3 2 15 16 :=
  (Route.split 5 7 4 5 1 2 1 1 7 8 16 (Route.bc (Route.ab part150)) (Route.bc part233))
private theorem part235 : Route 7 9 9 5 30 0 27 :=
  (Route.bc (Route.split 7 9 4 5 2 3 15 15 11 16 0 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part234))))
private theorem part236 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part137 part19)
private theorem part237 : Route 2 4 8 0 14 1 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 7 7 2 2 1 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part236))))
private theorem part238 : Route 4 4 8 0 2 14 8 :=
  (Route.bc (Route.split 4 8 2 2 0 0 1 1 4 4 14 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part237))))
private theorem part239 : Route 3 4 8 1 13 1 5 :=
  (Route.split 3 4 4 4 0 1 8 5 0 1 5 part135 part52)
private theorem part240 : Route 4 5 8 1 2 13 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 1 1 4 5 13 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part239))))
private theorem part241 : Route 4 8 9 1 4 17 13 :=
  (Route.split 4 8 4 5 0 1 2 2 8 9 13 (Route.bc part238) (Route.bc part240))
private theorem part242 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part137 part208)
private theorem part243 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part242) (Route.bc part242)))
private theorem part244 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part59 part208)
private theorem part245 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 1 1 1 2 7 (Route.bc part244) (Route.bc part242)))
private theorem part246 : Route 2 8 9 1 4 7 7 :=
  (Route.bc (Route.split 2 9 4 4 0 1 2 2 4 3 7 (Route.bc part243) (Route.bc part245)))
private theorem part247 : Route 3 4 4 0 0 4 8 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 0 4 4 4 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part147))))
private theorem part248 : Route 3 4 8 1 1 14 3 :=
  (Route.split 3 4 4 4 0 1 0 1 8 6 3 (Route.bc part247) (Route.bc part148))
private theorem part249 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part6) part7)
private theorem part250 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part249)))))
private theorem part251 : Route 3 4 5 0 0 5 8 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 4 4 5 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part250))))
private theorem part252 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part130) part28)
private theorem part253 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 3 5 8 2 1 13 3 :=
  (Route.split 3 5 4 4 0 2 0 1 8 5 3 (Route.bc part251) (Route.bc part253))
private theorem part255 : Route 3 8 9 3 2 6 12 :=
  (Route.split 3 8 4 5 1 2 1 1 3 3 12 (Route.bc part248) (Route.bc part254))
private theorem part256 : Route 5 8 9 4 1 13 19 :=
  (Route.ab (Route.bc (Route.split 8 9 2 3 1 3 7 6 7 12 1 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part255)))))
private theorem part257 : Route 8 9 9 5 30 0 32 :=
  (Route.bc (Route.split 8 9 4 5 1 4 17 13 13 19 0 (Route.bc (Route.ab part241)) (Route.bc (Route.ab part256))))
private theorem part258 : Route 9 9 15 10 0 59 25 :=
  (Route.split 9 9 7 8 5 5 0 0 27 32 25 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part257)))
private theorem part259 : Route 9 15 17 19 0 47 50 :=
  (Route.split 9 15 8 9 9 10 0 0 22 25 50 (Route.bc (Route.ab part225)) (Route.bc part258))
private theorem part260 : Route 9 15 32 34 0 91 35 :=
  (Route.split 9 15 15 17 15 19 0 0 44 47 35 part226 part259)
private theorem part261 : Route 9 28 32 63 0 62 66 :=
  (Route.bc (Route.split 9 32 13 15 29 34 0 0 31 35 62 (Route.bc part202) (Route.bc part260)))
private theorem part262 : Route 9 13 17 14 0 53 46 :=
  (Route.split 9 13 7 10 5 9 0 0 23 30 46 (Route.bc (Route.ab part38)) (Route.bc part200))
private theorem part263 : Route 4 7 8 2 2 10 14 :=
  (Route.split 4 7 4 4 1 1 1 1 5 5 14 (Route.bc part54) (Route.bc part54))
private theorem part264 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part18) (Route.bc (Route.ab part48)))
private theorem part265 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part264)))
private theorem part266 : Route 4 4 4 2 0 4 7 :=
  (Route.split 4 4 2 2 1 1 0 0 2 2 7 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part265)))
private theorem part267 : Route 4 4 8 2 1 10 7 :=
  (Route.split 4 4 4 4 2 0 0 1 4 6 7 part266 part44)
private theorem part268 : Route 2 4 8 0 12 0 5 :=
  (Route.split 2 4 4 4 0 0 6 6 0 0 5 part42 part42)
private theorem part269 : Route 4 4 8 0 0 12 10 :=
  (Route.bc (Route.split 4 8 2 2 0 0 0 0 5 5 12 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part268))))
private theorem part270 : Route 4 8 8 2 1 10 17 :=
  (Route.bc (Route.split 4 8 4 4 2 0 1 0 7 10 10 (Route.bc part267) (Route.bc part269)))
private theorem part271 : Route 4 8 15 4 3 31 8 :=
  (Route.split 4 8 7 8 2 2 2 1 14 17 8 (Route.bc part263) (Route.bc part270))
private theorem part272 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part31) (Route.bc part31))
private theorem part273 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part68)
private theorem part274 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part273))
private theorem part275 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part274 part2)
private theorem part276 : Route 2 3 4 0 2 3 3 :=
  (Route.bc (Route.split 2 4 1 2 0 0 1 1 1 2 3 (Route.bc (Route.ab part275)) (Route.bc part19)))
private theorem part277 : Route 2 3 8 1 2 6 2 :=
  (Route.split 2 3 4 4 1 0 0 2 3 3 2 part187 part276)
private theorem part278 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part7)))))
private theorem part279 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part65)))
private theorem part280 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part65)))
private theorem part281 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 1 2 7 6 3 part279 part280)
private theorem part282 : Route 3 5 8 1 19 2 5 :=
  (Route.bc (Route.split 3 8 2 3 1 0 6 13 2 3 2 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part281))))
private theorem part283 : Route 5 5 8 1 2 19 10 :=
  (Route.bc (Route.split 5 8 2 3 0 1 0 2 5 5 19 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part282))))
private theorem part284 : Route 5 7 8 1 2 19 15 :=
  (Route.bc (Route.split 5 8 2 5 0 1 0 2 5 10 19 (Route.bc (Route.ab part272)) (Route.bc part283)))
private theorem part285 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part236) (Route.bc part236)))
private theorem part286 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63)))
private theorem part287 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part286 part178)
private theorem part288 : Route 4 5 8 1 17 1 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 7 10 4 5 1 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part287))))
private theorem part289 : Route 5 8 8 2 2 16 18 :=
  (Route.bc (Route.split 5 8 4 4 1 1 1 1 9 9 16 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part288))))
private theorem part290 : Route 5 8 15 3 4 31 17 :=
  (Route.split 5 8 7 8 1 2 2 2 15 16 17 (Route.bc part284) part289)
private theorem part291 : Route 8 9 15 7 62 0 25 :=
  (Route.bc (Route.split 8 15 4 5 4 3 31 31 8 17 0 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part290))))
private theorem part292 : Route 9 15 17 17 0 50 52 :=
  (Route.split 9 15 8 9 7 10 0 0 25 25 52 (Route.bc (Route.ab part291)) (Route.bc part258))
private theorem part293 : Route 9 17 28 31 0 98 36 :=
  (Route.split 9 17 13 15 14 17 0 0 46 52 36 (Route.bc part262) (Route.bc part292))
private theorem part294 : Route 9 17 28 35 0 94 31 :=
  (Route.split 9 17 13 15 16 19 0 0 44 50 31 (Route.bc part201) (Route.bc part259))
private theorem part295 : Route 9 28 34 66 0 67 63 :=
  (Route.split 9 28 17 17 31 35 0 0 36 31 63 (Route.bc part293) (Route.bc part294))
private theorem part296 : Route 9 28 66 129 0 129 0 :=
  (Route.split 9 28 32 34 63 66 0 0 62 67 0 part261 part295)
private theorem part297 : Route 9 56 66 258 0 0 0 :=
  (Route.bc (Route.split 9 66 28 28 129 129 0 0 0 0 0 (Route.bc part296) (Route.bc part296)))
theorem route_9_56_66 : Route 9 56 66 258 0 0 0 := part297
private theorem part298 : Route 2 4 7 0 16 1 3 :=
  (Route.split 2 4 3 4 0 0 6 10 1 0 3 (Route.bc part118) part154)
private theorem part299 : Route 2 7 9 1 31 7 0 :=
  (Route.split 2 7 4 5 0 1 16 15 3 4 0 (Route.bc part298) (Route.bc part32))
private theorem part300 : Route 4 7 9 2 30 14 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 7 7 0 0 30 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part299)))))
private theorem part301 : Route 7 8 9 4 28 28 0 :=
  (Route.bc (Route.split 7 9 4 4 2 2 14 14 0 0 28 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part300))))
private theorem part302 : Route 8 9 14 8 56 0 24 :=
  (Route.split 8 9 7 7 4 4 28 28 0 0 24 (Route.bc (Route.ab part301)) (Route.bc (Route.ab part301)))
private theorem part303 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part19 part59)
private theorem part304 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 1 1 1 2 6 (Route.bc part303) (Route.bc part236)))
private theorem part305 : Route 4 4 8 2 1 12 6 :=
  (Route.ab (Route.bc (Route.split 4 8 2 2 1 1 6 6 3 3 1 (Route.bc (Route.ab part304)) (Route.bc (Route.ab part304)))))
private theorem part306 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part19) (Route.bc part19)))
private theorem part307 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part306)) (Route.bc (Route.ab part178)))
private theorem part308 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part11))))
private theorem part309 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part308)) (Route.bc (Route.ab part308))))
private theorem part310 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part274)) (Route.bc part18))
private theorem part311 : Route 2 2 5 0 4 4 1 :=
  (Route.split 2 2 2 3 0 0 1 3 2 2 1 (Route.bc part18) (Route.ab part310))
private theorem part312 : Route 2 4 5 0 10 4 1 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 4 0 1 4 (Route.bc (Route.ab part309)) (Route.bc part311)))
private theorem part313 : Route 4 4 5 0 9 10 1 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 5 1 0 10 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part31))))
private theorem part314 : Route 4 5 8 1 16 2 9 :=
  (Route.split 4 5 4 4 1 0 7 9 1 1 9 (Route.bc part307) (Route.bc part313))
private theorem part315 : Route 4 8 9 3 28 15 0 :=
  (Route.split 4 8 4 5 2 1 12 16 6 9 0 (Route.bc (Route.ab part305)) (Route.bc part314))
private theorem part316 : Route 8 9 9 6 35 0 25 :=
  (Route.split 8 9 4 5 3 3 15 20 0 0 25 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part223)))
private theorem part317 : Route 8 9 14 9 55 0 22 :=
  (Route.split 8 9 5 9 3 6 20 35 0 0 22 (Route.bc (Route.ab part223)) part316)
private theorem part318 : Route 9 14 16 17 0 46 47 :=
  (Route.split 9 14 8 8 8 9 0 0 24 22 47 (Route.bc (Route.ab part302)) (Route.bc (Route.ab part317)))
private theorem part319 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part3 part136)
private theorem part320 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part319))))
private theorem part321 : Route 2 2 14 0 1 13 2 :=
  (Route.split 2 2 7 7 0 0 1 0 6 7 2 part20 part320)
private theorem part322 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part130 part19)
private theorem part323 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 0 1 0 1 7 5 1 part320 part322)
private theorem part324 : Route 2 4 14 1 2 12 3 :=
  (Route.bc (Route.split 2 14 2 2 0 1 1 1 2 1 12 (Route.bc part321) (Route.bc part323)))
private theorem part325 : Route 4 4 14 2 1 24 6 :=
  (Route.ab (Route.bc (Route.split 4 14 2 2 1 1 12 12 3 3 1 (Route.bc (Route.ab part324)) (Route.bc (Route.ab part324)))))
private theorem part326 : Route 3 4 5 0 8 9 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 0 0 9 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part88))))
private theorem part327 : Route 2 4 5 0 8 6 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 0 0 6 (Route.bc part309) (Route.bc part309)))
private theorem part328 : Route 2 3 4 0 5 1 3 :=
  (Route.split 2 3 2 2 0 0 2 3 1 0 3 (Route.bc part310) (Route.bc part27))
private theorem part329 : Route 2 4 5 0 8 5 1 :=
  (Route.split 2 4 2 3 0 0 3 5 2 3 1 (Route.bc (Route.ab part19)) (Route.bc part328))
private theorem part330 : Route 4 4 5 0 8 11 1 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 0 6 5 0 1 8 (Route.bc (Route.ab part327)) (Route.bc (Route.ab part329)))))
private theorem part331 : Route 4 5 7 0 20 1 8 :=
  (Route.split 4 5 3 4 0 0 9 11 0 1 8 (Route.bc (Route.ab part326)) (Route.bc (Route.ab part330)))
private theorem part332 : Route 4 5 14 1 38 2 7 :=
  (Route.split 4 5 7 7 0 1 20 18 1 1 7 part331 part150)
private theorem part333 : Route 4 9 14 3 62 0 13 :=
  (Route.bc (Route.split 4 14 4 5 2 1 24 38 6 7 0 (Route.bc (Route.ab part325)) (Route.bc part332)))
private theorem part334 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part2 part3)
private theorem part335 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part334))))
private theorem part336 : Route 2 4 5 0 10 0 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 2 2 0 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part335))))
private theorem part337 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part48 part22)
private theorem part338 : Route 2 2 5 0 2 6 1 :=
  (Route.split 2 2 2 3 0 0 1 1 2 4 1 (Route.bc part18) part117)
private theorem part339 : Route 2 4 5 1 9 1 2 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 6 1 1 1 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part338))))
private theorem part340 : Route 4 4 5 1 1 9 6 :=
  (Route.bc (Route.split 4 5 2 2 0 1 0 1 4 2 9 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part339))))
private theorem part341 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part208) (Route.bc part208)))
private theorem part342 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part147)) (Route.bc part132))
private theorem part343 : Route 4 5 5 1 12 1 7 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 8 4 3 1 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part342))))
private theorem part344 : Route 4 5 9 2 21 13 0 :=
  (Route.split 4 5 4 5 1 1 9 12 6 7 0 (Route.bc (Route.ab part340)) (Route.bc part343))
private theorem part345 : Route 4 8 9 3 34 12 0 :=
  (Route.bc (Route.split 4 9 3 5 1 2 13 21 0 0 12 (Route.bc (Route.ab part90)) (Route.bc part344)))
private theorem part346 : Route 4 9 14 5 60 0 10 :=
  (Route.split 4 9 6 8 2 3 26 34 0 0 10 (Route.bc part91) (Route.bc part345))
private theorem part347 : Route 8 9 14 8 57 0 23 :=
  (Route.ab (Route.bc (Route.split 9 14 4 4 3 5 0 0 13 10 57 (Route.bc (Route.ab part333)) (Route.bc (Route.ab part346)))))
private theorem part348 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part16)) (Route.bc part71))
private theorem part349 : Route 2 5 7 1 16 0 4 :=
  (Route.split 2 5 3 4 0 1 8 8 0 0 4 (Route.bc part348) (Route.bc part99))
private theorem part350 : Route 2 7 9 1 32 7 0 :=
  (Route.split 2 7 4 5 0 1 16 16 3 4 0 (Route.bc part298) (Route.bc part349))
private theorem part351 : Route 2 9 14 2 63 0 6 :=
  (Route.split 2 9 7 7 1 1 31 32 0 0 6 (Route.bc part299) (Route.bc part350))
private theorem part352 : Route 4 9 14 4 61 0 12 :=
  (Route.ab (Route.bc (Route.split 9 14 2 2 2 2 0 0 6 6 61 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part351)))))
private theorem part353 : Route 8 9 14 8 57 0 24 :=
  (Route.ab (Route.bc (Route.split 9 14 4 4 4 4 0 0 12 12 57 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part352)))))
private theorem part354 : Route 9 14 16 16 0 47 49 :=
  (Route.split 9 14 8 8 8 8 0 0 23 24 49 (Route.bc (Route.ab part347)) (Route.bc (Route.ab part353)))
private theorem part355 : Route 9 16 28 33 0 96 30 :=
  (Route.split 9 16 14 14 17 16 0 0 47 49 30 (Route.bc part318) (Route.bc part354))
private theorem part356 : Route 9 28 33 64 0 66 65 :=
  (Route.split 9 28 16 17 33 31 0 0 30 36 65 (Route.bc part355) (Route.bc part293))
private theorem part357 : Route 9 15 16 16 0 47 53 :=
  (Route.split 9 15 8 8 9 7 0 0 22 25 53 (Route.bc (Route.ab part225)) (Route.bc (Route.ab part291)))
private theorem part358 : Route 9 16 29 32 0 102 31 :=
  (Route.split 9 16 14 15 16 16 0 0 49 53 31 (Route.bc part354) (Route.bc part357))
private theorem part359 : Route 3 4 5 0 9 1 6 :=
  (Route.split 3 4 2 3 0 0 4 5 0 1 6 (Route.bc (Route.ab part51)) (Route.bc part119))
private theorem part360 : Route 3 5 5 1 10 0 7 :=
  (Route.split 3 5 2 3 0 1 5 5 0 0 7 (Route.bc (Route.ab part348)) (Route.bc part120))
private theorem part361 : Route 3 5 9 1 19 13 0 :=
  (Route.split 3 5 4 5 0 1 9 10 6 7 0 (Route.bc part359) (Route.bc part360))
private theorem part362 : Route 3 9 9 2 33 0 12 :=
  (Route.split 3 9 4 5 1 1 14 19 0 0 12 (Route.bc part90) (Route.bc part361))
private theorem part363 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part25)
private theorem part364 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part124))))
private theorem part365 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part363) (Route.bc part364))
private theorem part366 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part365)) (Route.bc (Route.ab part154)))))
private theorem part367 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part366)))
private theorem part368 : Route 4 4 9 1 1 11 9 :=
  (Route.split 4 4 4 5 0 1 1 0 5 6 9 part172 part367)
private theorem part369 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part47)))
private theorem part370 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part47)) part191)
private theorem part371 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part369 part370)
private theorem part372 : Route 2 5 9 1 22 1 3 :=
  (Route.bc (Route.split 2 9 2 3 1 0 7 15 1 2 1 (Route.bc (Route.ab part244)) (Route.bc part371)))
private theorem part373 : Route 2 3 5 0 8 0 3 :=
  (Route.split 2 3 2 3 0 0 3 5 0 0 3 (Route.bc part27) part71)
private theorem part374 : Route 2 5 5 0 13 0 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 5 8 2 3 0 (Route.bc (Route.ab part335)) (Route.bc part373)))
private theorem part375 : Route 2 5 9 0 23 0 5 :=
  (Route.split 2 5 4 5 0 0 10 13 0 0 5 (Route.bc part31) part374)
private theorem part376 : Route 4 5 9 1 22 1 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 0 1 0 3 5 22 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part375)))))
private theorem part377 : Route 4 9 9 2 33 0 17 :=
  (Route.bc (Route.split 4 9 4 5 1 1 11 22 9 8 0 (Route.bc (Route.ab part368)) (Route.bc part376)))
private theorem part378 : Route 7 9 9 4 31 0 29 :=
  (Route.ab (Route.bc (Route.split 9 9 3 4 2 2 0 0 12 17 31 (Route.bc (Route.ab part362)) (Route.bc (Route.ab part377)))))
private theorem part379 : Route 9 9 14 9 0 56 26 :=
  (Route.split 9 9 7 7 4 5 0 0 29 27 26 (Route.bc (Route.ab part378)) (Route.bc (Route.ab part235)))
private theorem part380 : Route 9 14 17 17 0 50 48 :=
  (Route.split 9 14 8 9 8 9 0 0 24 26 48 (Route.bc (Route.ab part353)) (Route.bc part379))
private theorem part381 : Route 9 17 29 34 0 100 33 :=
  (Route.split 9 17 14 15 17 17 0 0 48 52 33 (Route.bc part380) (Route.bc part292))
private theorem part382 : Route 9 29 33 66 0 64 68 :=
  (Route.split 9 29 16 17 32 34 0 0 31 33 68 (Route.bc part358) (Route.bc part381))
private theorem part383 : Route 9 33 57 130 0 133 0 :=
  (Route.split 9 33 28 29 64 66 0 0 65 68 0 (Route.bc part356) (Route.bc part382))
private theorem part384 : Route 2 2 14 0 2 12 2 :=
  (Route.split 2 2 7 7 0 0 1 1 6 6 2 part20 part20)
private theorem part385 : Route 2 4 14 1 24 1 3 :=
  (Route.bc (Route.split 2 14 2 2 1 0 12 12 1 2 1 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part384))))
private theorem part386 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part308) (Route.bc part308)))
private theorem part387 : Route 1 5 7 0 21 0 2 :=
  (Route.split 1 5 3 4 0 0 9 12 0 0 2 (Route.bc part86) (Route.bc part386))
private theorem part388 : Route 2 5 7 0 21 0 4 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 0 0 2 2 21 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part387)))))
private theorem part389 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part22) (Route.bc (Route.ab part47)))
private theorem part390 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part145 part389)
private theorem part391 : Route 2 5 7 1 16 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 0 5 11 1 2 1 (Route.bc (Route.ab part322)) (Route.bc part390)))
private theorem part392 : Route 2 5 14 1 37 1 3 :=
  (Route.split 2 5 7 7 0 1 21 16 0 1 3 part388 part391)
private theorem part393 : Route 2 9 14 2 61 0 6 :=
  (Route.bc (Route.split 2 14 4 5 1 1 24 37 3 3 0 (Route.bc part385) (Route.bc part392)))
private theorem part394 : Route 4 9 14 4 59 0 12 :=
  (Route.ab (Route.bc (Route.split 9 14 2 2 2 2 0 0 6 6 59 (Route.bc (Route.ab part393)) (Route.bc (Route.ab part393)))))
private theorem part395 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part18 part48)
private theorem part396 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part395))))
private theorem part397 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part41)) part396)
private theorem part398 : Route 2 4 6 0 12 0 4 :=
  (Route.split 2 4 3 3 0 0 6 6 0 0 4 (Route.bc part51) (Route.bc part51))
private theorem part399 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 2 4 11 (Route.bc (Route.ab part397)) (Route.bc (Route.ab part398))))
private theorem part400 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part395) (Route.bc part19)))
private theorem part401 : Route 4 4 4 2 1 5 5 :=
  (Route.ab (Route.bc (Route.split 4 4 2 2 1 1 3 2 2 3 1 (Route.bc (Route.ab (Route.bc part400))) (Route.bc (Route.ab part400)))))
private theorem part402 : Route 4 4 8 2 2 13 5 :=
  (Route.split 4 4 4 4 0 2 1 1 8 5 5 (Route.bc part139) part401)
private theorem part403 : Route 4 4 14 3 3 24 4 :=
  (Route.split 4 4 6 8 1 2 1 2 11 13 4 part399 part402)
private theorem part404 : Route 4 5 9 2 21 2 6 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 1 1 3 3 21 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part372)))))
private theorem part405 : Route 4 5 14 3 33 3 5 :=
  (Route.split 4 5 5 9 1 2 12 21 1 2 5 part343 part404)
private theorem part406 : Route 4 9 14 6 57 0 9 :=
  (Route.bc (Route.split 4 14 4 5 3 3 24 33 4 5 0 (Route.bc (Route.ab part403)) (Route.bc part405)))
private theorem part407 : Route 8 9 14 10 53 0 21 :=
  (Route.ab (Route.bc (Route.split 9 14 4 4 4 6 0 0 12 9 53 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part406)))))
private theorem part408 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58))))
private theorem part409 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part50))))
private theorem part410 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part110) (Route.bc part409))
private theorem part411 : Route 4 5 6 1 2 9 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 1 1 4 5 9 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part410))))
private theorem part412 : Route 3 5 5 1 8 0 8 :=
  (Route.split 3 5 2 3 0 1 4 4 0 0 8 (Route.bc (Route.ab part88)) (Route.bc part214))
private theorem part413 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part85)) (Route.bc (Route.ab (Route.bc part85))))))
private theorem part414 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part22)) part413)
private theorem part415 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part414)) (Route.bc part120))
private theorem part416 : Route 5 5 6 2 1 15 7 :=
  (Route.split 5 5 3 3 1 1 0 1 8 7 7 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part415)))
private theorem part417 : Route 5 6 9 3 24 16 0 :=
  (Route.split 5 6 4 5 1 2 9 15 9 7 0 (Route.bc (Route.ab part411)) (Route.bc (Route.ab part416)))
private theorem part418 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part208)) (Route.bc (Route.ab part208))))
private theorem part419 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part27) part28)
private theorem part420 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part208)) (Route.bc part419)))
private theorem part421 : Route 2 5 9 1 18 8 0 :=
  (Route.split 2 5 4 5 0 1 8 10 4 4 0 (Route.bc part418) (Route.bc part420))
private theorem part422 : Route 4 5 9 2 17 16 0 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 8 8 0 0 17 (Route.bc (Route.ab part421)) (Route.bc (Route.ab part421)))))
private theorem part423 : Route 5 8 9 4 32 15 0 :=
  (Route.bc (Route.split 5 9 4 4 2 2 16 16 0 0 15 (Route.bc (Route.ab part422)) (Route.bc (Route.ab part422))))
private theorem part424 : Route 5 9 14 7 56 0 12 :=
  (Route.split 5 9 6 8 3 4 24 32 0 0 12 (Route.bc part417) (Route.bc part423))
private theorem part425 : Route 9 9 14 11 0 52 24 :=
  (Route.bc (Route.split 9 14 4 5 4 7 0 0 12 12 52 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part424))))
private theorem part426 : Route 9 14 17 21 0 45 42 :=
  (Route.split 9 14 8 9 10 11 0 0 21 24 42 (Route.bc (Route.ab part407)) (Route.bc part425))
private theorem part427 : Route 7 7 9 2 26 31 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 1 1 13 18 0 0 26 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part204)))))
private theorem part428 : Route 7 8 9 2 36 26 0 :=
  (Route.bc (Route.split 7 9 4 4 1 1 18 18 0 0 26 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part204))))
private theorem part429 : Route 7 9 15 4 67 0 24 :=
  (Route.split 7 9 7 8 2 2 31 36 0 0 24 (Route.bc (Route.ab part427)) (Route.bc part428))
private theorem part430 : Route 1 3 9 0 15 4 0 :=
  (Route.split 1 3 4 5 0 0 6 9 2 2 0 part4 part86)
private theorem part431 : Route 1 2 9 0 10 4 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 5 5 0 0 4 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12))))
private theorem part432 : Route 1 4 9 0 20 4 0 :=
  (Route.bc (Route.split 1 9 2 2 0 0 10 10 0 0 4 (Route.bc part431) (Route.bc part431)))
private theorem part433 : Route 1 7 9 0 35 4 0 :=
  (Route.bc (Route.split 1 9 3 4 0 0 15 20 0 0 4 (Route.bc part430) (Route.bc part432)))
private theorem part434 : Route 2 7 9 0 35 8 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 1 0 0 4 4 0 0 35 (Route.bc (Route.ab part433)) (Route.bc (Route.ab part433)))))
private theorem part435 : Route 1 3 4 0 9 1 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 3 6 0 0 1 (Route.bc (Route.ab part124)) (Route.bc part364)))
private theorem part436 : Route 2 3 4 0 9 2 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 1 1 0 0 9 (Route.bc (Route.ab part435)) (Route.bc (Route.ab part435)))))
private theorem part437 : Route 2 4 7 0 19 1 2 :=
  (Route.split 2 4 3 4 0 0 9 10 0 1 2 (Route.bc part436) part171)
private theorem part438 : Route 2 7 9 1 34 6 0 :=
  (Route.split 2 7 4 5 0 1 19 15 2 4 0 (Route.bc part437) (Route.bc part32))
private theorem part439 : Route 3 7 9 1 34 10 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 1 4 6 0 0 34 (Route.bc (Route.ab part433)) (Route.bc (Route.ab part438)))))
private theorem part440 : Route 5 7 9 1 34 18 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 0 1 8 10 0 0 34 (Route.bc (Route.ab part434)) (Route.bc (Route.ab part439)))))
private theorem part441 : Route 5 9 15 5 66 0 14 :=
  (Route.split 5 9 7 8 1 4 34 32 0 0 14 (Route.bc part440) (Route.bc part423))
private theorem part442 : Route 9 10 15 10 0 61 28 :=
  (Route.bc (Route.split 9 15 5 5 5 5 0 0 14 14 61 (Route.bc (Route.ab part441)) (Route.bc (Route.ab part441))))
private theorem part443 : Route 9 15 17 14 0 52 57 :=
  (Route.split 9 15 7 10 4 10 0 0 24 28 57 (Route.bc (Route.ab part429)) (Route.bc part442))
private theorem part444 : Route 9 17 29 35 0 99 31 :=
  (Route.split 9 17 14 15 21 14 0 0 42 57 31 (Route.bc part426) (Route.bc part443))
private theorem part445 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part110) part52)
private theorem part446 : Route 4 5 7 1 2 11 9 :=
  (Route.bc (Route.split 4 7 2 3 0 1 1 1 4 5 11 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part445))))
private theorem part447 : Route 5 7 9 3 28 17 0 :=
  (Route.split 5 7 4 5 1 2 11 17 9 8 0 (Route.bc (Route.ab part446)) (Route.bc (Route.ab part233)))
private theorem part448 : Route 1 5 9 0 20 5 0 :=
  (Route.bc (Route.split 1 9 2 3 0 0 8 12 0 0 5 (Route.bc part13) (Route.bc part9)))
private theorem part449 : Route 2 5 9 0 20 10 0 :=
  (Route.ab (Route.bc (Route.split 5 9 1 1 0 0 5 5 0 0 20 (Route.bc (Route.ab part448)) (Route.bc (Route.ab part448)))))
private theorem part450 : Route 4 5 9 0 20 20 0 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 0 0 10 10 0 0 20 (Route.bc (Route.ab part449)) (Route.bc (Route.ab part449)))))
private theorem part451 : Route 5 7 9 1 33 19 0 :=
  (Route.bc (Route.split 5 9 3 4 1 0 13 20 0 0 19 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part450))))
private theorem part452 : Route 5 9 14 4 61 0 16 :=
  (Route.split 5 9 7 7 3 1 28 33 0 0 16 (Route.bc part447) (Route.bc part451))
private theorem part453 : Route 9 9 14 7 0 58 29 :=
  (Route.bc (Route.split 9 14 4 5 3 4 0 0 13 16 58 (Route.bc (Route.ab part333)) (Route.bc (Route.ab part452))))
private theorem part454 : Route 9 14 17 15 0 52 50 :=
  (Route.split 9 14 8 9 8 7 0 0 23 29 50 (Route.bc (Route.ab part347)) (Route.bc part453))
private theorem part455 : Route 9 17 29 32 0 102 35 :=
  (Route.split 9 17 14 15 15 17 0 0 50 52 35 (Route.bc part454) (Route.bc part292))
private theorem part456 : Route 9 29 34 67 0 66 67 :=
  (Route.split 9 29 17 17 35 32 0 0 31 35 67 (Route.bc part444) (Route.bc part455))
private theorem part457 : Route 9 34 57 133 0 130 0 :=
  (Route.split 9 34 28 29 66 67 0 0 63 67 0 (Route.bc part295) (Route.bc part456))
private theorem part458 : Route 9 57 67 263 0 0 0 :=
  (Route.split 9 57 33 34 130 133 0 0 0 0 0 (Route.bc part383) (Route.bc part457))
theorem route_9_57_67 : Route 9 57 67 263 0 0 0 := part458
private theorem part459 : Route 7 9 9 4 32 0 28 :=
  (Route.split 7 9 2 7 1 3 7 25 0 0 28 (Route.bc (Route.ab part299)) (Route.bc part37))
private theorem part460 : Route 9 9 14 8 0 56 28 :=
  (Route.split 9 9 7 7 4 4 0 0 28 28 28 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part459)))
private theorem part461 : Route 9 14 17 17 0 50 47 :=
  (Route.split 9 14 8 9 9 8 0 0 22 28 47 (Route.bc (Route.ab part317)) (Route.bc part460))
private theorem part462 : Route 9 17 28 32 0 97 35 :=
  (Route.split 9 17 14 14 17 15 0 0 47 50 35 (Route.bc part461) (Route.bc part454))
private theorem part463 : Route 9 28 34 63 0 71 66 :=
  (Route.split 9 28 17 17 32 31 0 0 35 36 66 (Route.bc part462) (Route.bc part293))
private theorem part464 : Route 9 28 68 129 0 138 0 :=
  (Route.split 9 28 34 34 66 63 0 0 67 71 0 part295 part463)
private theorem part465 : Route 9 15 16 18 0 44 51 :=
  (Route.split 9 15 8 8 9 9 0 0 22 22 51 (Route.bc (Route.ab part225)) (Route.bc (Route.ab part225)))
private theorem part466 : Route 9 15 31 33 0 88 36 :=
  (Route.split 9 15 15 16 15 18 0 0 44 44 36 part226 part465)
private theorem part467 : Route 9 15 22 21 0 66 48 :=
  (Route.split 9 15 7 15 6 15 0 0 22 44 48 (Route.bc (Route.ab part206)) part226)
private theorem part468 : Route 9 15 37 36 0 110 33 :=
  (Route.split 9 15 15 22 15 21 0 0 44 66 33 part226 part467)
private theorem part469 : Route 9 15 68 69 0 198 0 :=
  (Route.split 9 15 31 37 33 36 0 0 88 110 0 part466 part468)
private theorem part470 : Route 9 30 68 138 0 129 0 :=
  (Route.bc (Route.split 9 68 15 15 69 69 0 0 0 0 129 (Route.bc part469) (Route.bc part469)))
private theorem part471 : Route 9 58 68 267 0 0 0 :=
  (Route.bc (Route.split 9 68 28 30 129 138 0 0 0 0 0 (Route.bc part464) (Route.bc part470)))
theorem route_9_58_68 : Route 9 58 68 267 0 0 0 := part471
private theorem part472 : Route 2 4 8 0 18 1 3 :=
  (Route.split 2 4 4 4 0 0 8 10 1 0 3 part81 part154)
private theorem part473 : Route 2 5 8 1 18 0 4 :=
  (Route.split 2 5 4 4 0 1 10 8 0 0 4 (Route.bc part31) (Route.bc part99))
private theorem part474 : Route 2 8 9 1 36 7 0 :=
  (Route.split 2 8 4 5 0 1 18 18 3 4 0 (Route.bc part472) (Route.bc part473))
private theorem part475 : Route 2 9 15 2 67 0 6 :=
  (Route.split 2 9 7 8 1 1 31 36 0 0 6 (Route.bc part299) (Route.bc part474))
private theorem part476 : Route 4 9 15 4 65 0 12 :=
  (Route.ab (Route.bc (Route.split 9 15 2 2 2 2 0 0 6 6 65 (Route.bc (Route.ab part475)) (Route.bc (Route.ab part475)))))
private theorem part477 : Route 8 9 15 8 61 0 24 :=
  (Route.ab (Route.bc (Route.split 9 15 4 4 4 4 0 0 12 12 61 (Route.bc (Route.ab part476)) (Route.bc (Route.ab part476)))))
private theorem part478 : Route 9 15 17 18 0 49 51 :=
  (Route.split 9 15 8 9 8 10 0 0 24 25 51 (Route.bc (Route.ab part477)) (Route.bc part258))
private theorem part479 : Route 9 17 30 35 0 103 32 :=
  (Route.split 9 17 15 15 17 18 0 0 52 51 32 (Route.bc part292) (Route.bc part478))
private theorem part480 : Route 9 17 59 67 0 205 0 :=
  (Route.split 9 17 29 30 32 35 0 0 102 103 0 part455 part479)
private theorem part481 : Route 9 34 59 134 0 138 0 :=
  (Route.bc (Route.split 9 59 17 17 67 67 0 0 0 0 138 (Route.bc part480) (Route.bc part480)))
private theorem part482 : Route 4 7 9 2 31 14 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 7 7 0 0 31 (Route.bc (Route.ab part350)) (Route.bc (Route.ab part350)))))
private theorem part483 : Route 1 3 5 1 6 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 3 3 0 0 1 (Route.bc (Route.ab part11)) (Route.bc part97)))
private theorem part484 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part5) (Route.bc part70))
private theorem part485 : Route 1 3 5 0 7 3 0 :=
  (Route.split 1 3 2 3 0 0 3 4 1 2 0 (Route.bc part3) (Route.bc part484))
private theorem part486 : Route 2 3 5 1 6 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 1 3 0 0 6 (Route.bc (Route.ab part483)) (Route.bc (Route.ab part485)))))
private theorem part487 : Route 2 5 5 1 11 0 4 :=
  (Route.split 2 5 2 3 0 1 5 6 0 0 4 (Route.bc part30) (Route.bc part486))
private theorem part488 : Route 2 5 9 1 19 8 0 :=
  (Route.split 2 5 4 5 0 1 8 11 4 4 0 (Route.bc part418) (Route.bc part487))
private theorem part489 : Route 4 5 9 1 19 18 0 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 0 8 10 0 0 19 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part449)))))
private theorem part490 : Route 5 7 9 2 31 18 0 :=
  (Route.bc (Route.split 5 9 3 4 1 1 13 18 0 0 18 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part489))))
private theorem part491 : Route 7 9 9 4 32 0 29 :=
  (Route.split 7 9 4 5 2 2 14 18 0 0 29 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part490)))
private theorem part492 : Route 9 9 14 8 0 57 28 :=
  (Route.split 9 9 7 7 4 4 0 0 28 29 28 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part491)))
private theorem part493 : Route 9 14 18 17 0 54 48 :=
  (Route.split 9 14 9 9 9 8 0 0 26 28 48 (Route.bc part379) (Route.bc part492))
private theorem part494 : Route 8 9 9 4 32 0 33 :=
  (Route.split 8 9 2 7 1 3 7 25 0 0 33 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part205)))
private theorem part495 : Route 9 9 15 8 0 61 28 :=
  (Route.split 9 9 7 8 4 4 0 0 28 33 28 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part494)))
private theorem part496 : Route 9 15 18 18 0 53 51 :=
  (Route.split 9 15 9 9 10 8 0 0 25 28 51 (Route.bc part258) (Route.bc part495))
private theorem part497 : Route 9 18 29 35 0 99 36 :=
  (Route.split 9 18 14 15 17 18 0 0 48 51 36 (Route.bc part493) (Route.bc part496))
private theorem part498 : Route 9 18 30 36 0 102 35 :=
  (Route.split 9 18 15 15 18 18 0 0 51 51 35 (Route.bc part496) (Route.bc part496))
private theorem part499 : Route 9 18 59 71 0 201 0 :=
  (Route.split 9 18 29 30 35 36 0 0 99 102 0 part497 part498)
private theorem part500 : Route 9 35 59 138 0 134 0 :=
  (Route.bc (Route.split 9 59 17 18 67 71 0 0 0 0 134 (Route.bc part480) (Route.bc part499)))
private theorem part501 : Route 9 59 69 272 0 0 0 :=
  (Route.split 9 59 34 35 134 138 0 0 0 0 0 (Route.bc part481) (Route.bc part500))
theorem route_9_59_69 : Route 9 59 69 272 0 0 0 := part501
private theorem part502 : Route 9 16 30 32 0 106 31 :=
  (Route.split 9 16 15 15 16 16 0 0 53 53 31 (Route.bc part357) (Route.bc part357))
private theorem part503 : Route 2 3 9 0 12 10 0 :=
  (Route.ab (Route.bc (Route.split 3 9 1 1 0 0 5 5 0 0 12 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9)))))
private theorem part504 : Route 3 4 9 0 20 12 0 :=
  (Route.bc (Route.split 3 9 2 2 0 0 10 10 0 0 12 (Route.bc (Route.ab part503)) (Route.bc (Route.ab part503))))
private theorem part505 : Route 3 7 9 0 35 12 0 :=
  (Route.bc (Route.split 3 9 3 4 0 0 15 20 0 0 12 (Route.bc (Route.ab part113)) (Route.bc part504)))
private theorem part506 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part65) (Route.bc part28))
private theorem part507 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part413)))
private theorem part508 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 2 5 6 3 1 (Route.bc (Route.ab part507)) (Route.bc (Route.ab (Route.bc part128))))
private theorem part509 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part506)) (Route.bc (Route.ab part508))))
private theorem part510 : Route 3 6 7 2 19 1 5 :=
  (Route.split 3 6 2 5 1 1 5 14 0 1 5 (Route.bc (Route.ab part506)) (Route.bc part509))
private theorem part511 : Route 3 7 9 3 25 9 0 :=
  (Route.split 3 7 3 6 1 2 6 19 4 5 0 (Route.bc (Route.ab part133)) (Route.bc part510))
private theorem part512 : Route 3 9 14 3 60 0 9 :=
  (Route.split 3 9 7 7 0 3 35 25 0 0 9 (Route.bc part505) (Route.bc part511))
private theorem part513 : Route 5 9 14 5 58 0 15 :=
  (Route.ab (Route.bc (Route.split 9 14 2 3 2 3 0 0 6 9 58 (Route.bc (Route.ab part393)) (Route.bc (Route.ab part512)))))
private theorem part514 : Route 9 10 14 10 0 53 30 :=
  (Route.bc (Route.split 9 14 5 5 5 5 0 0 15 15 53 (Route.bc (Route.ab part513)) (Route.bc (Route.ab part513))))
private theorem part515 : Route 9 14 19 21 0 54 42 :=
  (Route.split 9 14 9 10 11 10 0 0 24 30 42 (Route.bc part425) (Route.bc part514))
private theorem part516 : Route 2 8 8 1 4 6 7 :=
  (Route.bc (Route.split 2 8 4 4 0 1 2 2 4 3 6 (Route.bc part285) (Route.bc part304)))
private theorem part517 : Route 4 8 8 2 3 13 13 :=
  (Route.ab (Route.bc (Route.split 8 8 2 2 1 1 6 7 7 6 3 (Route.bc (Route.ab part516)) (Route.bc (Route.ab (Route.bc part516))))))
private theorem part518 : Route 3 4 8 0 16 0 6 :=
  (Route.split 3 4 4 4 0 0 8 8 0 0 6 part135 part135)
private theorem part519 : Route 4 8 8 2 1 13 14 :=
  (Route.split 4 8 3 5 0 2 0 1 6 7 14 (Route.bc (Route.ab part518)) (Route.bc part212))
private theorem part520 : Route 4 8 16 4 4 27 11 :=
  (Route.split 4 8 8 8 2 2 3 1 13 14 11 part517 (Route.bc part519))
private theorem part521 : Route 4 5 8 1 21 1 7 :=
  (Route.bc (Route.split 4 8 2 3 0 1 7 14 4 3 1 (Route.bc (Route.ab part285)) (Route.bc (Route.ab part248))))
private theorem part522 : Route 5 8 8 2 2 14 20 :=
  (Route.split 5 8 4 4 1 1 1 1 7 7 20 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part521)))
private theorem part523 : Route 5 8 16 4 4 40 12 :=
  (Route.split 5 8 8 8 2 2 2 2 20 20 12 (Route.bc part522) (Route.bc part522))
private theorem part524 : Route 8 9 16 8 67 0 23 :=
  (Route.bc (Route.split 8 16 4 5 4 4 27 40 11 12 0 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part523))))
private theorem part525 : Route 2 2 8 1 0 7 1 :=
  (Route.split 2 2 4 4 0 1 0 0 4 3 1 part137 part59)
private theorem part526 : Route 2 2 16 1 1 14 1 :=
  (Route.split 2 2 8 8 1 0 0 1 7 7 1 part525 part236)
private theorem part527 : Route 2 2 16 0 1 15 2 :=
  (Route.split 2 2 7 9 0 0 0 1 7 8 2 part320 part242)
private theorem part528 : Route 2 4 16 1 2 14 3 :=
  (Route.bc (Route.split 2 16 2 2 1 0 1 1 1 2 14 (Route.bc part526) (Route.bc part527)))
private theorem part529 : Route 4 4 16 2 1 28 6 :=
  (Route.ab (Route.bc (Route.split 4 16 2 2 1 1 14 14 3 3 1 (Route.bc (Route.ab part528)) (Route.bc (Route.ab part528)))))
private theorem part530 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part309)) (Route.bc (Route.ab part309))))
private theorem part531 : Route 4 4 5 0 8 12 0 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 4 0 0 12 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part530))))
private theorem part532 : Route 4 5 8 0 23 1 8 :=
  (Route.split 4 5 4 4 0 0 12 11 0 1 8 (Route.bc (Route.ab part531)) (Route.bc (Route.ab part330)))
private theorem part533 : Route 4 5 16 1 44 2 7 :=
  (Route.split 4 5 8 8 1 0 21 23 1 1 7 part521 part532)
private theorem part534 : Route 4 9 16 3 72 0 13 :=
  (Route.bc (Route.split 4 16 4 5 2 1 28 44 6 7 0 (Route.bc (Route.ab part529)) (Route.bc part533)))
private theorem part535 : Route 7 9 16 5 70 0 23 :=
  (Route.split 7 9 8 8 2 3 36 34 0 0 23 (Route.bc part428) (Route.bc part205))
private theorem part536 : Route 9 11 16 8 0 67 36 :=
  (Route.bc (Route.split 9 16 4 7 3 5 0 0 13 23 67 (Route.bc (Route.ab part534)) (Route.bc (Route.ab part535))))
private theorem part537 : Route 9 16 19 16 0 59 59 :=
  (Route.split 9 16 8 11 8 8 0 0 23 36 59 (Route.bc (Route.ab part524)) (Route.bc part536))
private theorem part538 : Route 9 19 30 37 0 101 38 :=
  (Route.split 9 19 14 16 21 16 0 0 42 59 38 (Route.bc part515) (Route.bc part537))
private theorem part539 : Route 9 30 35 69 0 69 69 :=
  (Route.split 9 30 16 19 32 37 0 0 31 38 69 (Route.bc part502) (Route.bc part538))
private theorem part540 : Route 9 30 70 138 0 138 0 :=
  (Route.split 9 30 35 35 69 69 0 0 69 69 0 part539 part539)
private theorem part541 : Route 9 60 70 276 0 0 0 :=
  (Route.bc (Route.split 9 70 30 30 138 138 0 0 0 0 0 (Route.bc part540) (Route.bc part540)))
theorem route_9_60_70 : Route 9 60 70 276 0 0 0 := part541
private theorem part542 : Route 4 8 9 2 3 14 14 :=
  (Route.ab (Route.bc (Route.split 8 9 2 2 1 1 7 7 7 7 3 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part246)))))
private theorem part543 : Route 2 2 3 0 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 2 0 0 3 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70)))))
private theorem part544 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part68 (Route.ab part94))
private theorem part545 : Route 1 2 3 1 3 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 2 0 0 1 (Route.bc part544) (Route.bc part69)))
private theorem part546 : Route 1 3 3 1 4 0 1 :=
  (Route.split 1 3 1 2 0 1 1 3 0 0 1 (Route.bc part5) (Route.bc part545))
private theorem part547 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part69) (Route.bc part70))
private theorem part548 : Route 2 3 3 1 4 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 4 (Route.bc (Route.ab part546)) (Route.bc (Route.ab part547)))))
private theorem part549 : Route 2 3 5 1 7 0 3 :=
  (Route.split 2 3 2 3 0 1 3 4 0 0 3 (Route.bc part543) part548)
private theorem part550 : Route 2 3 9 1 11 0 3 :=
  (Route.split 2 3 4 5 0 1 4 7 0 0 3 part147 part549)
private theorem part551 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part63 part218)
private theorem part552 : Route 3 4 9 1 1 11 6 :=
  (Route.bc (Route.split 3 9 2 2 1 0 0 1 3 3 11 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part551))))
private theorem part553 : Route 4 5 9 1 19 1 10 :=
  (Route.bc (Route.split 4 9 2 3 0 1 8 11 4 6 1 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part552))))
private theorem part554 : Route 2 2 3 1 2 2 0 :=
  (Route.bc (Route.split 2 3 1 1 0 1 2 0 0 0 2 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part26))))
private theorem part555 : Route 2 3 4 1 5 0 2 :=
  (Route.split 2 3 2 2 0 1 3 2 0 0 2 (Route.bc part27) (Route.bc part554))
private theorem part556 : Route 2 3 9 1 11 1 2 :=
  (Route.split 2 3 4 5 1 0 5 6 0 1 2 part555 part218)
private theorem part557 : Route 3 4 9 1 2 11 5 :=
  (Route.bc (Route.split 3 9 2 2 1 0 1 1 2 3 11 (Route.bc (Route.ab part556)) (Route.bc (Route.ab part551))))
private theorem part558 : Route 4 5 9 2 18 1 8 :=
  (Route.bc (Route.split 4 9 2 3 1 1 7 11 3 5 1 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part557))))
private theorem part559 : Route 5 8 9 3 2 17 18 :=
  (Route.bc (Route.split 5 9 4 4 1 2 1 1 10 8 17 (Route.bc (Route.ab part553)) (Route.bc (Route.ab part558))))
private theorem part560 : Route 8 9 9 5 31 0 32 :=
  (Route.bc (Route.split 8 9 4 5 2 3 14 17 14 18 0 (Route.bc (Route.ab part542)) (Route.bc (Route.ab part559))))
private theorem part561 : Route 9 9 15 9 0 60 27 :=
  (Route.split 9 9 7 8 4 5 0 0 28 32 27 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part560)))
private theorem part562 : Route 9 15 18 17 0 55 52 :=
  (Route.split 9 15 9 9 9 8 0 0 27 28 52 (Route.bc part561) (Route.bc part495))
private theorem part563 : Route 9 15 35 34 0 105 35 :=
  (Route.split 9 15 17 18 17 17 0 0 50 55 35 part292 part562)
private theorem part564 : Route 9 30 35 68 0 71 70 :=
  (Route.bc (Route.split 9 35 15 15 34 34 0 0 35 35 71 (Route.bc part563) (Route.bc part563)))
private theorem part565 : Route 4 8 9 2 35 14 0 :=
  (Route.ab (Route.bc (Route.split 8 9 2 2 1 1 7 7 0 0 35 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part474)))))
private theorem part566 : Route 8 8 9 4 28 33 0 :=
  (Route.bc (Route.split 8 9 4 4 2 2 14 14 0 0 33 (Route.bc (Route.ab part565)) (Route.bc (Route.ab part565))))
private theorem part567 : Route 8 9 17 9 58 0 28 :=
  (Route.split 8 9 8 9 4 5 28 30 0 0 28 (Route.bc part566) part257)
private theorem part568 : Route 8 9 18 10 62 0 27 :=
  (Route.split 8 9 9 9 5 5 31 31 0 0 27 part560 part560)
private theorem part569 : Route 8 9 35 19 120 0 18 :=
  (Route.split 8 9 17 18 9 10 58 62 0 0 18 part567 part568)
private theorem part570 : Route 8 9 18 9 63 0 28 :=
  (Route.split 8 9 9 9 5 4 31 32 0 0 28 part560 part494)
private theorem part571 : Route 8 9 35 18 121 0 19 :=
  (Route.split 8 9 17 18 9 9 58 63 0 0 19 part567 part570)
private theorem part572 : Route 9 16 35 37 0 102 37 :=
  (Route.bc (Route.split 9 35 8 8 19 18 0 0 18 19 102 (Route.bc (Route.ab part569)) (Route.bc (Route.ab part571))))
private theorem part573 : Route 9 31 35 71 0 68 72 :=
  (Route.bc (Route.split 9 35 15 16 34 37 0 0 35 37 68 (Route.bc part563) (Route.bc part572)))
private theorem part574 : Route 9 35 61 139 0 142 0 :=
  (Route.split 9 35 30 31 68 71 0 0 70 72 0 (Route.bc part564) (Route.bc part573))
private theorem part575 : Route 3 9 11 2 41 0 12 :=
  (Route.split 3 9 4 7 1 1 14 27 0 0 12 (Route.bc part90) (Route.bc part34))
private theorem part576 : Route 3 9 18 3 68 0 11 :=
  (Route.split 3 9 7 11 1 2 27 41 0 0 11 (Route.bc part34) part575)
private theorem part577 : Route 6 9 18 6 65 0 22 :=
  (Route.ab (Route.bc (Route.split 9 18 3 3 3 3 0 0 11 11 65 (Route.bc (Route.ab part576)) (Route.bc (Route.ab part576)))))
private theorem part578 : Route 9 9 18 9 0 62 33 :=
  (Route.bc (Route.split 9 18 3 6 3 6 0 0 11 22 62 (Route.bc (Route.ab part576)) (Route.bc (Route.ab part577))))
private theorem part579 : Route 9 15 18 15 0 56 55 :=
  (Route.bc (Route.split 9 18 6 9 6 9 0 0 22 33 56 (Route.bc (Route.ab part577)) (Route.bc part578)))
private theorem part580 : Route 9 18 30 33 0 106 38 :=
  (Route.split 9 18 15 15 15 18 0 0 55 51 38 (Route.bc part579) (Route.bc part496))
private theorem part581 : Route 8 9 18 9 62 0 28 :=
  (Route.split 8 9 9 9 5 4 30 32 0 0 28 part257 part494)
private theorem part582 : Route 2 6 8 2 3 5 4 :=
  (Route.bc (Route.split 2 8 2 4 1 1 1 2 1 3 5 (Route.bc part303) (Route.bc part304)))
private theorem part583 : Route 2 6 8 1 4 7 4 :=
  (Route.split 2 6 4 4 1 0 2 2 3 4 4 (Route.bc part183) (Route.bc part177))
private theorem part584 : Route 4 6 8 3 2 12 8 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 2 1 5 7 4 4 2 (Route.bc (Route.ab part582)) (Route.bc (Route.ab part583)))))
private theorem part585 : Route 4 8 10 5 4 13 10 :=
  (Route.split 4 8 4 6 2 3 2 2 5 8 10 (Route.bc part402) (Route.bc part584))
private theorem part586 : Route 4 8 18 7 7 26 8 :=
  (Route.split 4 8 8 10 2 5 3 4 13 13 8 part517 part585)
private theorem part587 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 4 3 1 2 1 (Route.bc (Route.ab part168)) (Route.bc part131))
private theorem part588 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part587) (Route.bc part530))
private theorem part589 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part588)))))
private theorem part590 : Route 4 5 8 2 18 2 6 :=
  (Route.split 4 5 4 4 1 1 9 9 1 1 6 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part307)))
private theorem part591 : Route 5 8 8 3 3 14 17 :=
  (Route.split 5 8 4 4 1 2 1 2 8 6 17 (Route.bc (Route.ab part589)) (Route.bc (Route.ab part590)))
private theorem part592 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part208 part208)
private theorem part593 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 5 5 1 0 6 6 0 1 2 part419 part218)
private theorem part594 : Route 2 5 10 1 20 1 4 :=
  (Route.bc (Route.split 2 10 2 3 0 1 8 12 2 2 1 (Route.bc (Route.ab part592)) (Route.bc part593)))
private theorem part595 : Route 4 5 10 2 19 2 8 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 1 1 1 1 4 4 19 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part594)))))
private theorem part596 : Route 5 8 10 4 4 17 16 :=
  (Route.bc (Route.split 5 10 4 4 2 2 2 2 8 8 17 (Route.bc (Route.ab part595)) (Route.bc (Route.ab part595))))
private theorem part597 : Route 5 8 18 7 7 31 13 :=
  (Route.split 5 8 8 10 3 4 3 4 14 17 13 part591 part596)
private theorem part598 : Route 8 9 18 14 57 0 21 :=
  (Route.bc (Route.split 8 18 4 5 7 7 26 31 8 13 0 (Route.bc (Route.ab part586)) (Route.bc (Route.ab part597))))
private theorem part599 : Route 9 16 18 23 0 48 49 :=
  (Route.bc (Route.split 9 18 8 8 9 14 0 0 28 21 48 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part598))))
private theorem part600 : Route 9 18 31 38 0 104 33 :=
  (Route.split 9 18 15 16 15 23 0 0 55 49 33 (Route.bc part579) (Route.bc part599))
private theorem part601 : Route 9 18 61 71 0 210 0 :=
  (Route.split 9 18 30 31 33 38 0 0 106 104 0 part580 part600)
private theorem part602 : Route 9 36 61 142 0 139 0 :=
  (Route.bc (Route.split 9 61 18 18 71 71 0 0 0 0 139 (Route.bc part601) (Route.bc part601)))
private theorem part603 : Route 9 61 71 281 0 0 0 :=
  (Route.split 9 61 35 36 139 142 0 0 0 0 0 (Route.bc part574) (Route.bc part602))
theorem route_9_61_71 : Route 9 61 71 281 0 0 0 := part603

end RectangularH3.SplitRoute26
