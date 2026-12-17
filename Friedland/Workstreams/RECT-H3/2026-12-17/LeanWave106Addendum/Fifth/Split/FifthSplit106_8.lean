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
private theorem part3 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part4 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part3) (Route.bc part3))
private theorem part5 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part6 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part7 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part8 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part9 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part8)
private theorem part10 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part9) (Route.bc part1))
private theorem part11 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part2)))
private theorem part12 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part11))
private theorem part13 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part7)) (Route.bc part12))
private theorem part14 : Route 2 4 5 1 9 2 1 :=
  (Route.split 2 4 2 3 0 1 4 5 1 1 1 (Route.bc (Route.ab part4)) (Route.bc part13))
private theorem part15 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part16 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part15 part1)
private theorem part17 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part16) (Route.bc part16)))
private theorem part18 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part4))))
private theorem part19 : Route 2 4 5 0 11 2 2 :=
  (Route.split 2 4 2 3 0 0 4 7 1 1 2 (Route.bc (Route.ab part4)) (Route.bc part18))
private theorem part20 : Route 2 4 10 1 20 4 1 :=
  (Route.split 2 4 5 5 1 0 9 11 2 2 1 part14 part19)
private theorem part21 : Route 2 8 10 2 40 3 2 :=
  (Route.bc (Route.split 2 10 4 4 1 1 20 20 1 1 3 (Route.bc part20) (Route.bc part20)))
private theorem part22 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 1 0 0 1 1 1 1 part11 part3)
private theorem part23 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part3)
private theorem part25 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 0 1 1 1 2 1 1 part24 part12)
private theorem part26 : Route 2 2 6 0 3 6 1 :=
  (Route.split 2 2 2 4 0 0 1 2 2 4 1 (Route.bc part3) part4)
private theorem part27 : Route 2 4 6 1 9 2 2 :=
  (Route.bc (Route.split 2 6 2 2 1 0 3 6 1 1 2 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part26))))
private theorem part28 : Route 2 4 10 2 15 3 1 :=
  (Route.split 2 4 4 6 1 1 6 9 1 2 1 part23 part27)
private theorem part29 : Route 2 8 10 3 35 2 2 :=
  (Route.bc (Route.split 2 10 4 4 2 1 15 20 1 1 2 (Route.bc part28) (Route.bc part20)))
private theorem part30 : Route 2 10 16 5 75 4 0 :=
  (Route.split 2 10 8 8 2 3 40 35 2 2 0 (Route.bc part21) (Route.bc part29))
private theorem part31 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17)))))
private theorem part32 : Route 2 4 5 1 11 1 1 :=
  (Route.split 2 4 2 3 0 1 6 5 0 1 1 (Route.bc (Route.ab part31)) (Route.bc part13))
private theorem part33 : Route 2 4 10 1 22 3 1 :=
  (Route.split 2 4 5 5 1 0 11 11 1 2 1 part32 part19)
private theorem part34 : Route 2 8 10 2 44 2 2 :=
  (Route.bc (Route.split 2 10 4 4 1 1 22 22 1 1 2 (Route.bc part33) (Route.bc part33)))
private theorem part35 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part3) (Route.ab (Route.bc part3)))
private theorem part36 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part15) (Route.bc part15))
private theorem part37 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part38 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part36)) part37)
private theorem part39 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part35) (Route.bc (Route.ab part38)))
private theorem part40 : Route 2 4 10 1 17 3 2 :=
  (Route.split 2 4 4 6 0 1 8 9 1 2 2 part39 part27)
private theorem part41 : Route 2 8 10 2 39 2 3 :=
  (Route.bc (Route.split 2 10 4 4 1 1 17 22 2 1 2 (Route.bc part40) (Route.bc part33)))
private theorem part42 : Route 2 10 16 4 83 5 0 :=
  (Route.split 2 10 8 8 2 2 44 39 2 3 0 (Route.bc part34) (Route.bc part41))
private theorem part43 : Route 2 16 20 9 158 0 0 :=
  (Route.split 2 16 10 10 5 4 75 83 0 0 0 (Route.bc part30) (Route.bc part42))
private theorem part44 : Route 4 16 20 18 149 0 0 :=
  (Route.ab (Route.bc (Route.split 16 20 2 2 9 9 0 0 0 0 149 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))))
private theorem part45 : Route 8 16 20 36 131 0 0 :=
  (Route.ab (Route.bc (Route.split 16 20 4 4 18 18 0 0 0 0 131 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part44)))))
private theorem part46 : Route 4 4 10 2 6 21 2 :=
  (Route.bc (Route.split 4 10 2 2 1 1 3 3 1 1 21 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33))))
private theorem part47 : Route 4 6 10 3 9 20 3 :=
  (Route.bc (Route.split 4 10 2 4 1 2 3 6 1 2 20 (Route.bc (Route.ab part33)) (Route.bc part46)))
private theorem part48 : Route 4 10 10 5 15 5 18 :=
  (Route.split 4 10 4 6 2 3 6 9 2 3 18 (Route.bc part46) (Route.bc part47))
private theorem part49 : Route 4 4 10 2 8 19 2 :=
  (Route.bc (Route.split 4 10 2 2 1 1 4 4 1 1 19 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20))))
private theorem part50 : Route 4 6 10 3 12 18 3 :=
  (Route.bc (Route.split 4 10 2 4 1 2 4 8 1 2 18 (Route.bc (Route.ab part20)) (Route.bc part49)))
private theorem part51 : Route 4 10 10 5 20 5 16 :=
  (Route.split 4 10 4 6 2 3 8 12 2 3 16 (Route.bc part49) (Route.bc part50))
private theorem part52 : Route 4 10 20 10 35 34 0 :=
  (Route.split 4 10 10 10 5 5 15 20 18 16 0 (Route.bc part48) (Route.bc part51))
private theorem part53 : Route 2 4 20 3 32 6 0 :=
  (Route.split 2 4 10 10 2 1 15 17 3 3 0 part28 part40)
private theorem part54 : Route 4 4 20 6 12 29 0 :=
  (Route.bc (Route.split 4 20 2 2 3 3 6 6 0 0 29 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part53))))
private theorem part55 : Route 4 6 20 9 18 26 0 :=
  (Route.bc (Route.split 4 20 2 4 3 6 6 12 0 0 26 (Route.bc (Route.ab part53)) (Route.bc part54)))
private theorem part56 : Route 4 10 20 15 30 20 0 :=
  (Route.bc (Route.split 4 20 4 6 6 9 12 18 0 0 20 (Route.bc part54) (Route.bc part55)))
private theorem part57 : Route 8 10 20 25 20 54 0 :=
  (Route.ab (Route.bc (Route.split 10 20 4 4 10 15 34 20 0 0 20 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part56)))))
private theorem part58 : Route 8 10 20 20 25 68 0 :=
  (Route.ab (Route.bc (Route.split 10 20 4 4 10 10 34 34 0 0 25 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part52)))))
private theorem part59 : Route 10 16 20 45 122 0 0 :=
  (Route.bc (Route.split 10 20 8 8 25 20 54 68 0 0 0 (Route.bc (Route.ab part57)) (Route.bc (Route.ab part58))))
private theorem part60 : Route 16 18 20 81 0 86 0 :=
  (Route.bc (Route.split 16 20 8 10 36 45 0 0 0 0 86 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part59))))
private theorem part61 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part3 part24)
private theorem part62 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part63 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part62))))
private theorem part64 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part62)) (Route.bc part37))
private theorem part65 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part63) part64)
private theorem part66 : Route 2 5 5 0 5 3 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 2 3 2 3 3 (Route.bc part61) (Route.bc part65)))
private theorem part67 : Route 2 2 3 1 0 2 1 :=
  (Route.split 2 2 1 2 0 1 0 0 1 1 1 (Route.bc (Route.ab part2)) part11)
private theorem part68 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part37) (Route.bc part67))
private theorem part69 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 1 4 0 1 0 3 1 1 2 (Route.bc (Route.ab part62)) part68)
private theorem part70 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part61) (Route.bc part69)))
private theorem part71 : Route 2 5 10 1 10 9 2 :=
  (Route.split 2 5 5 5 0 1 5 5 5 4 2 (Route.bc part66) (Route.bc part70))
private theorem part72 : Route 2 5 10 2 10 8 1 :=
  (Route.split 2 5 5 5 1 1 5 5 4 4 1 (Route.bc part70) (Route.bc part70))
private theorem part73 : Route 2 5 20 3 20 17 0 :=
  (Route.split 2 5 10 10 1 2 10 10 9 8 0 part71 part72)
private theorem part74 : Route 4 5 20 6 17 34 0 :=
  (Route.ab (Route.bc (Route.split 5 20 2 2 3 3 17 17 0 0 17 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part73)))))
private theorem part75 : Route 2 4 20 2 42 7 0 :=
  (Route.split 2 4 10 10 1 1 20 22 4 3 0 part20 part33)
private theorem part76 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part5) (Route.bc part5)))
private theorem part77 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part5) (Route.bc part76))
private theorem part78 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part77)) (Route.bc (Route.ab (Route.bc part77))))))
private theorem part79 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part64)))
private theorem part80 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part16) (Route.bc part17)))
private theorem part81 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part80)))))
private theorem part82 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 1 0 1 1 1 2 1 (Route.bc part12) (Route.bc part24))
private theorem part83 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part81)) (Route.bc (Route.ab part82)))
private theorem part84 : Route 3 4 7 1 14 4 2 :=
  (Route.split 3 4 3 4 0 1 5 9 3 1 2 (Route.bc (Route.ab part79)) part83)
private theorem part85 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part86 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part85)))
private theorem part87 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part86)))
private theorem part88 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part87)
private theorem part89 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part88))))
private theorem part90 : Route 2 3 3 0 2 1 4 :=
  (Route.split 2 3 1 2 0 0 1 1 0 1 4 (Route.bc (Route.ab part6)) (Route.bc part89))
private theorem part91 : Route 2 3 6 0 4 8 1 :=
  (Route.split 2 3 3 3 0 0 2 2 4 4 1 (Route.bc part90) (Route.bc part90))
private theorem part92 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part24) part82)
private theorem part93 : Route 3 4 6 1 13 3 2 :=
  (Route.bc (Route.split 3 6 2 2 0 1 8 5 1 1 3 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part92))))
private theorem part94 : Route 3 4 13 2 27 7 1 :=
  (Route.split 3 4 6 7 1 1 13 14 3 4 1 part93 part84)
private theorem part95 : Route 3 4 20 3 41 11 0 :=
  (Route.split 3 4 7 13 1 2 14 27 4 7 0 part84 part94)
private theorem part96 : Route 4 5 20 5 18 39 0 :=
  (Route.bc (Route.split 4 20 2 3 2 3 7 11 0 0 39 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part95))))
private theorem part97 : Route 5 8 20 11 73 12 0 :=
  (Route.bc (Route.split 5 20 4 4 6 5 34 39 0 0 12 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part96))))
private theorem part98 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part15 part5)
private theorem part99 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part98) (Route.bc part98)))
private theorem part100 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part85)
private theorem part101 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part85 part100)
private theorem part102 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part101) (Route.bc part5)))
private theorem part103 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 1 part85 (Route.ab part85))
private theorem part104 : Route 1 1 3 0 1 2 1 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 1 part85 part103)
private theorem part105 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 0 1 0 0 1 0 0 part85 part8)
private theorem part106 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part105)
private theorem part107 : Route 1 2 3 1 1 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 0 1 0 1 (Route.bc part104) (Route.bc part106)))
private theorem part108 : Route 1 3 3 1 2 1 2 :=
  (Route.bc (Route.split 1 3 1 2 0 1 1 1 1 1 1 (Route.bc part104) (Route.bc part107)))
private theorem part109 : Route 1 3 5 1 3 3 1 :=
  (Route.split 1 3 2 3 0 1 1 2 1 2 1 (Route.bc part102) (Route.bc part108))
private theorem part110 : Route 1 5 5 1 5 1 3 :=
  (Route.split 1 5 2 3 0 1 2 3 0 1 3 (Route.bc part99) (Route.bc part109))
private theorem part111 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part112 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part103)
private theorem part113 : Route 1 1 5 0 1 1 1 :=
  (Route.split 1 1 2 3 0 0 0 1 0 1 1 part111 part112)
private theorem part114 : Route 1 2 5 0 2 1 2 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 1 1 1 (Route.bc part113) (Route.bc part113)))
private theorem part115 : Route 1 3 3 0 2 1 2 :=
  (Route.split 1 3 1 2 0 0 1 1 0 1 2 (Route.bc part5) (Route.bc part102))
private theorem part116 : Route 1 3 5 0 4 1 2 :=
  (Route.split 1 3 2 3 0 0 2 2 0 1 2 (Route.bc part76) part115)
private theorem part117 : Route 1 5 5 0 6 1 4 :=
  (Route.bc (Route.split 1 5 2 3 0 0 2 4 2 2 1 (Route.bc part114) (Route.bc part116)))
private theorem part118 : Route 2 5 5 1 5 2 7 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 1 0 1 1 3 4 5 (Route.bc (Route.ab part110)) (Route.bc (Route.ab part117)))))
private theorem part119 : Route 2 5 10 2 10 11 1 :=
  (Route.split 2 5 5 5 1 1 5 5 4 7 1 (Route.bc part70) (Route.bc part118))
private theorem part120 : Route 2 5 20 3 20 20 0 :=
  (Route.split 2 5 10 10 2 1 10 10 11 9 0 part119 part71)
private theorem part121 : Route 4 5 20 6 17 37 0 :=
  (Route.ab (Route.bc (Route.split 5 20 2 2 3 3 17 20 0 0 17 (Route.bc (Route.ab part73)) (Route.bc (Route.ab part120)))))
private theorem part122 : Route 5 8 20 12 71 11 0 :=
  (Route.bc (Route.split 5 20 4 4 6 6 34 37 0 0 11 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part121))))
private theorem part123 : Route 5 16 20 23 144 0 0 :=
  (Route.bc (Route.split 5 20 8 8 11 12 73 71 0 0 0 (Route.bc part97) (Route.bc part122)))
private theorem part124 : Route 9 16 20 41 126 0 0 :=
  (Route.ab (Route.bc (Route.split 16 20 4 5 18 23 0 0 0 0 126 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part123)))))
private theorem part125 : Route 16 19 20 86 0 81 0 :=
  (Route.bc (Route.split 16 20 9 10 41 45 0 0 0 0 81 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part59))))
private theorem part126 : Route 16 20 37 167 0 0 0 :=
  (Route.split 16 20 18 19 81 86 0 0 0 0 0 (Route.bc part60) (Route.bc part125))
theorem route_16_20_37 : Route 16 20 37 167 0 0 0 := part126
private theorem part127 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part3 part3)
private theorem part128 : Route 2 4 4 1 4 1 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 2 2 2 1 1 (Route.bc part127) (Route.bc (Route.ab part22))))
private theorem part129 : Route 4 4 4 2 2 3 6 :=
  (Route.bc (Route.split 4 4 2 2 1 1 1 1 3 3 3 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part128))))
private theorem part130 : Route 2 4 6 0 12 3 2 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 1 1 3 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part26))))
private theorem part131 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part38)) part23)
private theorem part132 : Route 4 4 6 1 4 11 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 3 1 2 2 11 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part131))))
private theorem part133 : Route 4 4 10 3 6 17 2 :=
  (Route.split 4 4 4 6 2 1 2 4 6 11 2 (Route.bc part129) part132)
private theorem part134 : Route 4 4 5 0 4 11 4 :=
  (Route.bc (Route.split 4 5 2 2 0 0 2 2 2 2 11 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19))))
private theorem part135 : Route 2 4 4 0 4 2 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 2 2 2 2 2 (Route.bc part127) (Route.bc part127)))
private theorem part136 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part10)
private theorem part137 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part6) (Route.bc part136))
private theorem part138 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part137)))))
private theorem part139 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part138)))
private theorem part140 : Route 4 4 5 2 3 9 2 :=
  (Route.split 4 4 2 3 0 2 2 1 4 5 2 (Route.bc (Route.ab part135)) (Route.bc (Route.ab part139)))
private theorem part141 : Route 4 4 10 2 7 20 2 :=
  (Route.split 4 4 5 5 0 2 4 3 11 9 2 part134 part140)
private theorem part142 : Route 4 8 10 5 37 4 4 :=
  (Route.bc (Route.split 4 10 4 4 3 2 17 20 2 2 4 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part141))))
private theorem part143 : Route 4 5 5 2 4 4 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 2 2 4 4 4 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70)))))
private theorem part144 : Route 5 5 8 4 8 16 2 :=
  (Route.split 5 5 4 4 2 2 4 4 8 8 2 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part143)))
private theorem part145 : Route 2 4 5 0 6 2 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 3 3 2 2 2 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part61))))
private theorem part146 : Route 2 5 8 0 12 8 2 :=
  (Route.split 2 5 4 4 0 0 6 6 4 4 2 (Route.bc part145) (Route.bc part145))
private theorem part147 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part5)) (Route.bc part6))
private theorem part148 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part147)) (Route.bc (Route.ab (Route.bc part147))))))
private theorem part149 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part148)))
private theorem part150 : Route 3 3 5 0 2 3 6 :=
  (Route.split 3 3 2 3 0 0 1 1 1 2 6 (Route.bc (Route.ab part148)) part149)
private theorem part151 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part24)) part148)
private theorem part152 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part5)
private theorem part153 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part152) (Route.bc part152)))
private theorem part154 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part152) (Route.bc part153)))
private theorem part155 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part136)) (Route.bc part37))
private theorem part156 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part24)) (Route.bc part155))
private theorem part157 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part156)))))
private theorem part158 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part151)) (Route.bc part157))
private theorem part159 : Route 3 5 8 1 11 13 1 :=
  (Route.split 3 5 3 5 0 1 3 8 6 7 1 (Route.bc (Route.ab part150)) (Route.bc part158))
private theorem part160 : Route 5 5 8 1 11 21 3 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 0 1 8 13 2 1 11 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part159)))))
private theorem part161 : Route 5 8 10 5 37 5 7 :=
  (Route.split 5 8 5 5 4 1 16 21 2 3 7 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part160)))
private theorem part162 : Route 8 9 10 10 9 32 11 :=
  (Route.bc (Route.split 8 10 4 5 5 5 4 5 4 7 32 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part161))))
private theorem part163 : Route 8 10 18 20 18 22 22 :=
  (Route.split 8 10 9 9 10 10 9 9 11 11 22 (Route.bc part162) (Route.bc part162))
private theorem part164 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part165 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part106) (Route.bc part5)))
private theorem part166 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part100)
private theorem part167 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part166) (Route.bc (Route.ab part5))))
private theorem part168 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part165)) (Route.bc (Route.ab part167)))))
private theorem part169 : Route 2 2 5 1 1 4 1 :=
  (Route.split 2 2 2 3 0 1 0 1 2 2 1 part164 part168)
private theorem part170 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part100))
private theorem part171 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part170)) (Route.bc part3))
private theorem part172 : Route 2 2 5 0 3 5 1 :=
  (Route.split 2 2 2 3 0 0 1 2 2 3 1 (Route.bc part3) part171)
private theorem part173 : Route 2 4 5 1 4 4 2 :=
  (Route.bc (Route.split 2 5 2 2 1 0 1 3 1 1 4 (Route.bc part169) (Route.bc part172)))
private theorem part174 : Route 2 5 9 2 9 4 3 :=
  (Route.split 2 5 4 5 1 1 4 5 2 2 3 (Route.bc part173) part70)
private theorem part175 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part63) (Route.bc part37))
private theorem part176 : Route 2 4 5 0 5 5 2 :=
  (Route.split 2 4 2 3 0 0 2 3 2 3 2 (Route.bc part127) (Route.bc part175))
private theorem part177 : Route 2 5 9 1 10 4 4 :=
  (Route.split 2 5 4 5 0 1 5 5 2 2 4 (Route.bc part176) part70)
private theorem part178 : Route 4 5 9 3 8 8 7 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 1 4 4 3 4 8 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part177)))))
private theorem part179 : Route 2 5 6 1 6 5 2 :=
  (Route.split 2 5 3 3 0 1 3 3 3 2 2 (Route.bc part65) (Route.bc part69))
private theorem part180 : Route 4 5 6 2 5 10 4 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 5 5 2 2 5 (Route.bc (Route.ab part179)) (Route.bc (Route.ab part179)))))
private theorem part181 : Route 4 6 9 3 9 8 9 :=
  (Route.split 4 6 4 5 1 2 4 5 4 4 9 (Route.bc part132) (Route.bc part180))
private theorem part182 : Route 4 9 11 6 17 16 5 :=
  (Route.split 4 9 5 6 3 3 8 9 7 9 5 (Route.bc part178) (Route.bc part181))
private theorem part183 : Route 2 2 9 1 3 5 1 :=
  (Route.split 2 2 4 5 1 0 1 2 2 3 1 part22 part61)
private theorem part184 : Route 2 2 9 0 4 5 2 :=
  (Route.split 2 2 4 5 0 0 2 2 2 3 2 part127 part61)
private theorem part185 : Route 2 4 9 1 10 3 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 5 5 1 2 3 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part184))))
private theorem part186 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 1 0 0 2 1 1 2 (Route.bc part67) (Route.bc part171))
private theorem part187 : Route 2 3 9 1 5 5 2 :=
  (Route.split 2 3 4 5 1 0 2 3 2 3 2 part186 part65)
private theorem part188 : Route 2 3 9 0 6 5 3 :=
  (Route.split 2 3 4 5 0 0 3 3 2 3 3 part175 part65)
private theorem part189 : Route 3 4 9 1 10 5 5 :=
  (Route.bc (Route.split 3 9 2 2 1 0 5 5 2 3 5 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part188))))
private theorem part190 : Route 4 5 9 2 8 9 8 :=
  (Route.bc (Route.split 4 9 2 3 1 1 3 5 3 5 9 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part189))))
private theorem part191 : Route 4 9 11 5 17 17 6 :=
  (Route.split 4 9 5 6 2 3 8 9 8 9 6 (Route.bc part190) (Route.bc part181))
private theorem part192 : Route 4 11 18 11 34 11 11 :=
  (Route.split 4 11 9 9 6 5 17 17 5 6 11 (Route.bc part182) (Route.bc part191))
private theorem part193 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part38) (Route.bc part38))
private theorem part194 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63)))
private theorem part195 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part194)) (Route.bc (Route.ab part13)))
private theorem part196 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part195)))
private theorem part197 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part3 part12)
private theorem part198 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part61) (Route.bc part197)))
private theorem part199 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part82)))))
private theorem part200 : Route 3 4 5 1 4 2 6 :=
  (Route.split 3 4 2 3 0 1 2 2 1 1 6 (Route.bc (Route.ab part18)) (Route.bc part199))
private theorem part201 : Route 4 5 5 2 4 3 9 :=
  (Route.bc (Route.split 4 5 2 3 1 1 2 2 3 6 3 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part200))))
private theorem part202 : Route 4 5 9 3 5 8 8 :=
  (Route.split 4 5 4 5 1 2 1 4 5 3 8 (Route.bc part196) part201)
private theorem part203 : Route 4 9 11 6 14 17 5 :=
  (Route.split 4 9 5 6 3 3 5 9 8 9 5 (Route.bc part202) (Route.bc part181))
private theorem part204 : Route 4 5 9 2 8 7 9 :=
  (Route.split 4 5 4 5 0 2 4 4 4 3 9 (Route.bc part134) part201)
private theorem part205 : Route 2 2 9 1 4 4 1 :=
  (Route.split 2 2 4 5 0 1 2 2 2 2 1 part127 part197)
private theorem part206 : Route 2 4 9 1 8 4 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 4 4 1 2 4 (Route.bc part205) (Route.bc part184)))
private theorem part207 : Route 4 4 9 2 7 8 6 :=
  (Route.ab (Route.bc (Route.split 4 9 2 2 1 1 4 4 3 3 7 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part206)))))
private theorem part208 : Route 4 6 9 3 12 6 9 :=
  (Route.bc (Route.split 4 9 2 4 1 2 4 8 3 6 6 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part207))))
private theorem part209 : Route 4 9 11 5 20 18 4 :=
  (Route.split 4 9 5 6 2 3 8 12 9 9 4 (Route.bc part204) (Route.bc part208))
private theorem part210 : Route 4 11 18 11 34 9 12 :=
  (Route.split 4 11 9 9 6 5 14 20 5 4 12 (Route.bc part203) (Route.bc part209))
private theorem part211 : Route 8 11 18 22 23 20 23 :=
  (Route.ab (Route.bc (Route.split 11 18 4 4 11 11 11 9 11 12 23 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part210)))))
private theorem part212 : Route 8 18 21 42 41 45 0 :=
  (Route.split 8 18 10 11 20 22 18 23 22 23 0 (Route.bc part163) (Route.bc part211))
private theorem part213 : Route 4 5 9 2 9 8 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 4 4 4 4 9 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part177)))))
private theorem part214 : Route 5 8 9 4 16 7 16 :=
  (Route.bc (Route.split 5 9 4 4 2 2 8 8 8 8 7 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part213))))
private theorem part215 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part76)) (Route.bc part12))
private theorem part216 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part7)) part215)
private theorem part217 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 1 1 1 7 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part216))))
private theorem part218 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part64))))
private theorem part219 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part64)) (Route.bc part218))
private theorem part220 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part216)) (Route.bc part219))
private theorem part221 : Route 3 5 9 2 7 6 6 :=
  (Route.split 3 5 4 5 1 1 4 3 2 4 6 (Route.bc part217) part220)
private theorem part222 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part98) (Route.bc part99)))
private theorem part223 : Route 2 3 5 0 3 8 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part222)) (Route.bc (Route.ab part222)))))
private theorem part224 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part78))))
private theorem part225 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part155)) part224)
private theorem part226 : Route 3 5 5 1 13 2 3 :=
  (Route.bc (Route.split 3 5 2 3 0 1 8 5 0 3 2 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part225))))
private theorem part227 : Route 5 5 6 2 4 6 12 :=
  (Route.split 5 5 3 3 1 1 2 2 3 3 12 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part226)))
private theorem part228 : Route 5 5 9 3 6 9 11 :=
  (Route.split 5 5 3 6 1 2 2 4 3 6 11 (Route.bc (Route.ab part226)) part227)
private theorem part229 : Route 5 8 9 5 15 4 17 :=
  (Route.bc (Route.split 5 9 3 5 2 3 6 9 6 11 4 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part228))))
private theorem part230 : Route 8 9 10 9 11 33 11 :=
  (Route.split 8 9 5 5 4 5 7 4 16 17 11 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part229)))
private theorem part231 : Route 8 10 18 19 20 22 23 :=
  (Route.split 8 10 9 9 9 10 11 9 11 11 23 (Route.bc part230) (Route.bc part162))
private theorem part232 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part165)))))
private theorem part233 : Route 2 3 4 1 2 1 3 :=
  (Route.split 2 3 2 2 1 0 1 1 0 1 3 (Route.bc part232) (Route.bc part89))
private theorem part234 : Route 2 4 5 1 4 5 1 :=
  (Route.split 2 4 2 3 0 1 2 2 2 3 1 (Route.bc part127) (Route.bc part233))
private theorem part235 : Route 4 4 5 1 4 10 3 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 5 5 2 1 4 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part234)))))
private theorem part236 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part111)
private theorem part237 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part236) (Route.bc (Route.ab part166))))
private theorem part238 : Route 2 3 4 0 3 5 1 :=
  (Route.split 2 3 1 3 0 0 0 3 2 3 1 (Route.bc (Route.ab part237)) (Route.bc part64))
private theorem part239 : Route 2 4 5 0 6 1 5 :=
  (Route.split 2 4 2 3 0 0 3 3 0 1 5 (Route.bc part38) (Route.bc part238))
private theorem part240 : Route 3 4 5 2 4 2 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 2 2 2 2 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part69))))
private theorem part241 : Route 4 5 5 2 3 4 9 :=
  (Route.bc (Route.split 4 5 2 3 0 2 1 2 5 4 4 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part240))))
private theorem part242 : Route 4 5 9 3 7 7 8 :=
  (Route.split 4 5 4 5 1 2 4 3 3 4 8 (Route.bc part235) part241)
private theorem part243 : Route 4 5 18 5 15 14 6 :=
  (Route.split 4 5 9 9 2 3 8 7 7 7 6 part204 part242)
private theorem part244 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24)))
private theorem part245 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part62) (Route.bc part62))
private theorem part246 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part13))))
private theorem part247 : Route 3 4 5 1 9 2 3 :=
  (Route.split 3 4 2 3 0 1 4 5 1 1 3 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part246)))
private theorem part248 : Route 4 5 6 2 4 6 8 :=
  (Route.split 4 5 3 3 1 1 2 2 3 3 8 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part247)))
private theorem part249 : Route 4 5 9 3 6 9 7 :=
  (Route.split 4 5 3 6 1 2 2 4 3 6 7 (Route.bc (Route.ab part247)) part248)
private theorem part250 : Route 4 5 18 5 15 17 5 :=
  (Route.split 4 5 9 9 3 2 6 9 9 8 5 part249 part213)
private theorem part251 : Route 5 8 18 10 31 10 11 :=
  (Route.bc (Route.split 5 18 4 4 5 5 14 17 6 5 10 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part250))))
private theorem part252 : Route 2 4 6 1 12 2 1 :=
  (Route.split 2 4 3 3 0 1 7 5 1 1 1 (Route.bc part18) (Route.bc part13))
private theorem part253 : Route 4 4 6 2 4 11 2 :=
  (Route.bc (Route.split 4 6 2 2 1 1 2 2 1 1 11 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part38)) part39)
private theorem part255 : Route 4 4 6 1 3 12 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 1 2 3 1 12 (Route.bc (Route.ab part254)) (Route.bc (Route.ab part252))))
private theorem part256 : Route 4 6 8 3 7 6 10 :=
  (Route.split 4 6 4 4 2 1 4 3 2 4 10 (Route.bc part253) (Route.bc part255))
private theorem part257 : Route 3 4 5 0 6 3 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 3 3 3 3 3 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part65))))
private theorem part258 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part64)))
private theorem part259 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part13)) (Route.bc part258))
private theorem part260 : Route 3 4 10 1 9 7 5 :=
  (Route.split 3 4 5 5 0 1 6 3 3 4 5 part257 part259)
private theorem part261 : Route 3 4 10 2 8 4 5 :=
  (Route.split 3 4 5 5 1 1 4 4 2 2 5 part200 part200)
private theorem part262 : Route 4 6 10 3 11 7 10 :=
  (Route.bc (Route.split 4 10 3 3 1 2 7 4 5 5 7 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part261))))
private theorem part263 : Route 4 6 18 6 18 13 7 :=
  (Route.split 4 6 8 10 3 3 7 11 6 7 7 part256 part262)
private theorem part264 : Route 4 6 18 6 18 16 6 :=
  (Route.split 4 6 9 9 3 3 9 9 8 8 6 part181 part181)
private theorem part265 : Route 6 8 18 12 29 12 13 :=
  (Route.bc (Route.split 6 18 4 4 6 6 13 16 7 6 12 (Route.bc (Route.ab part263)) (Route.bc (Route.ab part264))))
private theorem part266 : Route 8 11 18 22 22 19 24 :=
  (Route.bc (Route.split 8 18 5 6 10 12 10 12 11 13 19 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part265))))
private theorem part267 : Route 8 18 21 41 42 47 0 :=
  (Route.split 8 18 10 11 19 22 20 22 23 24 0 (Route.bc part231) (Route.bc part266))
private theorem part268 : Route 16 18 21 83 0 92 0 :=
  (Route.ab (Route.bc (Route.split 18 21 8 8 42 41 45 47 0 0 0 (Route.bc (Route.ab part212)) (Route.bc (Route.ab part267)))))
private theorem part269 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part11 part24)
private theorem part270 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 3 3 2 1 1 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part269))))
private theorem part271 : Route 2 5 8 2 12 6 0 :=
  (Route.split 2 5 4 4 1 1 6 6 3 3 0 (Route.bc part270) (Route.bc part270))
private theorem part272 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part5)) (Route.bc part136))
private theorem part273 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part76) (Route.bc part76))
private theorem part274 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part68))))
private theorem part275 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part272)) part274)
private theorem part276 : Route 3 5 5 2 6 1 6 :=
  (Route.bc (Route.split 3 5 2 3 0 2 3 3 3 3 1 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part275))))
private theorem part277 : Route 3 5 8 3 11 9 0 :=
  (Route.split 3 5 3 5 1 2 5 6 3 6 0 (Route.bc (Route.ab part225)) (Route.bc part276))
private theorem part278 : Route 5 5 8 5 9 15 0 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 2 3 6 9 0 0 9 (Route.bc (Route.ab part271)) (Route.bc (Route.ab part277)))))
private theorem part279 : Route 1 5 5 0 5 0 4 :=
  (Route.split 1 5 2 3 0 0 2 3 0 0 4 (Route.bc part99) (Route.bc part222))
private theorem part280 : Route 2 5 5 0 5 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 4 4 5 (Route.bc (Route.ab part279)) (Route.bc (Route.ab part279)))))
private theorem part281 : Route 2 5 5 0 5 4 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 4 4 0 5 (Route.bc (Route.ab part279)) (Route.bc (Route.ab (Route.bc part279))))))
private theorem part282 : Route 4 5 5 0 5 4 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 4 8 4 5 (Route.bc (Route.ab part280)) (Route.bc (Route.ab part281)))))
private theorem part283 : Route 3 4 5 0 11 3 3 :=
  (Route.bc (Route.split 3 5 2 2 0 0 8 3 0 3 3 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part65))))
private theorem part284 : Route 4 5 5 0 5 5 11 :=
  (Route.split 4 5 2 3 0 0 2 3 2 3 11 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part283)))
private theorem part285 : Route 5 5 8 0 9 23 5 :=
  (Route.split 5 5 4 4 0 0 4 5 12 11 5 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part284)))
private theorem part286 : Route 5 5 16 5 18 38 0 :=
  (Route.split 5 5 8 8 5 0 9 9 15 23 0 part278 part285)
private theorem part287 : Route 5 10 16 10 76 13 0 :=
  (Route.bc (Route.split 5 16 5 5 5 5 38 38 0 0 13 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part286))))
private theorem part288 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part77)))))
private theorem part289 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part64)))
private theorem part290 : Route 3 4 5 0 3 4 7 :=
  (Route.split 3 4 2 3 0 0 2 1 1 3 7 (Route.bc (Route.ab part18)) (Route.bc part289))
private theorem part291 : Route 3 5 8 2 7 11 2 :=
  (Route.split 3 5 4 4 2 0 4 3 4 7 2 (Route.bc part240) (Route.bc part290))
private theorem part292 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part24) part78)
private theorem part293 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 4 2 2 2 3 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part69))))
private theorem part294 : Route 3 5 8 2 12 8 2 :=
  (Route.split 3 5 4 4 1 1 6 6 4 4 2 (Route.bc part293) (Route.bc part293))
private theorem part295 : Route 3 5 16 4 19 19 0 :=
  (Route.split 3 5 8 8 2 2 7 12 11 8 0 part291 part294)
private theorem part296 : Route 5 6 16 8 38 15 0 :=
  (Route.bc (Route.split 5 16 3 3 4 4 19 19 0 0 15 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part295))))
private theorem part297 : Route 5 11 16 13 76 10 0 :=
  (Route.bc (Route.split 5 16 5 6 5 8 38 38 0 0 10 (Route.bc (Route.ab part286)) (Route.bc part296)))
private theorem part298 : Route 5 16 21 23 152 0 0 :=
  (Route.split 5 16 10 11 10 13 76 76 0 0 0 (Route.bc part287) (Route.bc part297))
private theorem part299 : Route 10 16 21 46 129 0 0 :=
  (Route.ab (Route.bc (Route.split 16 21 5 5 23 23 0 0 0 0 129 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part298)))))
private theorem part300 : Route 16 20 21 92 0 83 0 :=
  (Route.bc (Route.split 16 21 10 10 46 46 0 0 0 0 83 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part299))))
private theorem part301 : Route 16 21 38 175 0 0 0 :=
  (Route.split 16 21 18 20 83 92 0 0 0 0 0 (Route.bc part268) (Route.bc part300))
theorem route_16_21_38 : Route 16 21 38 175 0 0 0 := part301
private theorem part302 : Route 4 5 10 2 8 9 9 :=
  (Route.split 4 5 5 5 2 0 3 5 4 5 9 part241 part284)
private theorem part303 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part24) (Route.bc (Route.ab part7)))
private theorem part304 : Route 3 4 5 0 5 5 5 :=
  (Route.split 3 4 2 3 0 0 2 3 2 3 5 (Route.bc (Route.ab part303)) (Route.bc part79))
private theorem part305 : Route 4 5 6 1 7 11 4 :=
  (Route.split 4 5 3 3 1 0 2 5 6 5 4 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part304)))
private theorem part306 : Route 4 6 10 3 12 8 9 :=
  (Route.split 4 6 5 5 2 1 5 7 4 4 9 (Route.bc part180) (Route.bc part305))
private theorem part307 : Route 4 10 11 5 20 18 6 :=
  (Route.split 4 10 5 6 2 3 8 12 9 9 6 (Route.bc part302) (Route.bc part306))
private theorem part308 : Route 4 11 19 11 34 11 12 :=
  (Route.split 4 11 9 10 6 5 14 20 5 6 12 (Route.bc part203) (Route.bc part307))
private theorem part309 : Route 1 2 3 1 1 0 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 0 0 1 0 (Route.bc (Route.ab part106)) (Route.bc part166)))
private theorem part310 : Route 2 3 3 1 1 1 3 :=
  (Route.bc (Route.split 2 3 1 2 1 0 0 1 1 2 1 (Route.bc (Route.ab part309)) (Route.bc part24)))
private theorem part311 : Route 2 3 5 1 2 2 3 :=
  (Route.split 2 3 2 3 0 1 1 1 1 1 3 (Route.bc part89) part310)
private theorem part312 : Route 2 5 5 1 4 2 5 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 2 2 3 2 (Route.bc part61) (Route.bc part311)))
private theorem part313 : Route 4 5 5 1 4 5 10 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 1 3 2 5 5 4 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part312)))))
private theorem part314 : Route 4 5 11 3 9 20 3 :=
  (Route.split 4 5 5 6 1 2 4 5 10 10 3 (Route.bc part313) part180)
private theorem part315 : Route 4 10 11 6 18 17 6 :=
  (Route.bc (Route.split 4 11 5 5 3 3 9 9 3 3 17 (Route.bc part314) (Route.bc part314)))
private theorem part316 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part167)) (Route.bc part24)))
private theorem part317 : Route 2 3 5 0 4 3 3 :=
  (Route.split 2 3 2 3 0 0 2 2 1 2 3 (Route.bc part171) part316)
private theorem part318 : Route 3 4 5 1 5 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 2 3 2 3 (Route.bc (Route.ab part317)) (Route.bc (Route.ab part69))))
private theorem part319 : Route 4 5 5 1 5 5 9 :=
  (Route.bc (Route.split 4 5 2 3 0 1 2 3 4 5 5 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part318))))
private theorem part320 : Route 4 5 10 3 9 9 7 :=
  (Route.split 4 5 5 5 1 2 5 4 5 4 7 part319 part143)
private theorem part321 : Route 2 2 6 0 3 3 2 :=
  (Route.split 2 2 3 3 0 0 1 2 2 1 2 part24 (Route.ab part24))
private theorem part322 : Route 2 4 6 1 6 2 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 3 3 1 2 2 (Route.bc (Route.ab part25)) (Route.bc part321)))
private theorem part323 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 1 0 1 1 1 2 0 (Route.bc (Route.ab part11)) (Route.bc part3))
private theorem part324 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part323)))
private theorem part325 : Route 1 4 4 0 4 0 3 :=
  (Route.split 1 4 2 2 0 0 2 2 0 0 3 (Route.bc part17) (Route.bc part17))
private theorem part326 : Route 2 4 4 0 4 0 6 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 0 0 3 3 4 (Route.bc (Route.ab part325)) (Route.bc (Route.ab part325)))))
private theorem part327 : Route 2 4 4 0 4 3 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 3 0 0 3 4 (Route.bc (Route.ab (Route.bc part325))) (Route.bc (Route.ab part325)))))
private theorem part328 : Route 4 4 4 0 3 4 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 3 6 3 4 (Route.bc (Route.ab part326)) (Route.bc (Route.ab part327))))
private theorem part329 : Route 4 4 6 1 3 6 8 :=
  (Route.split 4 4 2 4 1 0 0 3 2 4 8 (Route.bc (Route.ab part324)) part328)
private theorem part330 : Route 4 6 6 2 5 5 11 :=
  (Route.bc (Route.split 4 6 2 4 1 1 2 3 3 8 5 (Route.bc (Route.ab part322)) (Route.bc part329)))
private theorem part331 : Route 4 6 10 3 8 9 10 :=
  (Route.split 4 6 4 6 1 2 3 5 4 5 10 (Route.bc part255) part330)
private theorem part332 : Route 4 10 11 6 17 17 6 :=
  (Route.split 4 10 5 6 3 3 9 8 7 10 6 (Route.bc part320) (Route.bc part331))
private theorem part333 : Route 4 11 20 12 35 12 11 :=
  (Route.split 4 11 10 10 6 6 18 17 6 6 11 (Route.bc part315) (Route.bc part332))
private theorem part334 : Route 4 11 39 23 69 23 0 :=
  (Route.split 4 11 19 20 11 12 34 35 11 12 0 part308 part333)
private theorem part335 : Route 8 11 39 46 46 46 0 :=
  (Route.ab (Route.bc (Route.split 11 39 4 4 23 23 23 23 0 0 46 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part334)))))
private theorem part336 : Route 11 16 39 92 92 0 0 :=
  (Route.bc (Route.split 11 39 8 8 46 46 46 46 0 0 0 (Route.bc (Route.ab part335)) (Route.bc (Route.ab part335))))
private theorem part337 : Route 16 22 39 184 0 0 0 :=
  (Route.bc (Route.split 16 39 11 11 92 92 0 0 0 0 0 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part336))))
theorem route_16_22_39 : Route 16 22 39 184 0 0 0 := part337
private theorem part338 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part2 part167)
private theorem part339 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part338)) (Route.bc part269)))
private theorem part340 : Route 3 4 5 1 6 2 5 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 3 2 3 2 (Route.bc (Route.ab part339)) (Route.bc (Route.ab part65))))
private theorem part341 : Route 3 5 8 2 10 11 1 :=
  (Route.split 3 5 4 4 1 1 6 4 5 6 1 (Route.bc part340) (Route.bc part200))
private theorem part342 : Route 3 5 8 1 10 12 2 :=
  (Route.split 3 5 4 4 0 1 6 4 6 6 2 (Route.bc part257) (Route.bc part200))
private theorem part343 : Route 3 8 10 3 20 3 10 :=
  (Route.split 3 8 5 5 2 1 10 10 1 2 10 (Route.bc part341) (Route.bc part342))
private theorem part344 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part82))))
private theorem part345 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part24) (Route.bc part24))
private theorem part346 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part24) part345)
private theorem part347 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part15)
private theorem part348 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part347) (Route.bc part347)))
private theorem part349 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part347) (Route.bc part348))
private theorem part350 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part349)) (Route.bc (Route.ab (Route.bc part349))))))
private theorem part351 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part350 part64)
private theorem part352 : Route 3 4 6 0 10 3 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 4 2 3 3 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part351))))
private theorem part353 : Route 3 4 10 1 15 5 4 :=
  (Route.split 3 4 4 6 1 0 5 10 2 3 4 part344 part352)
private theorem part354 : Route 3 8 10 3 23 3 9 :=
  (Route.bc (Route.split 3 10 4 4 1 2 15 8 4 5 3 (Route.bc part353) (Route.bc part261)))
private theorem part355 : Route 3 10 16 6 43 19 0 :=
  (Route.split 3 10 8 8 3 3 20 23 10 9 0 (Route.bc part343) (Route.bc part354))
private theorem part356 : Route 3 16 20 12 86 0 13 :=
  (Route.split 3 16 10 10 6 6 43 43 0 0 13 (Route.bc part355) (Route.bc part355))
private theorem part357 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part62)) (Route.bc part67))
private theorem part358 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part64 part357)
private theorem part359 : Route 2 3 11 1 6 6 2 :=
  (Route.split 2 3 5 6 0 1 3 3 3 3 2 part65 part358)
private theorem part360 : Route 3 4 11 2 12 5 4 :=
  (Route.bc (Route.split 3 11 2 2 1 1 6 6 2 2 5 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part359))))
private theorem part361 : Route 3 3 4 0 3 7 2 :=
  (Route.split 3 3 2 2 0 0 2 1 3 4 2 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part90)))
private theorem part362 : Route 3 4 6 1 5 3 6 :=
  (Route.split 3 4 3 3 0 1 3 2 2 1 6 (Route.bc part361) (Route.bc part199))
private theorem part363 : Route 3 4 11 2 9 5 5 :=
  (Route.split 3 4 5 6 1 1 4 5 2 3 5 part200 part362)
private theorem part364 : Route 3 8 11 4 21 3 9 :=
  (Route.bc (Route.split 3 11 4 4 2 2 12 9 4 5 3 (Route.bc part360) (Route.bc part363)))
private theorem part365 : Route 2 3 6 0 4 4 3 :=
  (Route.split 2 3 3 3 0 0 2 2 2 2 3 part316 part316)
private theorem part366 : Route 3 4 6 1 7 3 5 :=
  (Route.bc (Route.split 3 6 2 2 0 1 4 3 3 2 3 (Route.bc (Route.ab part365)) (Route.bc (Route.ab part358))))
private theorem part367 : Route 3 4 11 1 13 6 5 :=
  (Route.split 3 4 5 6 0 1 6 7 3 3 5 part257 part366)
private theorem part368 : Route 3 8 11 3 25 4 9 :=
  (Route.bc (Route.split 3 11 4 4 1 2 13 12 5 4 4 (Route.bc part367) (Route.bc part360)))
private theorem part369 : Route 3 11 16 7 46 18 0 :=
  (Route.split 3 11 8 8 4 3 21 25 9 9 0 (Route.bc part364) (Route.bc part368))
private theorem part370 : Route 3 16 21 13 89 0 12 :=
  (Route.split 3 16 10 11 6 7 43 46 0 0 12 (Route.bc part355) (Route.bc part369))
private theorem part371 : Route 3 16 41 25 175 0 0 :=
  (Route.split 3 16 20 21 12 13 86 89 0 0 0 part356 part370)
private theorem part372 : Route 6 16 41 50 150 0 0 :=
  (Route.ab (Route.bc (Route.split 16 41 3 3 25 25 0 0 0 0 150 (Route.bc (Route.ab part371)) (Route.bc (Route.ab part371)))))
private theorem part373 : Route 12 16 41 100 100 0 0 :=
  (Route.ab (Route.bc (Route.split 16 41 6 6 50 50 0 0 0 0 100 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part372)))))
private theorem part374 : Route 16 24 41 200 0 0 0 :=
  (Route.bc (Route.split 16 41 12 12 100 100 0 0 0 0 0 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part373))))
theorem route_16_24_41 : Route 16 24 41 200 0 0 0 := part374
private theorem part375 : Route 2 4 5 1 5 4 1 :=
  (Route.split 2 4 2 3 0 1 2 3 2 2 1 (Route.bc part127) (Route.bc part68))
private theorem part376 : Route 4 4 5 2 4 8 2 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 4 4 1 1 4 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part375)))))
private theorem part377 : Route 4 4 9 2 7 17 2 :=
  (Route.split 4 4 4 5 0 2 3 4 9 8 2 (Route.bc part328) part376)
private theorem part378 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part31)))
private theorem part379 : Route 4 4 5 1 2 4 9 :=
  (Route.split 4 4 2 3 0 1 1 1 2 2 9 (Route.bc (Route.ab part378)) (Route.bc (Route.ab part83)))
private theorem part380 : Route 2 4 5 0 9 3 2 :=
  (Route.split 2 4 2 3 0 0 4 5 1 2 2 (Route.bc (Route.ab part4)) (Route.bc part303))
private theorem part381 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part24)) (Route.bc part64))
private theorem part382 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part12) part78)
private theorem part383 : Route 3 4 5 1 8 4 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 5 3 1 1 4 (Route.bc (Route.ab part381)) (Route.bc (Route.ab part382))))
private theorem part384 : Route 4 5 5 1 7 4 8 :=
  (Route.split 4 5 2 3 0 1 3 4 2 2 8 (Route.bc (Route.ab part380)) (Route.bc (Route.ab part383)))
private theorem part385 : Route 4 5 9 2 9 17 3 :=
  (Route.split 4 5 4 5 1 1 2 7 9 8 3 (Route.bc part379) (Route.bc part384))
private theorem part386 : Route 4 9 9 4 16 5 15 :=
  (Route.split 4 9 4 5 2 2 7 9 2 3 15 (Route.bc part377) (Route.bc part385))
private theorem part387 : Route 8 9 9 8 12 10 30 :=
  (Route.ab (Route.bc (Route.split 9 9 4 4 4 4 5 5 15 15 12 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part386)))))
private theorem part388 : Route 4 5 5 2 11 3 4 :=
  (Route.bc (Route.split 4 5 2 3 1 1 4 7 2 2 3 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part217))))
private theorem part389 : Route 4 5 9 4 19 5 2 :=
  (Route.split 4 5 4 5 2 2 8 11 2 3 2 (Route.bc (Route.ab part376)) part388)
private theorem part390 : Route 2 5 9 2 9 7 1 :=
  (Route.split 2 5 4 5 1 1 4 5 3 4 1 (Route.bc part198) (Route.bc part70))
private theorem part391 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part147)))))
private theorem part392 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part391)) part149)
private theorem part393 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part69)) (Route.bc part392)))
private theorem part394 : Route 3 5 9 2 9 12 2 :=
  (Route.split 3 5 4 5 1 1 6 3 4 8 2 (Route.bc part293) (Route.bc part393))
private theorem part395 : Route 5 5 9 4 7 19 3 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 2 2 7 12 1 2 7 (Route.bc (Route.ab part390)) (Route.bc (Route.ab part394)))))
private theorem part396 : Route 5 9 9 8 12 5 15 :=
  (Route.split 5 9 4 5 4 4 5 7 2 3 15 (Route.bc (Route.ab part389)) (Route.bc part395))
private theorem part397 : Route 9 9 9 12 8 10 30 :=
  (Route.ab (Route.bc (Route.split 9 9 4 5 4 8 5 5 15 15 8 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part396)))))
private theorem part398 : Route 9 9 17 20 20 60 0 :=
  (Route.split 9 9 8 9 8 12 10 10 30 30 0 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part397)))
private theorem part399 : Route 9 17 18 40 120 0 0 :=
  (Route.split 9 17 9 9 20 20 60 60 0 0 0 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part398)))
private theorem part400 : Route 17 18 18 80 0 0 80 :=
  (Route.split 17 18 9 9 40 40 0 0 0 0 80 (Route.bc (Route.ab part399)) (Route.bc (Route.ab part399)))
private theorem part401 : Route 17 18 36 160 0 0 0 :=
  (Route.split 17 18 18 18 80 80 0 0 0 0 0 part400 part400)
theorem route_17_18_36 : Route 17 18 36 160 0 0 0 := part401
private theorem part402 : Route 4 5 9 3 8 6 8 :=
  (Route.split 4 5 4 5 1 2 4 4 3 3 8 (Route.bc part235) part201)
private theorem part403 : Route 4 9 10 5 16 17 4 :=
  (Route.split 4 9 5 5 3 2 8 8 8 9 4 (Route.bc part402) (Route.bc part204))
private theorem part404 : Route 4 9 19 9 32 32 0 :=
  (Route.split 4 9 9 10 4 5 16 16 15 17 0 (Route.bc part386) part403)
private theorem part405 : Route 2 9 9 2 18 3 7 :=
  (Route.bc (Route.split 2 9 4 5 1 1 8 10 3 4 3 (Route.bc part206) (Route.bc part177)))
private theorem part406 : Route 4 9 9 4 16 6 14 :=
  (Route.ab (Route.bc (Route.split 9 9 2 2 2 2 3 3 7 7 16 (Route.bc (Route.ab part405)) (Route.bc (Route.ab part405)))))
private theorem part407 : Route 4 5 9 2 7 8 9 :=
  (Route.split 4 5 4 5 0 2 4 3 4 4 9 (Route.bc part134) part241)
private theorem part408 : Route 2 5 9 2 10 3 3 :=
  (Route.split 2 5 4 5 1 1 5 5 1 2 3 (Route.bc part375) part70)
private theorem part409 : Route 4 5 9 4 8 6 6 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 2 3 3 3 3 8 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part408)))))
private theorem part410 : Route 4 9 10 6 15 15 4 :=
  (Route.split 4 9 5 5 2 4 7 8 9 6 4 (Route.bc part407) (Route.bc part409))
private theorem part411 : Route 4 9 19 10 31 29 0 :=
  (Route.split 4 9 9 10 4 6 16 15 14 15 0 (Route.bc part406) part410)
private theorem part412 : Route 8 9 19 19 22 61 0 :=
  (Route.ab (Route.bc (Route.split 9 19 4 4 9 10 32 29 0 0 22 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part411)))))
private theorem part413 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part167)) (Route.bc part12)))
private theorem part414 : Route 2 3 5 1 3 4 1 :=
  (Route.split 2 3 2 3 0 1 1 2 2 2 1 (Route.bc part24) (Route.bc part413))
private theorem part415 : Route 2 5 5 1 6 2 4 :=
  (Route.split 2 5 2 3 0 1 3 3 1 1 4 (Route.bc part172) (Route.bc part414))
private theorem part416 : Route 2 5 9 1 11 4 4 :=
  (Route.split 2 5 4 5 0 1 5 6 2 2 4 (Route.bc part176) part415)
private theorem part417 : Route 4 5 9 3 9 7 7 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 1 3 4 3 4 9 (Route.bc (Route.ab part408)) (Route.bc (Route.ab part416)))))
private theorem part418 : Route 5 9 9 6 13 6 18 :=
  (Route.bc (Route.split 5 9 4 5 3 3 7 6 7 11 6 (Route.bc (Route.ab part417)) (Route.bc part228)))
private theorem part419 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part413))))
private theorem part420 : Route 3 3 5 1 2 7 2 :=
  (Route.split 3 3 2 3 0 1 1 1 3 4 2 (Route.bc (Route.ab part64)) (Route.bc part419))
private theorem part421 : Route 3 5 5 1 5 3 7 :=
  (Route.split 3 5 2 3 0 1 3 2 1 2 7 (Route.bc (Route.ab part151)) (Route.bc part420))
private theorem part422 : Route 3 5 9 2 9 5 6 :=
  (Route.split 3 5 4 5 1 1 4 5 2 3 6 (Route.bc part217) part421)
private theorem part423 : Route 5 5 9 3 8 9 10 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 1 2 4 5 4 6 8 (Route.bc (Route.ab part177)) (Route.bc (Route.ab part422)))))
private theorem part424 : Route 5 9 10 6 16 20 6 :=
  (Route.split 5 9 5 5 3 3 8 8 10 10 6 (Route.bc part423) (Route.bc part423))
private theorem part425 : Route 5 9 19 12 29 38 0 :=
  (Route.split 5 9 9 10 6 6 13 16 18 20 0 (Route.bc part418) part424)
private theorem part426 : Route 9 9 19 22 19 67 0 :=
  (Route.ab (Route.bc (Route.split 9 19 4 5 10 12 29 38 0 0 19 (Route.bc (Route.ab part411)) (Route.bc (Route.ab part425)))))
private theorem part427 : Route 9 17 19 41 128 0 0 :=
  (Route.bc (Route.split 9 19 8 9 19 22 61 67 0 0 0 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part426))))
private theorem part428 : Route 17 18 19 82 0 87 0 :=
  (Route.bc (Route.split 17 19 9 9 41 41 0 0 0 0 87 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part427))))
private theorem part429 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part111 part106)
private theorem part430 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part429) (Route.bc (Route.ab part152))))
private theorem part431 : Route 2 2 5 1 2 3 1 :=
  (Route.bc (Route.split 2 5 1 1 1 0 1 1 0 1 3 (Route.bc (Route.ab part430)) (Route.bc (Route.ab part338))))
private theorem part432 : Route 2 4 5 1 5 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 3 2 1 2 (Route.bc part61) (Route.bc (Route.ab part431))))
private theorem part433 : Route 4 4 5 1 4 5 7 :=
  (Route.bc (Route.split 4 5 2 2 1 0 2 2 3 4 5 (Route.bc (Route.ab part432)) (Route.bc (Route.ab part145))))
private theorem part434 : Route 4 5 9 3 8 15 3 :=
  (Route.split 4 5 4 5 1 2 4 4 7 8 3 (Route.bc part433) (Route.bc part143))
private theorem part435 : Route 5 8 9 5 32 6 6 :=
  (Route.bc (Route.split 5 9 4 4 3 2 15 17 3 3 6 (Route.bc (Route.ab part434)) (Route.bc (Route.ab part385))))
private theorem part436 : Route 2 2 5 0 2 6 1 :=
  (Route.split 2 2 2 3 0 0 1 1 2 4 1 (Route.bc part3) part89)
private theorem part437 : Route 2 3 5 0 4 6 1 :=
  (Route.split 2 3 2 3 0 0 2 2 2 4 1 (Route.bc (Route.ab part24)) (Route.bc part90))
private theorem part438 : Route 2 5 5 0 6 2 6 :=
  (Route.split 2 5 2 3 0 0 2 4 1 1 6 (Route.bc part436) (Route.bc part437))
private theorem part439 : Route 4 5 5 1 5 4 10 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 0 2 2 4 6 5 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part438)))))
private theorem part440 : Route 2 3 3 1 5 0 1 :=
  (Route.split 2 3 1 2 0 1 2 3 0 0 1 (Route.bc (Route.ab part76)) (Route.bc (Route.ab part232)))
private theorem part441 : Route 3 3 3 1 1 1 5 :=
  (Route.split 3 3 1 2 0 1 0 1 1 0 5 (Route.bc (Route.ab part147)) (Route.bc (Route.ab (Route.bc part440))))
private theorem part442 : Route 3 3 5 1 2 2 5 :=
  (Route.split 3 3 2 3 0 1 1 1 1 1 5 (Route.bc (Route.ab part148)) part441)
private theorem part443 : Route 3 5 5 1 5 2 8 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 2 3 5 2 (Route.bc (Route.ab part65)) (Route.bc part442)))
private theorem part444 : Route 5 5 5 2 4 4 12 :=
  (Route.bc (Route.split 5 5 2 3 1 1 2 2 4 8 4 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part443))))
private theorem part445 : Route 5 5 9 3 8 22 3 :=
  (Route.split 5 5 4 5 1 2 4 4 10 12 3 (Route.bc (Route.ab part439)) (Route.bc part444))
private theorem part446 : Route 5 9 9 6 37 5 6 :=
  (Route.bc (Route.split 5 9 4 5 3 3 15 22 3 3 5 (Route.bc (Route.ab part434)) (Route.bc (Route.ab part445))))
private theorem part447 : Route 5 9 17 11 69 12 0 :=
  (Route.split 5 9 8 9 5 6 32 37 6 6 0 (Route.bc part435) (Route.bc part446))
private theorem part448 : Route 3 5 5 0 5 3 9 :=
  (Route.bc (Route.split 3 5 2 3 0 0 3 2 3 6 3 (Route.bc (Route.ab part65)) (Route.bc part150)))
private theorem part449 : Route 5 5 5 0 5 6 14 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 0 0 3 3 5 9 5 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part448)))))
private theorem part450 : Route 5 5 9 2 9 22 4 :=
  (Route.split 5 5 4 5 2 0 4 5 8 14 4 (Route.bc (Route.ab part143)) (Route.bc part449))
private theorem part451 : Route 5 5 17 6 17 38 0 :=
  (Route.split 5 5 8 9 4 2 8 9 16 22 0 part144 part450)
private theorem part452 : Route 5 5 8 3 9 17 3 :=
  (Route.split 5 5 4 4 2 1 4 5 8 9 3 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part319)))
private theorem part453 : Route 5 5 17 6 17 39 0 :=
  (Route.split 5 5 8 9 3 3 9 8 17 22 0 part452 part445)
private theorem part454 : Route 5 10 17 12 77 11 0 :=
  (Route.bc (Route.split 5 17 5 5 6 6 38 39 0 0 11 (Route.bc (Route.ab part451)) (Route.bc (Route.ab part453))))
private theorem part455 : Route 5 17 19 23 146 0 0 :=
  (Route.split 5 17 9 10 11 12 69 77 0 0 0 (Route.bc part447) (Route.bc part454))
private theorem part456 : Route 10 17 19 46 123 0 0 :=
  (Route.ab (Route.bc (Route.split 17 19 5 5 23 23 0 0 0 0 123 (Route.bc (Route.ab part455)) (Route.bc (Route.ab part455)))))
private theorem part457 : Route 17 19 19 87 0 0 82 :=
  (Route.split 17 19 9 10 41 46 0 0 0 0 82 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part456)))
private theorem part458 : Route 17 19 37 169 0 0 0 :=
  (Route.split 17 19 18 19 82 87 0 0 0 0 0 (Route.bc part428) part457)
theorem route_17_19_37 : Route 17 19 37 169 0 0 0 := part458
private theorem part459 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part152))))
private theorem part460 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part459) (Route.bc part459)))
private theorem part461 : Route 3 4 5 1 11 3 1 :=
  (Route.ab (Route.bc (Route.split 4 5 1 2 0 1 2 1 0 1 11 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part32)))))
private theorem part462 : Route 3 5 8 2 17 5 2 :=
  (Route.split 3 5 4 4 1 1 6 11 4 1 2 (Route.bc part293) (Route.bc part461))
private theorem part463 : Route 3 5 8 1 20 6 2 :=
  (Route.split 3 5 4 4 0 1 11 9 3 3 2 (Route.bc part283) (Route.bc part247))
private theorem part464 : Route 3 8 10 3 37 4 4 :=
  (Route.split 3 8 5 5 2 1 17 20 2 2 4 (Route.bc part462) (Route.bc part463))
private theorem part465 : Route 3 4 5 1 11 2 2 :=
  (Route.split 3 4 2 3 0 1 5 6 1 1 2 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part199)))
private theorem part466 : Route 3 5 8 2 20 5 1 :=
  (Route.split 3 5 4 4 1 1 11 9 2 3 1 (Route.bc part465) (Route.bc part247))
private theorem part467 : Route 3 8 10 4 37 3 3 :=
  (Route.split 3 8 5 5 2 2 17 20 2 1 3 (Route.bc part462) (Route.bc part466))
private theorem part468 : Route 3 8 20 7 74 7 0 :=
  (Route.split 3 8 10 10 3 4 37 37 4 3 0 part464 part467)
private theorem part469 : Route 3 4 9 2 17 5 1 :=
  (Route.split 3 4 4 5 1 1 9 8 1 4 1 part83 part383)
private theorem part470 : Route 3 5 9 1 24 6 2 :=
  (Route.split 3 5 4 5 0 1 11 13 3 3 2 (Route.bc part283) (Route.bc part226))
private theorem part471 : Route 3 9 9 3 41 3 4 :=
  (Route.split 3 9 4 5 2 1 17 24 1 2 4 (Route.bc part469) (Route.bc part470))
private theorem part472 : Route 3 4 6 1 11 4 2 :=
  (Route.split 3 4 3 3 0 1 5 6 3 1 2 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part199)))
private theorem part473 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part6) part272)
private theorem part474 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part62) (Route.bc part147))
private theorem part475 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 1 2 0 0 0 8 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part473)))))
private theorem part476 : Route 3 3 5 2 2 7 0 :=
  (Route.bc (Route.split 3 5 1 2 1 1 0 2 0 0 7 (Route.bc (Route.ab part473)) (Route.bc (Route.ab part475))))
private theorem part477 : Route 3 3 5 0 4 6 3 :=
  (Route.split 3 3 2 3 0 0 2 2 2 4 3 (Route.bc (Route.ab part78)) (Route.bc part224))
private theorem part478 : Route 3 5 6 2 13 3 2 :=
  (Route.split 3 5 3 3 2 0 7 6 0 3 2 (Route.bc (Route.ab part476)) (Route.bc (Route.ab part477)))
private theorem part479 : Route 3 6 9 3 24 4 2 :=
  (Route.split 3 6 4 5 1 2 11 13 2 2 2 (Route.bc part472) (Route.bc part478))
private theorem part480 : Route 3 9 11 4 48 4 3 :=
  (Route.split 3 9 5 6 1 3 24 24 2 2 3 (Route.bc part470) (Route.bc part479))
private theorem part481 : Route 3 9 20 7 89 7 0 :=
  (Route.split 3 9 9 11 3 4 41 48 3 4 0 part471 part480)
private theorem part482 : Route 3 17 20 14 163 0 0 :=
  (Route.bc (Route.split 3 20 8 9 7 7 74 89 0 0 0 (Route.bc part468) (Route.bc part481)))
private theorem part483 : Route 4 5 8 2 7 6 9 :=
  (Route.split 4 5 4 4 0 2 4 3 4 2 9 (Route.bc part134) (Route.bc part140))
private theorem part484 : Route 4 5 8 3 6 7 7 :=
  (Route.split 4 5 3 5 1 2 2 4 3 4 7 (Route.bc (Route.ab part247)) part143)
private theorem part485 : Route 5 8 8 5 13 4 16 :=
  (Route.bc (Route.split 5 8 4 4 2 3 6 7 9 7 4 (Route.bc (Route.ab part483)) (Route.bc (Route.ab part484))))
private theorem part486 : Route 3 4 5 0 6 8 2 :=
  (Route.bc (Route.split 3 5 2 2 0 0 3 3 1 1 8 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part151))))
private theorem part487 : Route 4 5 5 1 12 3 5 :=
  (Route.split 4 5 2 3 1 0 4 8 1 2 5 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part486)))
private theorem part488 : Route 4 5 5 1 12 4 4 :=
  (Route.split 4 5 2 3 0 1 5 7 2 2 4 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part217)))
private theorem part489 : Route 5 5 8 2 7 9 11 :=
  (Route.split 5 5 4 4 1 1 3 4 5 4 11 (Route.bc (Route.ab part487)) (Route.bc (Route.ab part488)))
private theorem part490 : Route 5 8 9 4 15 20 5 :=
  (Route.split 5 8 4 5 2 2 6 9 9 11 5 (Route.bc (Route.ab part483)) (Route.bc (Route.ab part489)))
private theorem part491 : Route 5 8 17 9 28 36 0 :=
  (Route.split 5 8 8 9 5 4 13 15 16 20 0 (Route.bc part485) part490)
private theorem part492 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part164 part3)
private theorem part493 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part492)) (Route.bc (Route.ab part492))))
private theorem part494 : Route 4 4 5 1 3 8 5 :=
  (Route.split 4 4 2 3 0 1 1 2 4 4 5 (Route.bc (Route.ab part493)) (Route.bc (Route.ab part344)))
private theorem part495 : Route 2 5 5 1 5 3 3 :=
  (Route.split 2 5 2 3 1 0 1 4 1 2 3 (Route.bc part269) (Route.bc part292))
private theorem part496 : Route 4 5 5 2 4 5 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 3 2 3 4 4 (Route.bc (Route.ab part495)) (Route.bc (Route.ab part70)))))
private theorem part497 : Route 4 5 9 3 7 10 6 :=
  (Route.split 4 5 4 5 1 2 3 4 5 5 6 (Route.bc part494) part496)
private theorem part498 : Route 5 8 9 5 17 5 15 :=
  (Route.bc (Route.split 5 9 4 4 2 3 7 10 9 6 5 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part497))))
private theorem part499 : Route 5 5 9 3 7 8 11 :=
  (Route.split 5 5 3 6 1 2 3 4 2 6 11 (Route.bc (Route.ab (Route.bc part226))) part227)
private theorem part500 : Route 5 9 9 5 15 5 20 :=
  (Route.bc (Route.split 5 9 4 5 2 3 7 8 9 11 5 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part499))))
private theorem part501 : Route 5 9 17 10 32 35 0 :=
  (Route.split 5 9 8 9 5 5 17 15 15 20 0 (Route.bc part498) (Route.bc part500))
private theorem part502 : Route 5 17 17 19 60 0 26 :=
  (Route.split 5 17 8 9 9 10 28 32 0 0 26 (Route.bc part491) (Route.bc part501))
private theorem part503 : Route 5 17 18 20 64 0 25 :=
  (Route.split 5 17 9 9 10 10 32 32 0 0 25 (Route.bc part501) (Route.bc part501))
private theorem part504 : Route 5 17 35 39 124 0 6 :=
  (Route.split 5 17 17 18 19 20 60 64 0 0 6 part502 part503)
private theorem part505 : Route 10 17 35 78 85 0 12 :=
  (Route.ab (Route.bc (Route.split 17 35 5 5 39 39 0 0 6 6 85 (Route.bc (Route.ab part504)) (Route.bc (Route.ab part504)))))
private theorem part506 : Route 2 2 7 0 3 4 2 :=
  (Route.split 2 2 3 4 0 0 1 2 2 2 2 part24 part127)
private theorem part507 : Route 2 4 7 0 8 3 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 4 4 2 2 3 (Route.bc (Route.ab part506)) (Route.bc (Route.ab part506))))
private theorem part508 : Route 3 4 4 0 4 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 2 2 3 3 3 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part175))))
private theorem part509 : Route 3 4 7 1 7 4 5 :=
  (Route.split 3 4 3 4 1 0 3 4 1 3 5 (Route.bc part246) part508)
private theorem part510 : Route 4 5 7 1 7 7 9 :=
  (Route.bc (Route.split 4 7 2 3 0 1 3 4 4 5 7 (Route.bc (Route.ab part507)) (Route.bc (Route.ab part509))))
private theorem part511 : Route 2 2 7 1 3 3 1 :=
  (Route.split 2 2 3 4 1 0 1 2 1 2 1 part12 part127)
private theorem part512 : Route 2 4 7 1 6 3 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 3 3 1 2 3 (Route.bc part511) (Route.bc part506)))
private theorem part513 : Route 3 4 4 0 4 2 7 :=
  (Route.split 3 4 2 2 0 0 2 2 1 1 7 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18)))
private theorem part514 : Route 3 4 7 1 6 3 6 :=
  (Route.split 3 4 3 4 1 0 2 4 1 2 6 (Route.bc part199) part513)
private theorem part515 : Route 4 5 7 2 6 5 9 :=
  (Route.bc (Route.split 4 7 2 3 1 1 3 3 3 6 5 (Route.bc (Route.ab part512)) (Route.bc (Route.ab part514))))
private theorem part516 : Route 5 7 8 3 12 18 5 :=
  (Route.split 5 7 4 4 1 2 7 5 9 9 5 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part515)))
private theorem part517 : Route 4 5 8 2 19 6 3 :=
  (Route.split 4 5 3 5 1 1 7 12 2 4 3 (Route.bc (Route.ab part217)) part488)
private theorem part518 : Route 5 8 8 4 12 6 17 :=
  (Route.split 5 8 4 4 2 2 6 6 3 3 17 (Route.bc (Route.ab part517)) (Route.bc (Route.ab part517)))
private theorem part519 : Route 5 8 15 7 24 11 14 :=
  (Route.split 5 8 7 8 3 4 12 12 5 6 14 (Route.bc part516) part518)
private theorem part520 : Route 4 5 7 3 6 5 7 :=
  (Route.split 4 5 3 4 1 2 2 4 3 2 7 (Route.bc (Route.ab part247)) (Route.bc part376))
private theorem part521 : Route 3 5 5 2 11 2 2 :=
  (Route.split 3 5 2 3 0 2 4 7 2 0 2 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part476)))
private theorem part522 : Route 5 5 7 3 6 6 10 :=
  (Route.split 5 5 3 4 2 1 2 4 2 4 10 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part488)))
private theorem part523 : Route 5 7 9 6 11 17 3 :=
  (Route.split 5 7 4 5 3 3 5 6 7 10 3 (Route.bc (Route.ab part520)) (Route.bc part522))
private theorem part524 : Route 5 8 9 5 16 18 4 :=
  (Route.split 5 8 4 5 3 2 7 9 7 11 4 (Route.bc (Route.ab part484)) (Route.bc (Route.ab part489)))
private theorem part525 : Route 5 9 15 11 27 7 12 :=
  (Route.split 5 9 7 8 6 5 11 16 3 4 12 (Route.bc part523) (Route.bc part524))
private theorem part526 : Route 5 15 17 18 51 26 0 :=
  (Route.split 5 15 8 9 7 11 24 27 14 12 0 (Route.bc part519) (Route.bc part525))
private theorem part527 : Route 5 7 8 6 10 14 3 :=
  (Route.split 5 7 4 4 3 3 5 5 7 7 3 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part520)))
private theorem part528 : Route 2 4 8 1 8 7 1 :=
  (Route.split 2 4 4 4 1 0 4 4 3 4 1 (Route.bc part128) (Route.bc part135))
private theorem part529 : Route 2 8 8 2 16 2 6 :=
  (Route.split 2 8 4 4 1 1 8 8 1 1 6 (Route.bc part528) (Route.bc part528))
private theorem part530 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part215)) part224)
private theorem part531 : Route 3 3 8 1 5 7 3 :=
  (Route.split 3 3 3 5 0 1 2 3 3 4 3 part224 part530)
private theorem part532 : Route 3 5 8 2 8 4 6 :=
  (Route.split 3 5 4 4 1 1 4 4 2 2 6 (Route.bc part217) (Route.bc part217))
private theorem part533 : Route 3 8 8 3 15 3 9 :=
  (Route.bc (Route.split 3 8 3 5 1 2 7 8 3 6 3 (Route.bc (Route.ab part531)) (Route.bc part532)))
private theorem part534 : Route 5 8 8 5 13 5 15 :=
  (Route.ab (Route.bc (Route.split 8 8 2 3 2 3 2 3 6 9 13 (Route.bc (Route.ab part529)) (Route.bc (Route.ab part533)))))
private theorem part535 : Route 5 8 15 11 23 8 9 :=
  (Route.split 5 8 7 8 6 5 10 13 3 5 9 (Route.bc part527) part534)
private theorem part536 : Route 2 4 6 0 6 3 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 3 3 2 2 3 (Route.bc part321) (Route.bc part321)))
private theorem part537 : Route 3 4 6 1 5 4 5 :=
  (Route.split 3 4 3 3 0 1 2 3 3 1 5 (Route.bc part258) (Route.bc part246))
private theorem part538 : Route 4 5 6 1 7 5 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 3 4 4 5 5 (Route.bc (Route.ab part536)) (Route.bc (Route.ab part537))))
private theorem part539 : Route 4 5 15 3 16 13 7 :=
  (Route.split 4 5 6 9 1 2 7 9 5 8 7 part538 part213)
private theorem part540 : Route 5 5 8 2 8 8 11 :=
  (Route.split 5 5 4 4 1 1 4 4 4 4 11 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part488)))
private theorem part541 : Route 5 5 15 5 14 14 8 :=
  (Route.split 5 5 7 8 3 2 6 8 6 8 8 part522 part540)
private theorem part542 : Route 5 9 15 8 27 11 15 :=
  (Route.bc (Route.split 5 15 4 5 3 5 13 14 7 8 11 (Route.bc (Route.ab part539)) (Route.bc part541)))
private theorem part543 : Route 5 15 17 19 50 24 0 :=
  (Route.split 5 15 8 9 11 8 23 27 9 15 0 (Route.bc part535) (Route.bc part542))
private theorem part544 : Route 10 15 17 37 32 50 0 :=
  (Route.ab (Route.bc (Route.split 15 17 5 5 18 19 26 24 0 0 32 (Route.bc (Route.ab part526)) (Route.bc (Route.ab part543)))))
private theorem part545 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part7)) part78)
private theorem part546 : Route 2 5 5 1 10 1 3 :=
  (Route.bc (Route.split 2 5 2 3 1 0 3 7 1 2 1 (Route.bc (Route.ab part269)) (Route.bc part545)))
private theorem part547 : Route 2 5 9 1 21 5 1 :=
  (Route.split 2 5 4 5 0 1 11 10 2 3 1 (Route.bc part19) (Route.bc part546))
private theorem part548 : Route 3 4 5 0 8 4 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 2 2 4 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part292))))
private theorem part549 : Route 3 5 9 1 21 6 3 :=
  (Route.split 3 5 4 5 0 1 8 13 4 2 3 (Route.bc part548) part226)
private theorem part550 : Route 5 5 9 2 11 20 4 :=
  (Route.bc (Route.split 5 9 2 3 1 1 5 6 1 3 20 (Route.bc (Route.ab part547)) (Route.bc (Route.ab part549))))
private theorem part551 : Route 5 5 17 6 19 36 0 :=
  (Route.split 5 5 8 9 4 2 8 11 16 20 0 part144 part550)
private theorem part552 : Route 2 5 8 1 18 3 2 :=
  (Route.split 2 5 4 4 1 0 9 9 1 2 2 (Route.bc part14) (Route.bc part380))
private theorem part553 : Route 5 5 8 3 8 16 4 :=
  (Route.bc (Route.split 5 8 2 3 1 2 3 5 2 2 16 (Route.bc (Route.ab part552)) (Route.bc (Route.ab part462))))
private theorem part554 : Route 5 5 17 7 15 35 0 :=
  (Route.split 5 5 8 9 3 4 8 7 16 19 0 part553 part395)
private theorem part555 : Route 5 10 17 13 34 29 0 :=
  (Route.bc (Route.split 5 17 5 5 6 7 19 15 0 0 29 (Route.bc part551) (Route.bc part554)))
private theorem part556 : Route 5 5 8 4 7 17 2 :=
  (Route.split 5 5 4 4 2 2 3 4 9 8 2 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part143)))
private theorem part557 : Route 5 5 17 6 16 39 0 :=
  (Route.split 5 5 8 9 4 2 7 9 17 22 0 part556 part450)
private theorem part558 : Route 2 5 8 1 22 3 1 :=
  (Route.split 2 5 4 4 1 0 11 11 1 2 1 (Route.bc part32) (Route.bc part19))
private theorem part559 : Route 2 5 17 2 43 8 0 :=
  (Route.split 2 5 8 9 1 1 22 21 3 5 0 part558 part547)
private theorem part560 : Route 3 5 9 2 22 6 1 :=
  (Route.split 3 5 4 5 1 1 9 13 3 3 1 (Route.bc part247) (Route.bc part226))
private theorem part561 : Route 3 5 17 3 42 12 0 :=
  (Route.split 3 5 8 9 1 2 20 22 6 6 0 part463 part560)
private theorem part562 : Route 5 5 17 5 20 40 0 :=
  (Route.bc (Route.split 5 17 2 3 2 3 8 12 0 0 40 (Route.bc (Route.ab part559)) (Route.bc (Route.ab part561))))
private theorem part563 : Route 5 10 17 11 36 34 0 :=
  (Route.bc (Route.split 5 17 5 5 6 5 16 20 0 0 34 (Route.bc part557) (Route.bc part562)))
private theorem part564 : Route 10 10 17 24 23 63 0 :=
  (Route.ab (Route.bc (Route.split 10 17 5 5 13 11 29 34 0 0 23 (Route.bc (Route.ab part555)) (Route.bc (Route.ab part563)))))
private theorem part565 : Route 10 17 20 48 46 0 39 :=
  (Route.split 10 17 10 10 24 24 23 23 0 0 39 (Route.bc part564) (Route.bc part564))
private theorem part566 : Route 10 17 35 85 78 0 2 :=
  (Route.split 10 17 15 20 37 48 32 46 0 0 2 (Route.bc part544) part565)
private theorem part567 : Route 17 20 35 163 0 0 14 :=
  (Route.bc (Route.split 17 35 10 10 78 85 0 0 12 2 0 (Route.bc (Route.ab part505)) (Route.bc (Route.ab part566))))
private theorem part568 : Route 17 20 38 177 0 0 0 :=
  (Route.split 17 20 3 35 14 163 0 0 0 0 0 (Route.bc (Route.ab part482)) part567)
theorem route_17_20_38 : Route 17 20 38 177 0 0 0 := part568
private theorem part569 : Route 4 4 9 2 6 9 6 :=
  (Route.bc (Route.split 4 9 2 2 1 1 3 3 3 3 9 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part185))))
private theorem part570 : Route 4 9 10 5 15 15 6 :=
  (Route.split 4 9 4 6 2 3 6 9 6 9 6 (Route.bc part569) (Route.bc part181))
private theorem part571 : Route 5 9 10 6 14 21 6 :=
  (Route.split 5 9 5 5 3 3 6 8 11 10 6 (Route.bc part228) (Route.bc part423))
private theorem part572 : Route 9 9 10 11 9 36 12 :=
  (Route.ab (Route.bc (Route.split 9 10 4 5 5 6 15 21 6 6 9 (Route.bc (Route.ab part570)) (Route.bc (Route.ab part571)))))
private theorem part573 : Route 9 10 17 20 69 23 0 :=
  (Route.split 9 10 8 9 9 11 33 36 11 12 0 (Route.bc (Route.ab part230)) (Route.bc (Route.ab part572)))
private theorem part574 : Route 3 4 9 1 8 4 6 :=
  (Route.split 3 4 4 5 0 1 4 4 2 2 6 part513 part200)
private theorem part575 : Route 3 4 4 1 4 2 5 :=
  (Route.bc (Route.split 3 4 2 2 1 0 2 2 2 3 2 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part175))))
private theorem part576 : Route 3 4 9 2 7 6 4 :=
  (Route.split 3 4 4 5 1 1 4 3 2 4 4 part575 part259)
private theorem part577 : Route 4 6 9 3 10 6 10 :=
  (Route.bc (Route.split 4 9 3 3 1 2 4 6 6 4 6 (Route.bc (Route.ab part574)) (Route.bc (Route.ab part576))))
private theorem part578 : Route 4 9 11 5 18 19 4 :=
  (Route.split 4 9 5 6 2 3 8 10 9 10 4 (Route.bc part204) (Route.bc part577))
private theorem part579 : Route 8 9 11 11 12 35 9 :=
  (Route.ab (Route.bc (Route.split 9 11 4 4 5 6 19 16 4 5 12 (Route.bc (Route.ab part578)) (Route.bc (Route.ab part182)))))
private theorem part580 : Route 4 5 6 2 14 4 3 :=
  (Route.split 4 5 3 3 1 1 7 7 2 2 3 (Route.bc (Route.ab part217)) (Route.bc (Route.ab part217)))
private theorem part581 : Route 2 5 6 0 16 2 3 :=
  (Route.split 2 5 3 3 0 0 8 8 1 1 3 (Route.bc part151) (Route.bc part151))
private theorem part582 : Route 3 3 6 0 4 10 2 :=
  (Route.split 3 3 3 3 0 0 1 3 6 4 2 (Route.bc part149) (Route.bc (Route.ab part224)))
private theorem part583 : Route 3 5 6 1 15 3 3 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 10 1 2 3 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part582))))
private theorem part584 : Route 5 5 6 1 5 15 6 :=
  (Route.bc (Route.split 5 6 2 3 0 1 2 3 3 3 15 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part583))))
private theorem part585 : Route 5 6 9 3 9 9 13 :=
  (Route.split 5 6 4 5 2 1 4 5 3 6 13 (Route.bc (Route.ab part580)) (Route.bc part584))
private theorem part586 : Route 5 9 11 6 17 23 6 :=
  (Route.split 5 9 5 6 3 3 8 9 10 13 6 (Route.bc part423) (Route.bc part585))
private theorem part587 : Route 9 9 11 12 11 39 11 :=
  (Route.ab (Route.bc (Route.split 9 11 4 5 6 6 16 23 5 6 11 (Route.bc (Route.ab part182)) (Route.bc (Route.ab part586)))))
private theorem part588 : Route 9 11 17 23 74 20 0 :=
  (Route.split 9 11 8 9 11 12 35 39 9 11 0 (Route.bc (Route.ab part579)) (Route.bc (Route.ab part587)))
private theorem part589 : Route 9 17 21 43 143 0 0 :=
  (Route.split 9 17 10 11 20 23 69 74 0 0 0 (Route.bc part573) (Route.bc part588))
private theorem part590 : Route 5 5 17 6 18 37 0 :=
  (Route.split 5 5 8 9 4 2 7 11 17 20 0 part556 part550)
private theorem part591 : Route 2 5 9 2 21 4 0 :=
  (Route.split 2 5 4 5 1 1 11 10 1 3 0 (Route.bc part32) (Route.bc part546))
private theorem part592 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part475))))
private theorem part593 : Route 3 5 5 2 11 1 3 :=
  (Route.split 3 5 2 3 1 1 3 8 1 0 3 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part592)))
private theorem part594 : Route 3 5 9 3 20 6 0 :=
  (Route.split 3 5 4 5 1 2 9 11 3 3 0 (Route.bc part247) (Route.bc part593))
private theorem part595 : Route 5 5 9 5 10 18 0 :=
  (Route.bc (Route.split 5 9 2 3 2 3 4 6 0 0 18 (Route.bc (Route.ab part591)) (Route.bc (Route.ab part594))))
private theorem part596 : Route 5 5 17 5 19 41 0 :=
  (Route.split 5 5 8 9 0 5 9 10 23 18 0 part285 part595)
private theorem part597 : Route 5 10 17 11 78 13 0 :=
  (Route.bc (Route.split 5 17 5 5 6 5 37 41 0 0 13 (Route.bc (Route.ab part590)) (Route.bc (Route.ab part596))))
private theorem part598 : Route 3 5 9 2 11 13 1 :=
  (Route.split 3 5 4 5 1 1 6 5 5 8 1 (Route.bc part340) (Route.bc part443))
private theorem part599 : Route 3 5 17 3 21 25 0 :=
  (Route.split 3 5 8 9 1 2 10 11 12 13 0 part342 part598)
private theorem part600 : Route 2 3 5 1 3 3 2 :=
  (Route.split 2 3 2 3 1 0 1 2 1 2 2 (Route.bc part168) part316)
private theorem part601 : Route 3 4 5 1 6 3 5 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 3 2 3 3 (Route.bc (Route.ab part600)) (Route.bc (Route.ab part317))))
private theorem part602 : Route 3 5 8 2 11 10 2 :=
  (Route.split 3 5 4 4 1 1 5 6 5 5 2 (Route.bc part318) (Route.bc part601))
private theorem part603 : Route 3 5 17 4 20 22 0 :=
  (Route.split 3 5 8 9 2 2 11 9 10 12 0 part602 part394)
private theorem part604 : Route 5 6 17 7 47 17 0 :=
  (Route.bc (Route.split 5 17 3 3 3 4 25 22 0 0 17 (Route.bc (Route.ab part599)) (Route.bc (Route.ab part603))))
private theorem part605 : Route 5 11 17 13 84 11 0 :=
  (Route.bc (Route.split 5 17 5 6 6 7 37 47 0 0 11 (Route.bc (Route.ab part590)) (Route.bc part604)))
private theorem part606 : Route 5 17 21 24 162 0 0 :=
  (Route.split 5 17 10 11 11 13 78 84 0 0 0 (Route.bc part597) (Route.bc part605))
private theorem part607 : Route 10 17 21 48 138 0 0 :=
  (Route.ab (Route.bc (Route.split 17 21 5 5 24 24 0 0 0 0 138 (Route.bc (Route.ab part606)) (Route.bc (Route.ab part606)))))
private theorem part608 : Route 17 19 21 91 0 95 0 :=
  (Route.bc (Route.split 17 21 9 10 43 48 0 0 0 0 95 (Route.bc (Route.ab part589)) (Route.bc (Route.ab part607))))
private theorem part609 : Route 5 10 17 12 34 32 0 :=
  (Route.bc (Route.split 5 17 5 5 6 6 17 17 0 0 32 (Route.bc part451) (Route.bc part451)))
private theorem part610 : Route 4 5 5 0 5 6 10 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 3 3 5 5 5 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part66)))))
private theorem part611 : Route 5 5 8 0 11 21 5 :=
  (Route.split 5 5 4 4 0 0 5 6 11 10 5 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part610)))
private theorem part612 : Route 5 5 17 5 21 39 0 :=
  (Route.split 5 5 8 9 0 5 11 10 21 18 0 part611 part595)
private theorem part613 : Route 5 10 17 11 38 33 0 :=
  (Route.bc (Route.split 5 17 5 5 6 5 17 21 0 0 33 (Route.bc part451) (Route.bc part612)))
private theorem part614 : Route 5 17 20 23 72 0 21 :=
  (Route.split 5 17 10 10 12 11 34 38 0 0 21 (Route.bc part609) (Route.bc part613))
private theorem part615 : Route 10 17 20 46 49 0 42 :=
  (Route.ab (Route.bc (Route.split 17 20 5 5 23 23 0 0 21 21 49 (Route.bc (Route.ab part614)) (Route.bc (Route.ab part614)))))
private theorem part616 : Route 3 5 5 1 8 2 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 5 3 3 2 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part225))))
private theorem part617 : Route 3 5 9 2 12 12 1 :=
  (Route.split 3 5 4 5 1 1 4 8 6 6 1 (Route.bc part200) (Route.bc part616))
private theorem part618 : Route 3 5 17 3 22 24 0 :=
  (Route.split 3 5 8 9 1 2 10 12 12 12 0 part342 part617)
private theorem part619 : Route 3 10 17 6 44 21 0 :=
  (Route.bc (Route.split 3 17 5 5 3 3 22 22 0 0 21 (Route.bc part618) (Route.bc part618)))
private theorem part620 : Route 3 5 17 4 16 23 0 :=
  (Route.split 3 5 8 9 2 2 7 9 11 12 0 part291 part394)
private theorem part621 : Route 3 10 17 7 38 20 0 :=
  (Route.bc (Route.split 3 17 5 5 3 4 22 16 0 0 20 (Route.bc part618) (Route.bc part620)))
private theorem part622 : Route 3 17 20 13 82 0 14 :=
  (Route.split 3 17 10 10 6 7 44 38 0 0 14 (Route.bc part619) (Route.bc part621))
private theorem part623 : Route 6 17 20 26 69 0 28 :=
  (Route.ab (Route.bc (Route.split 17 20 3 3 13 13 0 0 14 14 69 (Route.bc (Route.ab part622)) (Route.bc (Route.ab part622)))))
private theorem part624 : Route 11 17 20 49 46 0 49 :=
  (Route.ab (Route.bc (Route.split 17 20 5 6 23 26 0 0 21 28 46 (Route.bc (Route.ab part614)) (Route.bc (Route.ab part623)))))
private theorem part625 : Route 17 20 21 95 0 91 0 :=
  (Route.split 17 20 10 11 46 49 0 0 42 49 0 (Route.bc (Route.ab part615)) (Route.bc (Route.ab part624)))
private theorem part626 : Route 17 21 39 186 0 0 0 :=
  (Route.split 17 21 19 20 91 95 0 0 0 0 0 (Route.bc part608) (Route.bc part625))
theorem route_17_21_39 : Route 17 21 39 186 0 0 0 := part626
private theorem part627 : Route 2 5 10 1 10 5 4 :=
  (Route.split 2 5 5 5 1 0 5 5 2 3 4 part70 part66)
private theorem part628 : Route 2 3 10 1 6 5 2 :=
  (Route.split 2 3 5 5 0 1 3 3 3 2 2 part65 part69)
private theorem part629 : Route 2 6 10 2 12 4 4 :=
  (Route.bc (Route.split 2 10 3 3 1 1 6 6 2 2 4 (Route.bc part628) (Route.bc part628)))
private theorem part630 : Route 2 10 11 3 22 8 3 :=
  (Route.split 2 10 5 6 1 2 10 12 4 4 3 (Route.bc part627) (Route.bc part629))
private theorem part631 : Route 4 10 11 6 19 16 6 :=
  (Route.ab (Route.bc (Route.split 10 11 2 2 3 3 8 8 3 3 19 (Route.bc (Route.ab part630)) (Route.bc (Route.ab part630)))))
private theorem part632 : Route 4 5 10 2 9 8 9 :=
  (Route.split 4 5 5 5 0 2 5 4 5 3 9 part284 part201)
private theorem part633 : Route 4 10 11 5 20 19 5 :=
  (Route.split 4 10 5 6 2 3 9 11 9 10 5 (Route.bc part632) (Route.bc part262))
private theorem part634 : Route 8 10 11 11 14 35 11 :=
  (Route.ab (Route.bc (Route.split 10 11 4 4 6 5 16 19 6 5 14 (Route.bc (Route.ab part631)) (Route.bc (Route.ab part633)))))
private theorem part635 : Route 4 5 10 4 7 7 7 :=
  (Route.split 4 5 5 5 2 2 4 3 3 4 7 part201 part241)
private theorem part636 : Route 4 5 10 2 9 10 8 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 1 1 5 5 4 4 9 (Route.bc (Route.ab part627)) (Route.bc (Route.ab part627)))))
private theorem part637 : Route 5 8 10 6 17 5 15 :=
  (Route.bc (Route.split 5 10 4 4 4 2 7 10 7 8 5 (Route.bc (Route.ab part635)) (Route.bc (Route.ab part636))))
private theorem part638 : Route 4 5 6 2 4 12 3 :=
  (Route.split 4 5 3 3 1 1 2 2 6 6 3 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part200)))
private theorem part639 : Route 2 4 6 0 14 2 2 :=
  (Route.split 2 4 3 3 0 0 7 7 1 1 2 (Route.bc part18) (Route.bc part18))
private theorem part640 : Route 3 4 6 1 13 4 1 :=
  (Route.split 3 4 2 4 0 1 4 9 2 2 1 (Route.bc (Route.ab part345)) (Route.bc part83))
private theorem part641 : Route 4 5 6 1 6 13 3 :=
  (Route.bc (Route.split 4 6 2 3 0 1 2 4 2 1 13 (Route.bc (Route.ab part639)) (Route.bc (Route.ab part640))))
private theorem part642 : Route 4 6 10 3 10 6 11 :=
  (Route.split 4 6 5 5 2 1 4 6 3 3 11 (Route.bc part638) (Route.bc part641))
private theorem part643 : Route 2 3 10 0 6 6 3 :=
  (Route.split 2 3 5 5 0 0 3 3 3 3 3 part65 part65)
private theorem part644 : Route 2 6 10 1 12 5 5 :=
  (Route.bc (Route.split 2 10 3 3 1 0 6 6 2 3 5 (Route.bc part628) (Route.bc part643)))
private theorem part645 : Route 2 3 5 1 0 4 2 :=
  (Route.split 2 3 2 3 0 1 0 0 2 2 2 (Route.bc part63) part357)
private theorem part646 : Route 2 3 10 1 3 7 2 :=
  (Route.split 2 3 5 5 1 0 0 3 4 3 2 part645 part65)
private theorem part647 : Route 2 3 10 1 8 7 1 :=
  (Route.split 2 3 5 5 0 1 4 4 4 3 1 part292 part382)
private theorem part648 : Route 2 6 10 2 11 6 3 :=
  (Route.bc (Route.split 2 10 3 3 1 1 3 8 2 1 6 (Route.bc part646) (Route.bc part647)))
private theorem part649 : Route 4 6 10 3 10 11 8 :=
  (Route.ab (Route.bc (Route.split 6 10 2 2 1 2 5 6 5 3 10 (Route.bc (Route.ab part644)) (Route.bc (Route.ab part648)))))
private theorem part650 : Route 6 8 10 6 17 7 19 :=
  (Route.bc (Route.split 6 10 4 4 3 3 6 11 11 8 7 (Route.bc (Route.ab part642)) (Route.bc (Route.ab part649))))
private theorem part651 : Route 8 10 11 12 12 34 11 :=
  (Route.split 8 10 5 6 6 6 5 7 15 19 11 (Route.bc (Route.ab part637)) (Route.bc (Route.ab part650)))
private theorem part652 : Route 8 11 20 23 26 22 23 :=
  (Route.split 8 11 10 10 11 12 14 12 11 11 23 (Route.bc part634) (Route.bc part651))
private theorem part653 : Route 3 5 5 2 3 3 6 :=
  (Route.split 3 5 2 3 1 1 1 2 1 2 6 (Route.bc (Route.ab part216)) (Route.bc part420))
private theorem part654 : Route 5 5 5 2 3 6 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 0 2 3 3 5 6 3 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part653)))))
private theorem part655 : Route 5 5 9 2 12 21 3 :=
  (Route.split 5 5 4 5 0 2 6 6 10 11 3 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part654)))
private theorem part656 : Route 5 9 10 6 19 6 17 :=
  (Route.split 5 9 5 5 4 2 7 12 3 3 17 (Route.bc part395) (Route.bc part655))
private theorem part657 : Route 3 9 10 4 21 3 10 :=
  (Route.split 3 9 5 5 2 2 9 12 2 1 10 (Route.bc part394) (Route.bc part617))
private theorem part658 : Route 6 9 10 8 17 6 20 :=
  (Route.ab (Route.bc (Route.split 9 10 3 3 4 4 3 3 10 10 17 (Route.bc (Route.ab part657)) (Route.bc (Route.ab part657)))))
private theorem part659 : Route 9 10 11 14 12 37 11 :=
  (Route.split 9 10 5 6 6 8 6 6 17 20 11 (Route.bc (Route.ab part656)) (Route.bc (Route.ab part658)))
private theorem part660 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part78 part391)
private theorem part661 : Route 2 3 11 1 16 3 1 :=
  (Route.split 2 3 5 6 1 0 7 9 1 2 1 part216 part660)
private theorem part662 : Route 2 6 11 2 32 2 2 :=
  (Route.bc (Route.split 2 11 3 3 1 1 16 16 1 1 2 (Route.bc part661) (Route.bc part661)))
private theorem part663 : Route 2 9 11 3 48 1 3 :=
  (Route.bc (Route.split 2 11 3 6 1 2 16 32 1 2 1 (Route.bc part661) (Route.bc part662)))
private theorem part664 : Route 2 4 11 1 23 4 1 :=
  (Route.split 2 4 5 6 0 1 11 12 2 2 1 part19 part252)
private theorem part665 : Route 2 5 5 1 10 2 2 :=
  (Route.split 2 5 2 3 1 0 2 8 1 1 2 (Route.bc part197) (Route.bc part151))
private theorem part666 : Route 2 5 11 1 26 4 2 :=
  (Route.split 2 5 5 6 1 0 10 16 2 2 2 part665 part581)
private theorem part667 : Route 2 9 11 2 49 3 3 :=
  (Route.bc (Route.split 2 11 4 5 1 1 23 26 1 2 3 (Route.bc part664) (Route.bc part666)))
private theorem part668 : Route 4 9 11 5 46 4 6 :=
  (Route.ab (Route.bc (Route.split 9 11 2 2 3 2 1 3 3 3 46 (Route.bc (Route.ab part663)) (Route.bc (Route.ab part667)))))
private theorem part669 : Route 6 9 11 7 44 7 9 :=
  (Route.ab (Route.bc (Route.split 9 11 2 4 2 5 3 4 3 6 44 (Route.bc (Route.ab part667)) (Route.bc (Route.ab part668)))))
private theorem part670 : Route 9 10 11 12 11 39 15 :=
  (Route.bc (Route.split 9 11 4 6 5 7 4 7 6 9 39 (Route.bc (Route.ab part668)) (Route.bc (Route.ab part669))))
private theorem part671 : Route 9 11 20 26 23 26 25 :=
  (Route.split 9 11 10 10 14 12 12 11 11 15 25 (Route.bc part659) (Route.bc part670))
private theorem part672 : Route 11 17 20 49 48 0 48 :=
  (Route.bc (Route.split 11 20 8 9 23 26 22 26 23 25 0 (Route.bc (Route.ab part652)) (Route.bc (Route.ab part671))))
private theorem part673 : Route 2 3 5 0 4 1 4 :=
  (Route.split 2 3 2 3 0 0 2 2 0 1 4 (Route.bc part7) part90)
private theorem part674 : Route 3 4 5 0 5 4 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 1 2 4 4 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part673))))
private theorem part675 : Route 4 5 6 1 6 12 4 :=
  (Route.split 4 5 3 3 0 1 4 2 6 6 4 (Route.bc (Route.ab part674)) (Route.bc (Route.ab part200)))
private theorem part676 : Route 1 3 4 0 4 3 0 :=
  (Route.split 1 3 2 2 0 0 1 3 2 1 0 (Route.bc part237) (Route.bc part62))
private theorem part677 : Route 3 3 4 0 4 7 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 0 3 4 0 1 4 (Route.bc (Route.ab part676)) (Route.bc (Route.ab part244)))))
private theorem part678 : Route 3 4 5 0 6 2 7 :=
  (Route.split 3 4 2 3 0 0 2 4 1 1 7 (Route.bc (Route.ab part18)) (Route.bc part677))
private theorem part679 : Route 4 5 6 2 4 11 4 :=
  (Route.split 4 5 3 3 2 0 2 2 4 7 4 (Route.bc (Route.ab part240)) (Route.bc (Route.ab part678)))
private theorem part680 : Route 4 6 10 3 10 8 10 :=
  (Route.split 4 6 5 5 1 2 6 4 4 4 10 (Route.bc part675) (Route.bc part679))
private theorem part681 : Route 4 10 11 5 18 19 6 :=
  (Route.split 4 10 5 6 2 3 8 10 9 10 6 (Route.bc part302) (Route.bc part680))
private theorem part682 : Route 8 10 11 11 12 36 12 :=
  (Route.ab (Route.bc (Route.split 10 11 4 4 6 5 17 19 6 6 12 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part681)))))
private theorem part683 : Route 10 11 17 23 75 27 0 :=
  (Route.split 10 11 8 9 11 12 36 39 12 15 0 (Route.bc (Route.ab part682)) (Route.bc (Route.ab part670)))
private theorem part684 : Route 5 6 8 3 22 8 4 :=
  (Route.split 5 6 4 4 1 2 12 10 4 4 4 (Route.bc (Route.ab part675)) (Route.bc (Route.ab part180)))
private theorem part685 : Route 6 8 10 6 16 8 19 :=
  (Route.split 6 8 5 5 3 3 8 8 4 4 19 (Route.bc (Route.ab part684)) (Route.bc (Route.ab part684)))
private theorem part686 : Route 6 10 17 14 33 39 0 :=
  (Route.split 6 10 8 9 6 8 16 17 19 20 0 (Route.bc part685) (Route.bc part658))
private theorem part687 : Route 10 11 17 25 73 22 0 :=
  (Route.bc (Route.split 10 17 5 6 11 14 34 39 0 0 22 (Route.bc (Route.ab part563)) (Route.bc (Route.ab part686))))
private theorem part688 : Route 11 17 20 48 49 0 50 :=
  (Route.split 11 17 10 10 23 25 27 22 0 0 50 (Route.bc (Route.ab part683)) (Route.bc (Route.ab part687)))
private theorem part689 : Route 17 20 22 97 0 98 0 :=
  (Route.split 17 20 11 11 49 48 0 0 48 50 0 (Route.bc (Route.ab part672)) (Route.bc (Route.ab part688)))
private theorem part690 : Route 5 6 17 6 48 19 0 :=
  (Route.bc (Route.split 5 17 3 3 3 3 24 24 0 0 19 (Route.bc (Route.ab part618)) (Route.bc (Route.ab part618))))
private theorem part691 : Route 6 10 17 13 36 41 0 :=
  (Route.bc (Route.split 6 17 5 5 6 7 19 17 0 0 41 (Route.bc (Route.ab part690)) (Route.bc (Route.ab part604))))
private theorem part692 : Route 10 11 17 24 74 25 0 :=
  (Route.bc (Route.split 10 17 5 6 11 13 33 41 0 0 25 (Route.bc (Route.ab part613)) (Route.bc (Route.ab part691))))
private theorem part693 : Route 3 5 8 2 11 9 2 :=
  (Route.split 3 5 4 4 1 1 6 5 4 5 2 (Route.bc part293) (Route.bc part318))
private theorem part694 : Route 3 5 9 2 10 12 2 :=
  (Route.split 3 5 4 5 1 1 5 5 5 7 2 (Route.bc part318) (Route.bc part421))
private theorem part695 : Route 3 5 17 4 21 21 0 :=
  (Route.split 3 5 8 9 2 2 11 10 9 12 0 part693 part694)
private theorem part696 : Route 5 6 17 7 45 18 0 :=
  (Route.bc (Route.split 5 17 3 3 4 3 21 24 0 0 18 (Route.bc (Route.ab part695)) (Route.bc (Route.ab part618))))
private theorem part697 : Route 5 11 17 12 85 13 0 :=
  (Route.bc (Route.split 5 17 5 6 5 7 40 45 0 0 13 (Route.bc (Route.ab part562)) (Route.bc part696)))
private theorem part698 : Route 10 11 17 25 72 24 0 :=
  (Route.ab (Route.bc (Route.split 11 17 5 5 12 13 13 11 0 0 72 (Route.bc (Route.ab part697)) (Route.bc (Route.ab part605)))))
private theorem part699 : Route 10 17 22 49 146 0 0 :=
  (Route.split 10 17 11 11 24 25 74 72 0 0 0 (Route.bc part692) (Route.bc part698))
private theorem part700 : Route 17 20 22 98 0 97 0 :=
  (Route.bc (Route.split 17 22 10 10 49 49 0 0 0 0 97 (Route.bc (Route.ab part699)) (Route.bc (Route.ab part699))))
private theorem part701 : Route 17 22 40 195 0 0 0 :=
  (Route.split 17 22 20 20 97 98 0 0 0 0 0 (Route.bc part689) (Route.bc part700))
theorem route_17_22_40 : Route 17 22 40 195 0 0 0 := part701
private theorem part702 : Route 4 5 6 1 3 7 10 :=
  (Route.split 4 5 2 4 0 1 2 1 2 5 10 (Route.bc (Route.ab part19)) (Route.bc part196))
private theorem part703 : Route 4 5 11 3 7 10 8 :=
  (Route.split 4 5 5 6 2 1 4 3 3 7 8 part201 part702)
private theorem part704 : Route 2 6 6 1 6 3 5 :=
  (Route.split 2 6 3 3 0 1 3 3 2 1 5 (Route.bc part346) (Route.bc part92))
private theorem part705 : Route 4 6 6 2 5 6 10 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 3 3 5 5 5 (Route.bc (Route.ab part704)) (Route.bc (Route.ab part704)))))
private theorem part706 : Route 4 6 11 3 12 10 9 :=
  (Route.split 4 6 5 6 1 2 7 5 4 6 9 (Route.bc part305) part705)
private theorem part707 : Route 4 11 11 6 19 7 17 :=
  (Route.bc (Route.split 4 11 5 6 3 3 7 12 8 9 7 (Route.bc part703) (Route.bc part706)))
private theorem part708 : Route 4 11 20 12 33 12 11 :=
  (Route.split 4 11 9 11 6 6 14 19 5 7 11 (Route.bc part203) part707)
private theorem part709 : Route 2 10 12 3 24 9 3 :=
  (Route.split 2 10 6 6 2 1 12 12 4 5 3 (Route.bc part629) (Route.bc part644))
private theorem part710 : Route 4 10 12 6 21 18 6 :=
  (Route.ab (Route.bc (Route.split 10 12 2 2 3 3 9 9 3 3 21 (Route.bc (Route.ab part709)) (Route.bc (Route.ab part709)))))
private theorem part711 : Route 4 12 20 12 42 12 12 :=
  (Route.split 4 12 10 10 6 6 21 21 6 6 12 (Route.bc part710) (Route.bc part710))
private theorem part712 : Route 4 20 23 24 75 23 0 :=
  (Route.split 4 20 11 12 12 12 33 42 11 12 0 (Route.bc part708) (Route.bc part711))
private theorem part713 : Route 8 20 23 48 51 46 0 :=
  (Route.ab (Route.bc (Route.split 20 23 4 4 24 24 23 23 0 0 51 (Route.bc (Route.ab part712)) (Route.bc (Route.ab part712)))))
private theorem part714 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part164 part24)
private theorem part715 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part714) (Route.bc part269)))
private theorem part716 : Route 4 5 5 1 7 2 10 :=
  (Route.bc (Route.split 4 5 2 3 1 0 3 4 3 7 2 (Route.bc (Route.ab part715)) (Route.bc (Route.ab part290))))
private theorem part717 : Route 5 5 7 3 3 16 5 :=
  (Route.split 5 5 3 4 2 1 1 2 6 10 5 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part716)))
private theorem part718 : Route 5 5 11 4 5 26 4 :=
  (Route.split 5 5 4 7 1 3 2 3 10 16 4 (Route.bc (Route.ab part716)) part717)
private theorem part719 : Route 5 5 6 3 5 13 3 :=
  (Route.split 5 5 2 4 1 2 2 3 4 9 3 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part201)))
private theorem part720 : Route 5 5 11 3 10 27 3 :=
  (Route.split 5 5 5 6 0 3 5 5 14 13 3 (Route.bc part449) part719)
private theorem part721 : Route 5 10 11 7 15 23 7 :=
  (Route.bc (Route.split 5 11 5 5 4 3 5 10 4 3 23 (Route.bc part718) (Route.bc part720)))
private theorem part722 : Route 2 5 5 1 13 1 2 :=
  (Route.bc (Route.split 2 5 2 3 0 1 6 7 1 1 1 (Route.bc (Route.ab part436)) (Route.bc part216)))
private theorem part723 : Route 5 5 5 2 3 5 12 :=
  (Route.split 5 5 2 3 1 1 1 2 2 3 12 (Route.bc (Route.ab part722)) (Route.bc (Route.ab part226)))
private theorem part724 : Route 5 5 11 3 8 27 4 :=
  (Route.split 5 5 5 6 2 1 3 5 12 15 4 (Route.bc part723) part584)
private theorem part725 : Route 5 10 11 6 18 24 7 :=
  (Route.bc (Route.split 5 11 5 5 3 3 10 8 3 4 24 (Route.bc part720) (Route.bc part724)))
private theorem part726 : Route 5 11 20 13 33 14 17 :=
  (Route.split 5 11 10 10 7 6 15 18 7 7 17 (Route.bc part721) (Route.bc part725))
private theorem part727 : Route 3 5 6 1 7 3 7 :=
  (Route.split 3 5 2 4 0 1 3 4 1 2 7 (Route.bc (Route.ab part151)) (Route.bc part217))
private theorem part728 : Route 3 5 10 1 13 5 7 :=
  (Route.split 3 5 4 6 0 1 6 7 2 3 7 (Route.bc part486) part727)
private theorem part729 : Route 3 5 10 2 11 5 6 :=
  (Route.split 3 5 4 6 1 1 4 7 2 3 6 (Route.bc part217) part727)
private theorem part730 : Route 3 5 20 3 24 10 5 :=
  (Route.split 3 5 10 10 1 2 13 11 5 5 5 part728 part729)
private theorem part731 : Route 5 6 20 6 20 21 10 :=
  (Route.bc (Route.split 5 20 3 3 3 3 10 10 5 5 21 (Route.bc (Route.ab part730)) (Route.bc (Route.ab part730))))
private theorem part732 : Route 5 6 10 4 10 9 12 :=
  (Route.bc (Route.split 5 10 3 3 2 2 5 5 6 6 9 (Route.bc (Route.ab part729)) (Route.bc (Route.ab part729))))
private theorem part733 : Route 3 5 10 3 11 4 5 :=
  (Route.split 3 5 5 5 1 2 5 6 3 1 5 part421 part276)
private theorem part734 : Route 5 6 10 4 9 10 12 :=
  (Route.bc (Route.split 5 10 3 3 1 3 5 4 7 5 10 (Route.bc (Route.ab part728)) (Route.bc (Route.ab part733))))
private theorem part735 : Route 5 6 20 8 19 19 8 :=
  (Route.split 5 6 10 10 4 4 10 9 9 10 8 part732 part734)
private theorem part736 : Route 5 12 20 14 39 13 18 :=
  (Route.bc (Route.split 5 20 6 6 6 8 20 19 10 8 13 (Route.bc part731) (Route.bc part735)))
private theorem part737 : Route 5 20 23 27 72 35 0 :=
  (Route.split 5 20 11 12 13 14 33 39 17 18 0 (Route.bc part726) (Route.bc part736))
private theorem part738 : Route 9 20 23 51 48 58 0 :=
  (Route.ab (Route.bc (Route.split 20 23 4 5 24 27 23 35 0 0 48 (Route.bc (Route.ab part712)) (Route.bc (Route.ab part737)))))
private theorem part739 : Route 17 20 23 99 0 104 0 :=
  (Route.ab (Route.bc (Route.split 20 23 8 9 48 51 46 58 0 0 0 (Route.bc (Route.ab part713)) (Route.bc (Route.ab part738)))))
private theorem part740 : Route 8 11 11 12 13 14 34 :=
  (Route.ab (Route.bc (Route.split 11 11 4 4 6 6 7 7 17 17 13 (Route.bc (Route.ab part707)) (Route.bc (Route.ab part707)))))
private theorem part741 : Route 8 11 21 23 27 25 23 :=
  (Route.split 8 11 10 11 11 12 14 13 11 14 23 (Route.bc part634) part740)
private theorem part742 : Route 5 5 5 2 4 5 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 1 2 3 4 7 4 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part421)))))
private theorem part743 : Route 5 5 9 4 9 19 2 :=
  (Route.split 5 5 4 5 2 2 4 5 8 11 2 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part742)))
private theorem part744 : Route 3 5 9 2 11 11 2 :=
  (Route.split 3 5 4 5 1 1 6 5 4 7 2 (Route.bc part293) (Route.bc part421))
private theorem part745 : Route 5 6 9 4 24 9 3 :=
  (Route.bc (Route.split 5 9 3 3 2 2 13 11 1 2 9 (Route.bc (Route.ab part598)) (Route.bc (Route.ab part744))))
private theorem part746 : Route 5 9 11 8 43 5 5 :=
  (Route.split 5 9 5 6 4 4 19 24 2 3 5 (Route.bc (Route.ab part743)) (Route.bc part745))
private theorem part747 : Route 9 11 11 15 12 14 36 :=
  (Route.split 9 11 5 6 8 7 5 7 5 9 36 (Route.bc (Route.ab part746)) (Route.bc (Route.ab part669)))
private theorem part748 : Route 9 11 21 27 23 29 24 :=
  (Route.split 9 11 10 11 12 15 11 12 15 14 24 (Route.bc part670) part747)
private theorem part749 : Route 11 17 21 50 54 0 47 :=
  (Route.bc (Route.split 11 21 8 9 23 27 25 29 23 24 0 (Route.bc (Route.ab part741)) (Route.bc (Route.ab part748))))
private theorem part750 : Route 2 6 11 2 12 5 4 :=
  (Route.bc (Route.split 2 11 3 3 1 1 6 6 2 2 5 (Route.bc part359) (Route.bc part359)))
private theorem part751 : Route 2 6 21 3 24 10 3 :=
  (Route.split 2 6 10 11 1 2 12 12 5 5 3 part644 part750)
private theorem part752 : Route 4 6 21 6 21 20 6 :=
  (Route.ab (Route.bc (Route.split 6 21 2 2 3 3 10 10 3 3 21 (Route.bc (Route.ab part751)) (Route.bc (Route.ab part751)))))
private theorem part753 : Route 6 8 21 12 40 15 12 :=
  (Route.bc (Route.split 6 21 4 4 6 6 20 20 6 6 15 (Route.bc (Route.ab part752)) (Route.bc (Route.ab part752))))
private theorem part754 : Route 3 4 6 0 12 3 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 2 2 3 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part346))))
private theorem part755 : Route 4 5 6 1 4 11 6 :=
  (Route.bc (Route.split 4 6 2 3 1 0 1 3 2 4 11 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part754))))
private theorem part756 : Route 4 6 10 3 9 10 9 :=
  (Route.split 4 6 5 5 2 1 5 4 4 6 9 (Route.bc part180) (Route.bc part755))
private theorem part757 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part474)))))
private theorem part758 : Route 3 5 5 1 8 0 8 :=
  (Route.split 3 5 2 3 0 1 4 4 0 0 8 (Route.bc (Route.ab part757)) (Route.bc part592))
private theorem part759 : Route 3 5 10 2 11 3 7 :=
  (Route.split 3 5 5 5 1 1 8 3 0 3 7 part758 part393)
private theorem part760 : Route 5 6 10 4 8 9 13 :=
  (Route.bc (Route.split 5 10 3 3 2 2 5 3 6 7 9 (Route.bc (Route.ab part729)) (Route.bc (Route.ab part759))))
private theorem part761 : Route 6 9 10 7 19 5 22 :=
  (Route.bc (Route.split 6 10 4 5 3 4 10 9 9 13 5 (Route.bc (Route.ab part756)) (Route.bc (Route.ab part760))))
private theorem part762 : Route 4 5 5 2 4 2 10 :=
  (Route.split 4 5 2 3 1 1 1 3 1 1 10 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part461)))
private theorem part763 : Route 5 5 6 3 4 14 3 :=
  (Route.split 5 5 2 4 1 2 2 2 4 10 3 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part762)))
private theorem part764 : Route 3 3 6 0 3 3 6 :=
  (Route.split 3 3 3 3 0 0 1 2 2 1 6 part149 (Route.ab part149))
private theorem part765 : Route 3 5 6 0 7 3 9 :=
  (Route.bc (Route.split 3 6 2 3 0 0 4 3 3 6 3 (Route.bc (Route.ab part351)) (Route.bc part764)))
private theorem part766 : Route 3 5 6 2 5 3 6 :=
  (Route.split 3 5 2 4 1 1 1 4 1 2 6 (Route.bc (Route.ab part216)) (Route.bc part217))
private theorem part767 : Route 5 6 6 2 6 5 15 :=
  (Route.bc (Route.split 5 6 3 3 0 2 3 3 9 6 5 (Route.bc (Route.ab part765)) (Route.bc (Route.ab part766))))
private theorem part768 : Route 5 6 11 5 10 8 12 :=
  (Route.split 5 6 5 6 3 2 4 6 3 5 12 (Route.bc part763) part767)
private theorem part769 : Route 6 9 11 8 18 7 21 :=
  (Route.bc (Route.split 6 11 4 5 3 5 10 8 9 12 7 (Route.bc (Route.ab part706)) (Route.bc (Route.ab part768))))
private theorem part770 : Route 6 9 21 15 37 12 14 :=
  (Route.split 6 9 10 11 7 8 19 18 5 7 14 part761 part769)
private theorem part771 : Route 6 17 21 27 77 0 26 :=
  (Route.bc (Route.split 6 21 8 9 12 15 40 37 12 14 0 (Route.bc part753) (Route.bc part770)))
private theorem part772 : Route 12 17 21 54 50 0 52 :=
  (Route.ab (Route.bc (Route.split 17 21 6 6 27 27 0 0 26 26 50 (Route.bc (Route.ab part771)) (Route.bc (Route.ab part771)))))
private theorem part773 : Route 17 21 23 104 0 99 0 :=
  (Route.split 17 21 11 12 50 54 0 0 47 52 0 (Route.bc (Route.ab part749)) (Route.bc (Route.ab part772)))
private theorem part774 : Route 17 23 41 203 0 0 0 :=
  (Route.split 17 23 20 21 99 104 0 0 0 0 0 (Route.bc part739) (Route.bc part773))
theorem route_17_23_41 : Route 17 23 41 203 0 0 0 := part774

end RectangularH3.SplitRoute26
