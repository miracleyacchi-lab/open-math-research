import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part2 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part1)
private theorem part3 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part2) (Route.bc part2)))
private theorem part4 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part2) (Route.bc part3))
private theorem part5 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part4))))))
private theorem part6 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))
private theorem part7 : Route 3 4 6 0 12 0 6 :=
  (Route.split 3 4 3 3 0 0 6 6 0 0 6 (Route.bc part6) (Route.bc part6))
private theorem part8 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part1) (Route.bc part1))
private theorem part9 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part10 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part8)) part9)
private theorem part11 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part12 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part11) (Route.bc part11))
private theorem part13 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part12)) (Route.bc (Route.ab (Route.bc part12))))
private theorem part14 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part13) (Route.bc part13))
private theorem part15 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part16 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part15)
private theorem part17 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part16) (Route.bc part11))
private theorem part18 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part12)))
private theorem part19 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part13 part18)
private theorem part20 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part19))))
private theorem part21 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part10)) part20)
private theorem part22 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part11) part12)
private theorem part23 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part23)))
private theorem part25 : Route 2 4 6 0 12 0 4 :=
  (Route.split 2 4 3 3 0 0 6 6 0 0 4 (Route.bc part24) (Route.bc part24))
private theorem part26 : Route 4 4 6 1 1 11 6 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 2 4 11 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part25))))
private theorem part27 : Route 4 6 7 1 1 12 11 :=
  (Route.split 4 6 3 4 0 1 0 1 6 6 11 (Route.bc (Route.ab part7)) (Route.bc part26))
private theorem part28 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part11)
private theorem part29 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28))))
private theorem part30 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part28)) (Route.bc part29))
private theorem part31 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part22) (Route.bc part30))
private theorem part32 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part11) part17)
private theorem part33 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part28)) (Route.bc part32))
private theorem part34 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part29) part33)
private theorem part35 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part31)))))
private theorem part36 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part35))))
private theorem part37 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part12)) part13)
private theorem part38 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part22)) (Route.bc part9))
private theorem part39 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part37)) (Route.bc part38))
private theorem part40 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part41 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part40)))
private theorem part42 : Route 1 1 5 0 2 4 0 :=
  (Route.split 1 1 2 3 0 0 1 1 2 2 0 part41 part28)
private theorem part43 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part11 part28)
private theorem part44 : Route 1 2 5 0 7 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 3 0 0 2 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part43))))
private theorem part45 : Route 2 2 2 0 0 0 4 :=
  (Route.bc (Route.split 2 2 1 1 0 0 0 0 2 2 0 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8))))
private theorem part46 : Route 2 2 5 0 3 7 0 :=
  (Route.split 2 2 2 3 0 0 0 3 4 3 0 (Route.bc part45) part9)
private theorem part47 : Route 2 3 5 0 5 7 0 :=
  (Route.bc (Route.split 2 5 1 2 0 0 2 3 0 0 7 (Route.bc (Route.ab part44)) (Route.bc part46)))
private theorem part48 : Route 3 4 5 0 12 5 1 :=
  (Route.bc (Route.split 3 5 2 2 0 0 5 7 1 0 5 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part47))))
private theorem part49 : Route 3 5 7 1 20 1 4 :=
  (Route.split 3 5 3 4 1 0 8 12 0 1 4 (Route.bc (Route.ab part36)) (Route.bc part48))
private theorem part50 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part28) (Route.bc part28)))
private theorem part51 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part28) (Route.bc part50))
private theorem part52 : Route 1 3 5 0 6 3 0 :=
  (Route.split 1 3 2 3 0 0 3 3 1 2 0 (Route.bc part22) (Route.bc part51))
private theorem part53 : Route 2 3 5 0 6 6 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 3 3 0 0 6 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part52)))))
private theorem part54 : Route 3 3 5 0 6 9 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 0 3 6 0 0 6 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part53)))))
private theorem part55 : Route 3 4 5 0 12 6 0 :=
  (Route.bc (Route.split 3 5 2 2 0 0 6 6 0 0 6 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part53))))
private theorem part56 : Route 3 5 7 0 21 0 6 :=
  (Route.split 3 5 3 4 0 0 9 12 0 0 6 (Route.bc (Route.ab part54)) (Route.bc part55))
private theorem part57 : Route 5 6 7 1 1 20 10 :=
  (Route.bc (Route.split 5 7 3 3 1 0 1 0 4 6 20 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part56))))
private theorem part58 : Route 6 7 9 2 32 21 0 :=
  (Route.split 6 7 4 5 1 1 12 20 11 10 0 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part57)))
private theorem part59 : Route 3 3 9 0 12 15 0 :=
  (Route.split 3 3 4 5 0 0 6 6 6 9 0 part6 part54)
private theorem part60 : Route 3 6 9 0 24 15 0 :=
  (Route.bc (Route.split 3 9 3 3 0 0 12 12 0 0 15 (Route.bc part59) (Route.bc part59)))
private theorem part61 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part22) (Route.bc part22))
private theorem part62 : Route 1 3 9 0 12 5 0 :=
  (Route.split 1 3 4 5 0 0 6 6 2 3 0 part61 part52)
private theorem part63 : Route 2 3 9 0 12 10 0 :=
  (Route.ab (Route.bc (Route.split 3 9 1 1 0 0 5 5 0 0 12 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part62)))))
private theorem part64 : Route 2 6 9 0 24 10 0 :=
  (Route.bc (Route.split 2 9 3 3 0 0 12 12 0 0 10 (Route.bc part63) (Route.bc part63)))
private theorem part65 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part32))))
private theorem part66 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part65)))
private theorem part67 : Route 2 4 6 1 10 0 3 :=
  (Route.split 2 4 3 3 0 1 6 4 0 0 3 (Route.bc part24) (Route.bc part66))
private theorem part68 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part37 part23)
private theorem part69 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part40)) part11)
private theorem part70 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part69) (Route.bc part28)))
private theorem part71 : Route 2 3 3 0 5 0 3 :=
  (Route.split 2 3 1 2 0 0 2 3 0 0 3 (Route.bc (Route.ab part70)) (Route.bc part9))
private theorem part72 : Route 2 3 6 0 8 1 3 :=
  (Route.split 2 3 3 3 0 0 5 3 0 1 3 part71 part38)
private theorem part73 : Route 2 5 6 0 13 1 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 5 8 2 3 1 (Route.bc (Route.ab part68)) (Route.bc part72)))
private theorem part74 : Route 2 6 9 1 23 8 0 :=
  (Route.split 2 6 4 5 1 0 10 13 3 5 0 (Route.bc part67) (Route.bc part73))
private theorem part75 : Route 4 6 9 1 23 18 0 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 0 1 10 8 0 0 23 (Route.bc (Route.ab part64)) (Route.bc (Route.ab part74)))))
private theorem part76 : Route 6 7 9 1 33 23 0 :=
  (Route.bc (Route.split 6 9 3 4 0 1 15 18 0 0 23 (Route.bc (Route.ab part60)) (Route.bc (Route.ab part75))))
private theorem part77 : Route 7 9 12 3 44 0 31 :=
  (Route.split 7 9 6 6 2 1 21 23 0 0 31 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part76)))
private theorem part78 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 1 part65 part37)
private theorem part79 : Route 2 2 6 0 0 6 2 :=
  (Route.split 2 2 3 3 0 0 0 0 3 3 2 part23 part23)
private theorem part80 : Route 2 2 12 1 1 10 1 :=
  (Route.split 2 2 6 6 1 0 1 0 4 6 1 part78 part79)
private theorem part81 : Route 2 2 12 0 2 10 2 :=
  (Route.split 2 2 6 6 0 0 1 1 5 5 2 part68 part68)
private theorem part82 : Route 2 4 12 1 20 1 3 :=
  (Route.bc (Route.split 2 12 2 2 1 0 10 10 1 2 1 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part81))))
private theorem part83 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part32)) (Route.bc part9))
private theorem part84 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part38 part83)
private theorem part85 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part9) (Route.bc part9))
private theorem part86 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part9) part85)
private theorem part87 : Route 2 3 12 1 15 1 2 :=
  (Route.split 2 3 6 6 1 0 6 9 1 0 2 part84 part86)
private theorem part88 : Route 2 5 12 1 25 1 4 :=
  (Route.bc (Route.split 2 12 2 3 0 1 10 15 2 2 1 (Route.bc (Route.ab part81)) (Route.bc part87)))
private theorem part89 : Route 2 9 12 2 45 0 7 :=
  (Route.bc (Route.split 2 12 4 5 1 1 20 25 3 4 0 (Route.bc part82) (Route.bc part88)))
private theorem part90 : Route 4 9 12 4 43 0 14 :=
  (Route.ab (Route.bc (Route.split 9 12 2 2 2 2 0 0 7 7 43 (Route.bc (Route.ab part89)) (Route.bc (Route.ab part89)))))
private theorem part91 : Route 8 9 12 8 39 0 28 :=
  (Route.ab (Route.bc (Route.split 9 12 4 4 4 4 0 0 14 14 39 (Route.bc (Route.ab part90)) (Route.bc (Route.ab part90)))))
private theorem part92 : Route 9 12 15 11 0 59 36 :=
  (Route.split 9 12 7 8 3 8 0 0 31 28 36 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part91)))
private theorem part93 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part11 part11)
private theorem part94 : Route 1 1 9 0 4 5 0 :=
  (Route.split 1 1 4 5 0 0 2 2 2 3 0 part93 part43)
private theorem part95 : Route 1 2 9 0 8 5 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 4 4 0 0 5 (Route.bc part94) (Route.bc part94)))
private theorem part96 : Route 1 4 9 0 16 5 0 :=
  (Route.bc (Route.split 1 9 2 2 0 0 8 8 0 0 5 (Route.bc part95) (Route.bc part95)))
private theorem part97 : Route 1 7 9 0 28 5 0 :=
  (Route.bc (Route.split 1 9 3 4 0 0 12 16 0 0 5 (Route.bc part62) (Route.bc part96)))
private theorem part98 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12)))
private theorem part99 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part98 part13)
private theorem part100 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part23 part99)
private theorem part101 : Route 2 4 7 0 12 1 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 6 6 2 2 1 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100))))
private theorem part102 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part37)) (Route.bc part83))
private theorem part103 : Route 2 2 5 0 5 5 0 :=
  (Route.split 2 2 2 3 0 0 2 3 2 3 0 (Route.bc (Route.ab part98)) part9)
private theorem part104 : Route 2 4 5 0 10 5 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 0 0 5 (Route.bc part103) (Route.bc part103)))
private theorem part105 : Route 2 5 7 1 15 0 4 :=
  (Route.split 2 5 3 4 1 0 5 10 0 0 4 (Route.bc part102) (Route.bc part104))
private theorem part106 : Route 2 7 9 1 27 8 0 :=
  (Route.split 2 7 4 5 0 1 12 15 4 4 0 (Route.bc part101) (Route.bc part105))
private theorem part107 : Route 3 7 9 1 27 13 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 1 5 8 0 0 27 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part106)))))
private theorem part108 : Route 2 7 9 0 28 10 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 1 0 0 5 5 0 0 28 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part97)))))
private theorem part109 : Route 4 7 9 1 27 18 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 0 1 10 8 0 0 27 (Route.bc (Route.ab part108)) (Route.bc (Route.ab part106)))))
private theorem part110 : Route 7 7 9 2 26 31 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 1 1 13 18 0 0 26 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part109)))))
private theorem part111 : Route 4 7 9 2 26 16 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 1 1 8 8 0 0 26 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part106)))))
private theorem part112 : Route 7 8 9 3 34 25 0 :=
  (Route.bc (Route.split 7 9 4 4 2 1 16 18 0 0 25 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part109))))
private theorem part113 : Route 7 9 15 5 65 0 23 :=
  (Route.split 7 9 7 8 2 3 31 34 0 0 23 (Route.bc (Route.ab part110)) (Route.bc part112))
private theorem part114 : Route 9 14 15 10 0 60 46 :=
  (Route.bc (Route.split 9 15 7 7 5 5 0 0 23 23 60 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part113))))
private theorem part115 : Route 9 15 26 21 0 82 49 :=
  (Route.split 9 15 12 14 11 10 0 0 36 46 49 (Route.bc part92) (Route.bc part114))
private theorem part116 : Route 2 9 14 2 54 0 7 :=
  (Route.split 2 9 7 7 1 1 27 27 0 0 7 (Route.bc part106) (Route.bc part106))
private theorem part117 : Route 2 9 26 4 99 0 5 :=
  (Route.split 2 9 12 14 2 2 45 54 0 0 5 part89 part116)
private theorem part118 : Route 4 9 26 8 95 0 10 :=
  (Route.ab (Route.bc (Route.split 9 26 2 2 4 4 0 0 5 5 95 (Route.bc (Route.ab part117)) (Route.bc (Route.ab part117)))))
private theorem part119 : Route 8 9 26 16 87 0 20 :=
  (Route.ab (Route.bc (Route.split 9 26 4 4 8 8 0 0 10 10 87 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part118)))))
private theorem part120 : Route 9 16 26 32 0 71 40 :=
  (Route.bc (Route.split 9 26 8 8 16 16 0 0 20 20 71 (Route.bc (Route.ab part119)) (Route.bc (Route.ab part119))))
private theorem part121 : Route 9 26 31 53 0 89 50 :=
  (Route.split 9 26 15 16 21 32 0 0 49 40 50 (Route.bc part115) (Route.bc part120))
private theorem part122 : Route 4 6 9 2 22 16 0 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 8 8 0 0 22 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part74)))))
private theorem part123 : Route 6 8 9 3 34 21 0 :=
  (Route.bc (Route.split 6 9 4 4 1 2 18 16 0 0 21 (Route.bc (Route.ab part75)) (Route.bc (Route.ab part122))))
private theorem part124 : Route 8 9 13 6 46 0 31 :=
  (Route.split 8 9 6 7 3 3 21 25 0 0 31 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part112)))
private theorem part125 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part37 part37)
private theorem part126 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part78))))
private theorem part127 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part10) (Route.bc part10))
private theorem part128 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part10) part127)
private theorem part129 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part128))))
private theorem part130 : Route 4 6 8 2 2 16 7 :=
  (Route.split 4 6 4 4 1 1 1 1 8 8 7 (Route.bc part129) (Route.bc part129))
private theorem part131 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part12 part12)
private theorem part132 : Route 2 2 4 0 0 4 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 4 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part131))))
private theorem part133 : Route 2 2 8 0 1 7 2 :=
  (Route.split 2 2 4 4 0 0 0 1 4 3 2 part132 part99)
private theorem part134 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part98 part18)
private theorem part135 : Route 2 2 8 1 1 6 1 :=
  (Route.split 2 2 4 4 0 1 1 0 3 3 1 part99 part134)
private theorem part136 : Route 2 4 8 1 2 6 3 :=
  (Route.bc (Route.split 2 8 2 2 1 0 1 1 1 2 6 (Route.bc part135) (Route.bc part133)))
private theorem part137 : Route 2 6 8 1 3 6 5 :=
  (Route.bc (Route.split 2 8 2 4 0 1 1 2 2 3 6 (Route.bc part133) (Route.bc part136)))
private theorem part138 : Route 3 4 6 0 2 8 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 1 1 3 3 8 (Route.bc (Route.ab part72)) (Route.bc (Route.ab part72))))
private theorem part139 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part29))))
private theorem part140 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part12)) (Route.ab part18))
private theorem part141 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part139)) (Route.bc part140))
private theorem part142 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part141)))
private theorem part143 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part85)) part142)
private theorem part144 : Route 3 6 8 1 3 11 7 :=
  (Route.split 3 6 4 4 0 1 2 1 6 5 7 (Route.bc part138) (Route.bc part143))
private theorem part145 : Route 5 6 8 2 2 17 12 :=
  (Route.ab (Route.bc (Route.split 6 8 2 3 1 1 6 11 5 7 2 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part144)))))
private theorem part146 : Route 6 8 9 4 33 19 0 :=
  (Route.split 6 8 4 5 2 2 16 17 7 12 0 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part145)))
private theorem part147 : Route 8 9 13 7 44 0 30 :=
  (Route.split 8 9 6 7 4 3 19 25 0 0 30 (Route.bc (Route.ab part146)) (Route.bc (Route.ab part112)))
private theorem part148 : Route 8 9 26 13 90 0 24 :=
  (Route.split 8 9 13 13 6 7 46 44 0 0 24 part124 part147)
private theorem part149 : Route 9 16 26 29 0 74 44 :=
  (Route.bc (Route.split 9 26 8 8 13 16 0 0 24 20 74 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part119))))
private theorem part150 : Route 9 26 31 50 0 93 53 :=
  (Route.split 9 26 15 16 21 29 0 0 49 44 53 (Route.bc part115) (Route.bc part149))
private theorem part151 : Route 9 26 62 103 0 182 0 :=
  (Route.split 9 26 31 31 53 50 0 0 89 93 0 part121 part150)
private theorem part152 : Route 1 2 7 0 7 0 1 :=
  (Route.split 1 2 3 4 0 0 3 4 0 0 1 part22 part131)
private theorem part153 : Route 2 2 7 0 0 7 2 :=
  (Route.bc (Route.split 2 7 1 1 0 0 0 0 1 1 7 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part152))))
private theorem part154 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part65 part99)
private theorem part155 : Route 2 2 14 1 1 12 1 :=
  (Route.split 2 2 7 7 0 1 0 1 7 5 1 part153 part154)
private theorem part156 : Route 2 2 14 0 2 12 2 :=
  (Route.split 2 2 7 7 0 0 1 1 6 6 2 part100 part100)
private theorem part157 : Route 2 4 14 1 24 1 3 :=
  (Route.bc (Route.split 2 14 2 2 1 0 12 12 1 2 1 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part156))))
private theorem part158 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43))))
private theorem part159 : Route 1 4 5 0 12 2 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 6 6 0 0 2 (Route.bc part158) (Route.bc part158)))
private theorem part160 : Route 1 5 7 0 21 0 2 :=
  (Route.split 1 5 3 4 0 0 9 12 0 0 2 (Route.bc part31) (Route.bc part159))
private theorem part161 : Route 2 5 7 0 21 0 4 :=
  (Route.ab (Route.bc (Route.split 5 7 1 1 0 0 0 0 2 2 21 (Route.bc (Route.ab part160)) (Route.bc (Route.ab part160)))))
private theorem part162 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30)))))
private theorem part163 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part37) (Route.bc (Route.ab part139)))
private theorem part164 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part162 part163)
private theorem part165 : Route 2 5 7 1 16 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 0 5 11 1 2 1 (Route.bc (Route.ab part154)) (Route.bc part164)))
private theorem part166 : Route 2 5 14 1 37 1 3 :=
  (Route.split 2 5 7 7 0 1 21 16 0 1 3 part161 part165)
private theorem part167 : Route 2 9 14 2 61 0 6 :=
  (Route.bc (Route.split 2 14 4 5 1 1 24 37 3 3 0 (Route.bc part157) (Route.bc part166)))
private theorem part168 : Route 3 4 9 0 20 12 0 :=
  (Route.bc (Route.split 3 9 2 2 0 0 10 10 0 0 12 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63))))
private theorem part169 : Route 3 7 9 0 35 12 0 :=
  (Route.bc (Route.split 3 9 3 4 0 0 15 20 0 0 12 (Route.bc (Route.ab part59)) (Route.bc part168)))
private theorem part170 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part38))))
private theorem part171 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part50) (Route.bc part50))
private theorem part172 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part9) (Route.bc part65))
private theorem part173 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part172))))
private theorem part174 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part170 part173)
private theorem part175 : Route 2 3 6 1 6 5 0 :=
  (Route.split 2 3 3 3 0 1 3 3 3 2 0 (Route.bc part38) (Route.bc part83))
private theorem part176 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part30)) (Route.bc (Route.ab (Route.bc part30))))))
private theorem part177 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part176)))
private theorem part178 : Route 3 3 6 0 7 9 1 :=
  (Route.split 3 3 3 3 0 0 2 5 6 3 1 (Route.bc (Route.ab part177)) (Route.bc (Route.ab (Route.bc part170))))
private theorem part179 : Route 3 5 6 1 14 6 1 :=
  (Route.bc (Route.split 3 6 2 3 1 0 5 9 0 1 6 (Route.bc (Route.ab part175)) (Route.bc (Route.ab part178))))
private theorem part180 : Route 3 6 7 2 19 1 5 :=
  (Route.split 3 6 2 5 1 1 5 14 0 1 5 (Route.bc (Route.ab part175)) (Route.bc part179))
private theorem part181 : Route 3 7 9 3 25 9 0 :=
  (Route.split 3 7 3 6 1 2 6 19 4 5 0 (Route.bc (Route.ab part174)) (Route.bc part180))
private theorem part182 : Route 3 9 14 3 60 0 9 :=
  (Route.split 3 9 7 7 0 3 35 25 0 0 9 (Route.bc part169) (Route.bc part181))
private theorem part183 : Route 5 9 14 5 58 0 15 :=
  (Route.ab (Route.bc (Route.split 9 14 2 3 2 3 0 0 6 9 58 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part182)))))
private theorem part184 : Route 9 10 14 10 0 53 30 :=
  (Route.bc (Route.split 9 14 5 5 5 5 0 0 15 15 53 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183))))
private theorem part185 : Route 4 9 14 4 59 0 12 :=
  (Route.ab (Route.bc (Route.split 9 14 2 2 2 2 0 0 6 6 59 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part167)))))
private theorem part186 : Route 2 4 4 0 8 0 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 4 4 2 2 0 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part132))))
private theorem part187 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part13) (Route.ab (Route.bc part13)))
private theorem part188 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part187) (Route.bc (Route.ab part10)))
private theorem part189 : Route 4 4 4 0 1 7 8 :=
  (Route.split 4 4 2 2 0 0 0 1 4 3 8 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part188)))
private theorem part190 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part19) (Route.bc part99)))
private theorem part191 : Route 4 4 4 2 1 5 5 :=
  (Route.ab (Route.bc (Route.split 4 4 2 2 1 1 3 2 2 3 1 (Route.bc (Route.ab (Route.bc part190))) (Route.bc (Route.ab part190)))))
private theorem part192 : Route 4 4 8 2 2 13 5 :=
  (Route.split 4 4 4 4 0 2 1 1 8 5 5 (Route.bc part189) part191)
private theorem part193 : Route 4 4 14 3 3 24 4 :=
  (Route.split 4 4 6 8 1 2 1 2 11 13 4 part26 part192)
private theorem part194 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part98 part37)
private theorem part195 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part194) (Route.bc part194)))
private theorem part196 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part171)))))
private theorem part197 : Route 3 4 5 1 1 8 3 :=
  (Route.split 3 4 2 3 0 1 0 1 4 4 3 (Route.bc (Route.ab part196)) (Route.bc part173))
private theorem part198 : Route 4 5 5 1 12 1 7 :=
  (Route.bc (Route.split 4 5 2 3 0 1 4 8 4 3 1 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part197))))
private theorem part199 : Route 2 2 9 1 1 7 1 :=
  (Route.split 2 2 4 5 1 0 0 1 3 4 1 part134 part194)
private theorem part200 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part139)))
private theorem part201 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part51)) (Route.bc (Route.ab (Route.bc part51))))))
private theorem part202 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part139)) part201)
private theorem part203 : Route 2 3 9 0 15 2 2 :=
  (Route.split 2 3 4 5 0 0 8 7 0 2 2 part200 part202)
private theorem part204 : Route 2 5 9 1 22 1 3 :=
  (Route.bc (Route.split 2 9 2 3 1 0 7 15 1 2 1 (Route.bc (Route.ab part199)) (Route.bc part203)))
private theorem part205 : Route 4 5 9 2 21 2 6 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 1 1 3 3 21 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part204)))))
private theorem part206 : Route 4 5 14 3 33 3 5 :=
  (Route.split 4 5 5 9 1 2 12 21 1 2 5 part198 part205)
private theorem part207 : Route 4 9 14 6 57 0 9 :=
  (Route.bc (Route.split 4 14 4 5 3 3 24 33 4 5 0 (Route.bc (Route.ab part193)) (Route.bc part206)))
private theorem part208 : Route 8 9 14 10 53 0 21 :=
  (Route.ab (Route.bc (Route.split 9 14 4 4 4 6 0 0 12 9 53 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part207)))))
private theorem part209 : Route 9 13 14 15 0 48 36 :=
  (Route.bc (Route.split 9 14 5 8 5 10 0 0 15 21 48 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part208))))
private theorem part210 : Route 9 14 23 25 0 66 38 :=
  (Route.split 9 14 10 13 10 15 0 0 30 36 38 (Route.bc part184) (Route.bc part209))
private theorem part211 : Route 2 4 8 0 14 1 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 7 7 2 2 1 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133))))
private theorem part212 : Route 4 4 8 0 2 14 8 :=
  (Route.bc (Route.split 4 8 2 2 0 0 1 1 4 4 14 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part211))))
private theorem part213 : Route 3 4 4 0 8 0 6 :=
  (Route.split 3 4 2 2 0 0 4 4 0 0 6 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24)))
private theorem part214 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 1 0 1 4 1 0 5 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part24)))
private theorem part215 : Route 3 4 8 1 13 1 5 :=
  (Route.split 3 4 4 4 0 1 8 5 0 1 5 part213 part214)
private theorem part216 : Route 4 5 8 1 2 13 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 1 1 4 5 13 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part215))))
private theorem part217 : Route 4 8 9 1 4 17 13 :=
  (Route.split 4 8 4 5 0 1 2 2 8 9 13 (Route.bc part212) (Route.bc part216))
private theorem part218 : Route 2 2 9 0 1 8 2 :=
  (Route.split 2 2 4 5 0 0 0 1 4 4 2 part132 part194)
private theorem part219 : Route 2 4 9 0 2 8 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 1 1 2 2 8 (Route.bc part218) (Route.bc part218)))
private theorem part220 : Route 2 4 9 1 2 7 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 1 1 1 2 7 (Route.bc part199) (Route.bc part218)))
private theorem part221 : Route 2 8 9 1 4 7 7 :=
  (Route.bc (Route.split 2 9 4 4 0 1 2 2 4 3 7 (Route.bc part219) (Route.bc part220)))
private theorem part222 : Route 3 4 4 0 0 4 8 :=
  (Route.bc (Route.split 3 4 2 2 0 0 0 0 4 4 4 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part196))))
private theorem part223 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part196))))
private theorem part224 : Route 3 4 8 1 1 14 3 :=
  (Route.split 3 4 4 4 0 1 0 1 8 6 3 (Route.bc part222) (Route.bc part223))
private theorem part225 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part50) part51)
private theorem part226 : Route 2 3 5 0 5 0 4 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 2 2 5 (Route.bc (Route.ab part225)) (Route.bc (Route.ab part225)))))
private theorem part227 : Route 3 4 5 0 0 5 8 :=
  (Route.bc (Route.split 3 5 2 2 0 0 0 0 4 4 5 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part226))))
private theorem part228 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part65) part83)
private theorem part229 : Route 3 4 5 2 1 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 2 0 1 4 1 3 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part228))))
private theorem part230 : Route 3 5 8 2 1 13 3 :=
  (Route.split 3 5 4 4 0 2 0 1 8 5 3 (Route.bc part227) (Route.bc part229))
private theorem part231 : Route 3 8 9 3 2 6 12 :=
  (Route.split 3 8 4 5 1 2 1 1 3 3 12 (Route.bc part224) (Route.bc part230))
private theorem part232 : Route 5 8 9 4 1 13 19 :=
  (Route.ab (Route.bc (Route.split 8 9 2 3 1 3 7 6 7 12 1 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part231)))))
private theorem part233 : Route 8 9 9 5 30 0 32 :=
  (Route.bc (Route.split 8 9 4 5 1 4 17 13 13 19 0 (Route.bc (Route.ab part217)) (Route.bc (Route.ab part232))))
private theorem part234 : Route 8 9 14 6 50 0 31 :=
  (Route.split 8 9 7 7 3 3 25 25 0 0 31 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part112)))
private theorem part235 : Route 8 9 23 11 80 0 26 :=
  (Route.split 8 9 9 14 5 6 30 50 0 0 26 part233 part234)
private theorem part236 : Route 9 16 23 22 0 69 52 :=
  (Route.bc (Route.split 9 23 8 8 11 11 0 0 26 26 69 (Route.bc (Route.ab part235)) (Route.bc (Route.ab part235))))
private theorem part237 : Route 9 23 30 47 0 90 44 :=
  (Route.split 9 23 14 16 25 22 0 0 38 52 44 (Route.bc part210) (Route.bc part236))
private theorem part238 : Route 9 23 32 44 0 104 47 :=
  (Route.split 9 23 16 16 22 22 0 0 52 52 47 (Route.bc part236) (Route.bc part236))
private theorem part239 : Route 9 23 62 91 0 194 0 :=
  (Route.split 9 23 30 32 47 44 0 0 90 104 0 part237 part238)
private theorem part240 : Route 9 46 62 182 0 103 0 :=
  (Route.bc (Route.split 9 62 23 23 91 91 0 0 0 0 103 (Route.bc part239) (Route.bc part239)))
private theorem part241 : Route 9 62 72 285 0 0 0 :=
  (Route.split 9 62 26 46 103 182 0 0 0 0 0 (Route.bc part151) (Route.bc part240))
theorem route_9_62_72 : Route 9 62 72 285 0 0 0 := part241
private theorem part242 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part11) (Route.bc (Route.ab part41)))
private theorem part243 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part11) part242)
private theorem part244 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part243))))
private theorem part245 : Route 2 3 4 0 6 3 1 :=
  (Route.split 2 3 2 2 0 0 4 2 1 2 1 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part37)))
private theorem part246 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10)))
private theorem part247 : Route 2 4 7 0 16 1 3 :=
  (Route.split 2 4 3 4 0 0 6 10 1 0 3 (Route.bc part245) part246)
private theorem part248 : Route 2 7 9 1 31 7 0 :=
  (Route.split 2 7 4 5 0 1 16 15 3 4 0 (Route.bc part247) (Route.bc part105))
private theorem part249 : Route 7 7 9 3 25 29 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 1 2 13 16 0 0 25 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part111)))))
private theorem part250 : Route 7 9 9 4 32 0 28 :=
  (Route.split 7 9 2 7 1 3 7 25 0 0 28 (Route.bc (Route.ab part248)) (Route.bc part249))
private theorem part251 : Route 4 8 9 2 3 14 14 :=
  (Route.ab (Route.bc (Route.split 8 9 2 2 1 1 7 7 7 7 3 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part221)))))
private theorem part252 : Route 2 2 3 0 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 2 0 0 3 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part70)))))
private theorem part253 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part15 part40)
private theorem part254 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part40 (Route.ab part253))
private theorem part255 : Route 1 2 3 1 3 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 2 0 0 1 (Route.bc part254) (Route.bc part69)))
private theorem part256 : Route 1 3 3 1 4 0 1 :=
  (Route.split 1 3 1 2 0 1 1 3 0 0 1 (Route.bc part28) (Route.bc part255))
private theorem part257 : Route 1 3 3 0 5 0 2 :=
  (Route.split 1 3 1 2 0 0 2 3 0 0 2 (Route.bc part69) (Route.bc part70))
private theorem part258 : Route 2 3 3 1 4 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 4 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part257)))))
private theorem part259 : Route 2 3 5 1 7 0 3 :=
  (Route.split 2 3 2 3 0 1 3 4 0 0 3 (Route.bc part252) part258)
private theorem part260 : Route 2 3 9 1 11 0 3 :=
  (Route.split 2 3 4 5 0 1 4 7 0 0 3 part196 part259)
private theorem part261 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part9) part38)
private theorem part262 : Route 2 3 9 0 12 1 3 :=
  (Route.split 2 3 4 5 0 0 6 6 0 1 3 part85 part261)
private theorem part263 : Route 3 4 9 1 1 11 6 :=
  (Route.bc (Route.split 3 9 2 2 1 0 0 1 3 3 11 (Route.bc (Route.ab part260)) (Route.bc (Route.ab part262))))
private theorem part264 : Route 4 5 9 1 19 1 10 :=
  (Route.bc (Route.split 4 9 2 3 0 1 8 11 4 6 1 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part263))))
private theorem part265 : Route 2 2 3 1 2 2 0 :=
  (Route.bc (Route.split 2 3 1 1 0 1 2 0 0 0 2 (Route.bc (Route.ab part70)) (Route.bc (Route.ab part32))))
private theorem part266 : Route 2 3 4 1 5 0 2 :=
  (Route.split 2 3 2 2 0 1 3 2 0 0 2 (Route.bc part9) (Route.bc part265))
private theorem part267 : Route 2 3 9 1 11 1 2 :=
  (Route.split 2 3 4 5 1 0 5 6 0 1 2 part266 part261)
private theorem part268 : Route 3 4 9 1 2 11 5 :=
  (Route.bc (Route.split 3 9 2 2 1 0 1 1 2 3 11 (Route.bc (Route.ab part267)) (Route.bc (Route.ab part262))))
private theorem part269 : Route 4 5 9 2 18 1 8 :=
  (Route.bc (Route.split 4 9 2 3 1 1 7 11 3 5 1 (Route.bc (Route.ab part220)) (Route.bc (Route.ab part268))))
private theorem part270 : Route 5 8 9 3 2 17 18 :=
  (Route.bc (Route.split 5 9 4 4 1 2 1 1 10 8 17 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part269))))
private theorem part271 : Route 8 9 9 5 31 0 32 :=
  (Route.bc (Route.split 8 9 4 5 2 3 14 17 14 18 0 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part270))))
private theorem part272 : Route 9 9 15 9 0 60 27 :=
  (Route.split 9 9 7 8 4 5 0 0 28 32 27 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part271)))
private theorem part273 : Route 2 4 8 0 18 1 3 :=
  (Route.split 2 4 4 4 0 0 8 10 1 0 3 part188 part246)
private theorem part274 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part43) (Route.bc part43)))
private theorem part275 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part276 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part253)
private theorem part277 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part275 part276)
private theorem part278 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part277) (Route.bc (Route.ab part43))))
private theorem part279 : Route 2 2 5 1 3 4 0 :=
  (Route.ab (Route.bc (Route.split 2 5 1 1 0 1 3 1 0 0 3 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part278)))))
private theorem part280 : Route 2 4 5 1 8 4 0 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 5 0 0 4 (Route.bc part279) (Route.bc part103)))
private theorem part281 : Route 2 5 8 1 18 0 4 :=
  (Route.split 2 5 4 4 0 1 10 8 0 0 4 (Route.bc part104) (Route.bc part280))
private theorem part282 : Route 2 8 9 1 36 7 0 :=
  (Route.split 2 8 4 5 0 1 18 18 3 4 0 (Route.bc part273) (Route.bc part281))
private theorem part283 : Route 8 9 9 4 32 0 33 :=
  (Route.split 8 9 2 7 1 3 7 25 0 0 33 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part112)))
private theorem part284 : Route 9 9 15 8 0 61 28 :=
  (Route.split 9 9 7 8 4 4 0 0 28 33 28 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part283)))
private theorem part285 : Route 9 15 18 17 0 55 52 :=
  (Route.split 9 15 9 9 9 8 0 0 27 28 52 (Route.bc part272) (Route.bc part284))
private theorem part286 : Route 8 9 18 9 63 0 28 :=
  (Route.split 8 9 9 9 5 4 31 32 0 0 28 part271 part283)
private theorem part287 : Route 9 16 18 18 0 54 56 :=
  (Route.bc (Route.split 9 18 8 8 9 9 0 0 28 28 54 (Route.bc (Route.ab part286)) (Route.bc (Route.ab part286))))
private theorem part288 : Route 9 18 31 35 0 108 37 :=
  (Route.split 9 18 15 16 17 18 0 0 52 56 37 (Route.bc part285) (Route.bc part287))
private theorem part289 : Route 4 4 7 0 1 13 8 :=
  (Route.split 4 4 3 4 0 0 0 1 6 7 8 (Route.bc (Route.ab part213)) part189)
private theorem part290 : Route 2 2 7 1 0 6 1 :=
  (Route.split 2 2 3 4 0 1 0 0 3 3 1 part23 part134)
private theorem part291 : Route 2 4 7 1 12 0 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 6 6 1 2 0 (Route.bc (Route.ab part290)) (Route.bc (Route.ab part100))))
private theorem part292 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part1 part11)
private theorem part293 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part2 part292)
private theorem part294 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part293) (Route.bc part293)))
private theorem part295 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part293) (Route.bc part294)))
private theorem part296 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part174))))
private theorem part297 : Route 4 5 7 2 2 11 7 :=
  (Route.bc (Route.split 4 7 2 3 1 1 0 2 3 4 11 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part296))))
private theorem part298 : Route 4 7 9 2 3 15 11 :=
  (Route.split 4 7 4 5 0 2 1 2 8 7 11 (Route.bc part289) (Route.bc part297))
private theorem part299 : Route 2 4 7 0 2 6 4 :=
  (Route.bc (Route.split 2 7 2 2 0 0 1 1 2 2 6 (Route.bc part100) (Route.bc part100)))
private theorem part300 : Route 3 3 4 0 0 4 6 :=
  (Route.split 3 3 2 2 0 0 0 0 2 2 6 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part162)))
private theorem part301 : Route 3 4 7 1 1 12 3 :=
  (Route.split 3 4 3 4 0 1 0 1 6 6 3 (Route.bc part300) (Route.bc part223))
private theorem part302 : Route 4 5 7 1 18 1 7 :=
  (Route.bc (Route.split 4 7 2 3 0 1 6 12 4 3 1 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part301))))
private theorem part303 : Route 2 3 5 1 7 3 0 :=
  (Route.bc (Route.split 2 5 1 2 0 1 3 4 0 0 3 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part279))))
private theorem part304 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part102)))))
private theorem part305 : Route 3 5 5 2 8 0 6 :=
  (Route.split 3 5 2 3 1 1 3 5 0 0 6 (Route.bc (Route.ab part303)) (Route.bc part304))
private theorem part306 : Route 1 5 5 0 10 0 3 :=
  (Route.split 1 5 2 3 0 0 4 6 0 0 3 (Route.bc part274) (Route.bc part52))
private theorem part307 : Route 2 5 5 0 10 0 6 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 3 3 10 (Route.bc (Route.ab part306)) (Route.bc (Route.ab part306)))))
private theorem part308 : Route 2 5 5 0 10 1 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 4 6 2 3 1 (Route.bc (Route.ab part194)) (Route.bc part261)))
private theorem part309 : Route 4 5 5 0 10 1 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 6 5 10 (Route.bc (Route.ab part307)) (Route.bc (Route.ab part308)))))
private theorem part310 : Route 5 5 7 2 1 17 8 :=
  (Route.split 5 5 3 4 2 0 0 1 6 11 8 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part309)))
private theorem part311 : Route 5 7 9 3 2 15 16 :=
  (Route.split 5 7 4 5 1 2 1 1 7 8 16 (Route.bc (Route.ab part302)) (Route.bc part310))
private theorem part312 : Route 7 9 9 5 30 0 27 :=
  (Route.bc (Route.split 7 9 4 5 2 3 15 15 11 16 0 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part311))))
private theorem part313 : Route 9 9 15 10 0 59 25 :=
  (Route.split 9 9 7 8 5 5 0 0 27 32 25 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part233)))
private theorem part314 : Route 9 15 18 18 0 53 51 :=
  (Route.split 9 15 9 9 10 8 0 0 25 28 51 (Route.bc part313) (Route.bc part284))
private theorem part315 : Route 8 9 18 9 62 0 28 :=
  (Route.split 8 9 9 9 5 4 30 32 0 0 28 part233 part283)
private theorem part316 : Route 9 16 18 18 0 53 56 :=
  (Route.bc (Route.split 9 18 8 8 9 9 0 0 28 28 53 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part315))))
private theorem part317 : Route 9 18 31 36 0 107 35 :=
  (Route.split 9 18 15 16 18 18 0 0 51 56 35 (Route.bc part314) (Route.bc part316))
private theorem part318 : Route 9 31 36 71 0 72 72 :=
  (Route.split 9 31 18 18 35 36 0 0 37 35 72 (Route.bc part288) (Route.bc part317))
private theorem part319 : Route 2 2 17 0 2 15 2 :=
  (Route.split 2 2 8 9 0 0 1 1 7 8 2 part133 part218)
private theorem part320 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part98 part65)
private theorem part321 : Route 2 2 9 1 0 8 1 :=
  (Route.split 2 2 4 5 0 1 0 0 4 4 1 part132 part320)
private theorem part322 : Route 2 2 17 1 1 15 1 :=
  (Route.split 2 2 8 9 0 1 1 0 7 8 1 part133 part321)
private theorem part323 : Route 2 4 17 1 30 1 3 :=
  (Route.bc (Route.split 2 17 2 2 0 1 15 15 2 1 1 (Route.bc (Route.ab part319)) (Route.bc (Route.ab part322))))
private theorem part324 : Route 2 2 10 1 1 8 1 :=
  (Route.split 2 2 5 5 0 1 1 0 4 4 1 part194 part320)
private theorem part325 : Route 1 3 5 0 10 0 1 :=
  (Route.split 1 3 2 3 0 0 4 6 0 0 1 (Route.bc part29) part30)
private theorem part326 : Route 2 3 5 0 10 0 2 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 0 0 1 1 10 (Route.bc (Route.ab part325)) (Route.bc (Route.ab part325)))))
private theorem part327 : Route 2 3 10 0 17 2 2 :=
  (Route.split 2 3 5 5 0 0 10 7 0 2 2 part326 part202)
private theorem part328 : Route 2 5 10 1 25 1 3 :=
  (Route.bc (Route.split 2 10 2 3 1 0 8 17 1 2 1 (Route.bc (Route.ab part324)) (Route.bc part327)))
private theorem part329 : Route 2 5 17 1 46 1 3 :=
  (Route.split 2 5 7 10 0 1 21 25 0 1 3 part161 part328)
private theorem part330 : Route 2 9 17 2 76 0 6 :=
  (Route.bc (Route.split 2 17 4 5 1 1 30 46 3 3 0 (Route.bc part323) (Route.bc part329)))
private theorem part331 : Route 4 9 17 4 74 0 12 :=
  (Route.ab (Route.bc (Route.split 9 17 2 2 2 2 0 0 6 6 74 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part330)))))
private theorem part332 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part23) part38)
private theorem part333 : Route 2 3 5 0 0 5 3 :=
  (Route.split 2 3 2 3 0 0 0 0 2 3 3 (Route.bc part23) part5)
private theorem part334 : Route 2 3 10 0 3 8 3 :=
  (Route.split 2 3 5 5 0 0 3 0 3 5 3 part332 part333)
private theorem part335 : Route 3 4 10 0 16 3 6 :=
  (Route.bc (Route.split 3 10 2 2 0 0 8 8 3 3 3 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part334))))
private theorem part336 : Route 3 5 5 2 11 0 4 :=
  (Route.split 3 5 2 3 1 1 4 7 0 0 4 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part304)))
private theorem part337 : Route 3 5 5 1 13 0 5 :=
  (Route.split 3 5 2 3 0 1 6 7 0 0 5 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part304)))
private theorem part338 : Route 3 5 10 3 24 0 3 :=
  (Route.split 3 5 5 5 2 1 11 13 0 0 3 part336 part337)
private theorem part339 : Route 3 9 10 3 40 0 9 :=
  (Route.bc (Route.split 3 10 4 5 0 3 16 24 6 3 0 (Route.bc part335) (Route.bc part338)))
private theorem part340 : Route 3 9 17 3 75 0 9 :=
  (Route.split 3 9 7 10 0 3 35 40 0 0 9 (Route.bc part169) part339)
private theorem part341 : Route 5 9 17 5 73 0 15 :=
  (Route.ab (Route.bc (Route.split 9 17 2 3 2 3 0 0 6 9 73 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part340)))))
private theorem part342 : Route 9 9 17 9 0 69 27 :=
  (Route.bc (Route.split 9 17 4 5 4 5 0 0 12 15 69 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part341))))
private theorem part343 : Route 9 9 32 17 0 130 19 :=
  (Route.split 9 9 15 17 8 9 0 0 61 69 19 part284 part342)
private theorem part344 : Route 9 18 32 34 0 113 38 :=
  (Route.bc (Route.split 9 32 9 9 17 17 0 0 19 19 113 (Route.bc part343) (Route.bc part343)))
private theorem part345 : Route 1 2 4 0 4 2 0 :=
  (Route.split 1 2 2 2 0 0 2 2 1 1 0 (Route.bc part12) (Route.bc part12))
private theorem part346 : Route 1 4 4 0 8 0 2 :=
  (Route.split 1 4 2 2 0 0 4 4 0 0 2 (Route.bc part345) (Route.bc part345))
private theorem part347 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part188)))))
private theorem part348 : Route 2 3 5 0 9 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 2 2 0 0 9 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31)))))
private theorem part349 : Route 3 4 5 1 6 8 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 4 0 0 8 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part348))))
private theorem part350 : Route 3 4 9 1 14 13 0 :=
  (Route.split 3 4 4 5 0 1 8 6 5 8 0 (Route.bc part347) part349)
private theorem part351 : Route 3 9 11 2 41 0 12 :=
  (Route.split 3 9 4 7 1 1 14 27 0 0 12 (Route.bc part350) (Route.bc part107))
private theorem part352 : Route 3 9 18 3 68 0 11 :=
  (Route.split 3 9 7 11 1 2 27 41 0 0 11 (Route.bc part107) part351)
private theorem part353 : Route 6 9 18 6 65 0 22 :=
  (Route.ab (Route.bc (Route.split 9 18 3 3 3 3 0 0 11 11 65 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part352)))))
private theorem part354 : Route 9 9 18 9 0 62 33 :=
  (Route.bc (Route.split 9 18 3 6 3 6 0 0 11 22 62 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part353))))
private theorem part355 : Route 9 15 18 15 0 56 55 :=
  (Route.bc (Route.split 9 18 6 9 6 9 0 0 22 33 56 (Route.bc (Route.ab part353)) (Route.bc part354)))
private theorem part356 : Route 2 4 8 0 2 7 4 :=
  (Route.bc (Route.split 2 8 2 2 0 0 1 1 2 2 7 (Route.bc part133) (Route.bc part133)))
private theorem part357 : Route 2 8 8 1 4 6 7 :=
  (Route.bc (Route.split 2 8 4 4 0 1 2 2 4 3 6 (Route.bc part356) (Route.bc part136)))
private theorem part358 : Route 4 8 8 2 3 13 13 :=
  (Route.ab (Route.bc (Route.split 8 8 2 2 1 1 6 7 7 6 3 (Route.bc (Route.ab part357)) (Route.bc (Route.ab (Route.bc part357))))))
private theorem part359 : Route 2 6 8 2 3 5 4 :=
  (Route.bc (Route.split 2 8 2 4 1 1 1 2 1 3 5 (Route.bc part135) (Route.bc part136)))
private theorem part360 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part68) (Route.bc part78)))
private theorem part361 : Route 2 4 6 0 2 5 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 1 2 2 5 (Route.bc part68) (Route.bc part68)))
private theorem part362 : Route 2 6 8 1 4 7 4 :=
  (Route.split 2 6 4 4 1 0 2 2 3 4 4 (Route.bc part360) (Route.bc part361))
private theorem part363 : Route 4 6 8 3 2 12 8 :=
  (Route.ab (Route.bc (Route.split 6 8 2 2 2 1 5 7 4 4 2 (Route.bc (Route.ab part359)) (Route.bc (Route.ab part362)))))
private theorem part364 : Route 4 8 10 5 4 13 10 :=
  (Route.split 4 8 4 6 2 3 2 2 5 8 10 (Route.bc part192) (Route.bc part363))
private theorem part365 : Route 4 8 18 7 7 26 8 :=
  (Route.split 4 8 8 10 2 5 3 4 13 13 8 part358 part364)
private theorem part366 : Route 2 5 8 0 20 0 5 :=
  (Route.split 2 5 4 4 0 0 10 10 0 0 5 (Route.bc part104) (Route.bc part104))
private theorem part367 : Route 2 4 5 1 7 3 1 :=
  (Route.split 2 4 2 3 0 1 4 3 1 2 1 (Route.bc (Route.ab part14)) (Route.bc part172))
private theorem part368 : Route 2 2 5 0 4 6 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 2 2 0 0 6 (Route.bc (Route.ab part158)) (Route.bc (Route.ab part158))))
private theorem part369 : Route 2 4 5 0 12 4 0 :=
  (Route.bc (Route.split 2 5 2 2 0 0 6 6 0 0 4 (Route.bc (Route.ab part368)) (Route.bc (Route.ab part368))))
private theorem part370 : Route 2 5 8 1 19 1 3 :=
  (Route.split 2 5 4 4 1 0 7 12 1 0 3 (Route.bc part367) (Route.bc part369))
private theorem part371 : Route 4 5 8 1 19 1 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 0 1 0 1 5 3 19 (Route.bc (Route.ab part366)) (Route.bc (Route.ab part370)))))
private theorem part372 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part99) (Route.bc part99)))
private theorem part373 : Route 4 4 5 1 7 9 1 :=
  (Route.split 4 4 2 3 0 1 3 4 4 5 1 (Route.bc (Route.ab part372)) (Route.bc (Route.ab part142)))
private theorem part374 : Route 4 5 8 2 18 2 6 :=
  (Route.split 4 5 4 4 1 1 9 9 1 1 6 (Route.bc (Route.ab part373)) (Route.bc (Route.ab part373)))
private theorem part375 : Route 5 8 8 3 3 14 17 :=
  (Route.split 5 8 4 4 1 2 1 2 8 6 17 (Route.bc (Route.ab part371)) (Route.bc (Route.ab part374)))
private theorem part376 : Route 2 2 10 0 2 8 2 :=
  (Route.split 2 2 5 5 0 0 1 1 4 4 2 part194 part194)
private theorem part377 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part9) part83)
private theorem part378 : Route 2 3 10 1 12 1 2 :=
  (Route.split 2 3 5 5 1 0 6 6 0 1 2 part377 part261)
private theorem part379 : Route 2 5 10 1 20 1 4 :=
  (Route.bc (Route.split 2 10 2 3 0 1 8 12 2 2 1 (Route.bc (Route.ab part376)) (Route.bc part378)))
private theorem part380 : Route 4 5 10 2 19 2 8 :=
  (Route.ab (Route.bc (Route.split 5 10 2 2 1 1 1 1 4 4 19 (Route.bc (Route.ab part379)) (Route.bc (Route.ab part379)))))
private theorem part381 : Route 5 8 10 4 4 17 16 :=
  (Route.bc (Route.split 5 10 4 4 2 2 2 2 8 8 17 (Route.bc (Route.ab part380)) (Route.bc (Route.ab part380))))
private theorem part382 : Route 5 8 18 7 7 31 13 :=
  (Route.split 5 8 8 10 3 4 3 4 14 17 13 part375 part381)
private theorem part383 : Route 8 9 18 14 57 0 21 :=
  (Route.bc (Route.split 8 18 4 5 7 7 26 31 8 13 0 (Route.bc (Route.ab part365)) (Route.bc (Route.ab part382))))
private theorem part384 : Route 9 17 18 23 0 48 54 :=
  (Route.bc (Route.split 9 18 8 9 14 9 0 0 21 33 48 (Route.bc (Route.ab part383)) (Route.bc part354)))
private theorem part385 : Route 9 18 32 38 0 109 33 :=
  (Route.split 9 18 15 17 15 23 0 0 55 54 33 (Route.bc part355) (Route.bc part384))
private theorem part386 : Route 9 32 36 72 0 71 75 :=
  (Route.split 9 32 18 18 34 38 0 0 38 33 75 (Route.bc part344) (Route.bc part385))
private theorem part387 : Route 9 36 63 143 0 147 0 :=
  (Route.split 9 36 31 32 71 72 0 0 72 75 0 (Route.bc part318) (Route.bc part386))
private theorem part388 : Route 2 4 6 0 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 5 5 2 2 1 (Route.bc (Route.ab part68)) (Route.bc (Route.ab part68))))
private theorem part389 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part141))))
private theorem part390 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part6) (Route.bc part389))
private theorem part391 : Route 4 5 6 1 2 9 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 1 1 4 5 9 (Route.bc (Route.ab part388)) (Route.bc (Route.ab part390))))
private theorem part392 : Route 3 5 5 1 8 0 8 :=
  (Route.split 3 5 2 3 0 1 4 4 0 0 8 (Route.bc (Route.ab part348)) (Route.bc part36))
private theorem part393 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part37)) part176)
private theorem part394 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part393)) (Route.bc part304))
private theorem part395 : Route 5 5 6 2 1 15 7 :=
  (Route.split 5 5 3 3 1 1 0 1 8 7 7 (Route.bc (Route.ab part392)) (Route.bc (Route.ab part394)))
private theorem part396 : Route 5 6 9 3 24 16 0 :=
  (Route.split 5 6 4 5 1 2 9 15 9 7 0 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part395)))
private theorem part397 : Route 2 4 5 0 8 1 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 4 4 2 2 1 (Route.bc (Route.ab part194)) (Route.bc (Route.ab part194))))
private theorem part398 : Route 2 5 5 1 10 0 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 4 6 2 2 0 (Route.bc (Route.ab part194)) (Route.bc part377)))
private theorem part399 : Route 2 5 9 1 18 8 0 :=
  (Route.split 2 5 4 5 0 1 8 10 4 4 0 (Route.bc part397) (Route.bc part398))
private theorem part400 : Route 4 5 9 2 17 16 0 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 8 8 0 0 17 (Route.bc (Route.ab part399)) (Route.bc (Route.ab part399)))))
private theorem part401 : Route 5 8 9 4 32 15 0 :=
  (Route.bc (Route.split 5 9 4 4 2 2 16 16 0 0 15 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part400))))
private theorem part402 : Route 5 9 14 7 56 0 12 :=
  (Route.split 5 9 6 8 3 4 24 32 0 0 12 (Route.bc part396) (Route.bc part401))
private theorem part403 : Route 9 9 14 11 0 52 24 :=
  (Route.bc (Route.split 9 14 4 5 4 7 0 0 12 12 52 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part402))))
private theorem part404 : Route 9 14 19 21 0 54 42 :=
  (Route.split 9 14 9 10 11 10 0 0 24 30 42 (Route.bc part403) (Route.bc part184))
private theorem part405 : Route 7 8 9 2 36 26 0 :=
  (Route.bc (Route.split 7 9 4 4 1 1 18 18 0 0 26 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part109))))
private theorem part406 : Route 5 7 9 2 26 21 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 1 1 8 13 0 0 26 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part107)))))
private theorem part407 : Route 7 9 9 3 39 0 25 :=
  (Route.split 7 9 4 5 1 2 18 21 0 0 25 (Route.bc (Route.ab part109)) (Route.bc (Route.ab part406)))
private theorem part408 : Route 7 9 17 5 75 0 23 :=
  (Route.split 7 9 8 9 2 3 36 39 0 0 23 (Route.bc part405) part407)
private theorem part409 : Route 1 3 9 0 15 4 0 :=
  (Route.split 1 3 4 5 0 0 6 9 2 2 0 part61 part31)
private theorem part410 : Route 1 2 9 0 10 4 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 5 5 0 0 4 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94))))
private theorem part411 : Route 1 4 9 0 20 4 0 :=
  (Route.bc (Route.split 1 9 2 2 0 0 10 10 0 0 4 (Route.bc part410) (Route.bc part410)))
private theorem part412 : Route 1 7 9 0 35 4 0 :=
  (Route.bc (Route.split 1 9 3 4 0 0 15 20 0 0 4 (Route.bc part409) (Route.bc part411)))
private theorem part413 : Route 2 7 9 0 35 8 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 1 0 0 4 4 0 0 35 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part412)))))
private theorem part414 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part292))))
private theorem part415 : Route 1 3 4 0 9 1 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 3 6 0 0 1 (Route.bc (Route.ab part292)) (Route.bc part414)))
private theorem part416 : Route 2 3 4 0 9 2 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 1 1 0 0 9 (Route.bc (Route.ab part415)) (Route.bc (Route.ab part415)))))
private theorem part417 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part292) (Route.bc part292)))
private theorem part418 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part417)) (Route.bc (Route.ab part417)))))
private theorem part419 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part418)))
private theorem part420 : Route 2 4 7 0 19 1 2 :=
  (Route.split 2 4 3 4 0 0 9 10 0 1 2 (Route.bc part416) part419)
private theorem part421 : Route 2 7 9 1 34 6 0 :=
  (Route.split 2 7 4 5 0 1 19 15 2 4 0 (Route.bc part420) (Route.bc part105))
private theorem part422 : Route 3 7 9 1 34 10 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 1 4 6 0 0 34 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part421)))))
private theorem part423 : Route 5 7 9 1 34 18 0 :=
  (Route.ab (Route.bc (Route.split 7 9 2 3 0 1 8 10 0 0 34 (Route.bc (Route.ab part413)) (Route.bc (Route.ab part422)))))
private theorem part424 : Route 5 9 9 2 42 0 17 :=
  (Route.split 5 9 2 7 1 1 8 34 0 0 17 (Route.bc (Route.ab part399)) (Route.bc part423))
private theorem part425 : Route 5 9 17 6 74 0 13 :=
  (Route.split 5 9 8 9 4 2 32 42 0 0 13 (Route.bc part401) part424)
private theorem part426 : Route 9 12 17 11 0 69 36 :=
  (Route.bc (Route.split 9 17 5 7 6 5 0 0 13 23 69 (Route.bc (Route.ab part425)) (Route.bc (Route.ab part408))))
private theorem part427 : Route 9 17 19 16 0 59 64 :=
  (Route.split 9 17 7 12 5 11 0 0 23 36 64 (Route.bc (Route.ab part408)) (Route.bc part426))
private theorem part428 : Route 9 19 31 37 0 106 38 :=
  (Route.split 9 19 14 17 21 16 0 0 42 64 38 (Route.bc part404) (Route.bc part427))
private theorem part429 : Route 9 31 37 72 0 75 71 :=
  (Route.split 9 31 18 19 35 37 0 0 37 38 71 (Route.bc part288) (Route.bc part428))
private theorem part430 : Route 3 3 4 0 5 6 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 3 0 1 6 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part245))))
private theorem part431 : Route 3 4 5 0 9 1 6 :=
  (Route.split 3 4 2 3 0 0 4 5 0 1 6 (Route.bc (Route.ab part24)) (Route.bc part430))
private theorem part432 : Route 2 3 5 0 8 5 0 :=
  (Route.split 2 3 2 3 0 0 3 5 2 3 0 (Route.bc (Route.ab part23)) (Route.bc part71))
private theorem part433 : Route 3 5 5 1 10 0 7 :=
  (Route.split 3 5 2 3 0 1 5 5 0 0 7 (Route.bc (Route.ab part432)) (Route.bc part304))
private theorem part434 : Route 3 5 9 1 19 13 0 :=
  (Route.split 3 5 4 5 0 1 9 10 6 7 0 (Route.bc part431) (Route.bc part433))
private theorem part435 : Route 1 3 5 1 6 1 0 :=
  (Route.bc (Route.split 1 5 1 2 0 1 3 3 0 0 1 (Route.bc (Route.ab part43)) (Route.bc part278)))
private theorem part436 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part28) (Route.bc part70))
private theorem part437 : Route 1 3 5 0 7 3 0 :=
  (Route.split 1 3 2 3 0 0 3 4 1 2 0 (Route.bc part22) (Route.bc part436))
private theorem part438 : Route 2 3 5 1 6 4 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 1 3 0 0 6 (Route.bc (Route.ab part435)) (Route.bc (Route.ab part437)))))
private theorem part439 : Route 2 5 5 1 11 0 4 :=
  (Route.split 2 5 2 3 0 1 5 6 0 0 4 (Route.bc part103) (Route.bc part438))
private theorem part440 : Route 2 5 9 1 19 8 0 :=
  (Route.split 2 5 4 5 0 1 8 11 4 4 0 (Route.bc part397) (Route.bc part439))
private theorem part441 : Route 1 5 9 0 20 5 0 :=
  (Route.bc (Route.split 1 9 2 3 0 0 8 12 0 0 5 (Route.bc part95) (Route.bc part62)))
private theorem part442 : Route 2 5 9 0 20 10 0 :=
  (Route.ab (Route.bc (Route.split 5 9 1 1 0 0 5 5 0 0 20 (Route.bc (Route.ab part441)) (Route.bc (Route.ab part441)))))
private theorem part443 : Route 4 5 9 1 19 18 0 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 0 8 10 0 0 19 (Route.bc (Route.ab part440)) (Route.bc (Route.ab part442)))))
private theorem part444 : Route 5 7 9 2 31 18 0 :=
  (Route.bc (Route.split 5 9 3 4 1 1 13 18 0 0 18 (Route.bc (Route.ab part434)) (Route.bc (Route.ab part443))))
private theorem part445 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part320)) (Route.bc (Route.ab part194))))
private theorem part446 : Route 4 4 5 2 0 7 6 :=
  (Route.bc (Route.split 4 5 2 2 1 1 0 0 3 3 7 (Route.bc (Route.ab part445)) (Route.bc (Route.ab part445))))
private theorem part447 : Route 4 4 5 0 1 9 8 :=
  (Route.split 4 4 2 3 0 0 0 1 4 5 8 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part347)))
private theorem part448 : Route 4 5 8 2 1 14 7 :=
  (Route.split 4 5 4 4 2 0 0 1 6 8 7 (Route.bc part446) (Route.bc part447))
private theorem part449 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part23) (Route.bc part65))
private theorem part450 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part40)
private theorem part451 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part11) (Route.bc part450))
private theorem part452 : Route 1 2 4 0 3 1 1 :=
  (Route.split 1 2 2 2 0 0 1 2 1 0 1 part451 part12)
private theorem part453 : Route 2 3 4 0 2 3 3 :=
  (Route.bc (Route.split 2 4 1 2 0 0 1 1 1 2 3 (Route.bc (Route.ab part452)) (Route.bc part99)))
private theorem part454 : Route 2 3 8 1 2 6 2 :=
  (Route.split 2 3 4 4 1 0 0 2 3 3 2 part449 part453)
private theorem part455 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part51)))))
private theorem part456 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part455)) (Route.bc (Route.ab part38)))
private theorem part457 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part38)))
private theorem part458 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 1 2 7 6 3 part456 part457)
private theorem part459 : Route 3 5 8 1 19 2 5 :=
  (Route.bc (Route.split 3 8 2 3 1 0 6 13 2 3 2 (Route.bc (Route.ab part454)) (Route.bc (Route.ab part458))))
private theorem part460 : Route 5 5 8 1 2 19 10 :=
  (Route.bc (Route.split 5 8 2 3 0 1 0 2 5 5 19 (Route.bc (Route.ab part366)) (Route.bc (Route.ab part459))))
private theorem part461 : Route 5 8 9 3 33 17 0 :=
  (Route.split 5 8 4 5 2 1 14 19 7 10 0 (Route.bc (Route.ab part448)) (Route.bc (Route.ab part460)))
private theorem part462 : Route 5 9 15 5 64 0 15 :=
  (Route.split 5 9 7 8 2 3 31 33 0 0 15 (Route.bc part444) (Route.bc part461))
private theorem part463 : Route 5 9 32 10 137 0 10 :=
  (Route.split 5 9 15 17 5 5 64 73 0 0 10 part462 part341)
private theorem part464 : Route 9 10 32 20 0 127 20 :=
  (Route.bc (Route.split 9 32 5 5 10 10 0 0 10 10 127 (Route.bc (Route.ab part463)) (Route.bc (Route.ab part463))))
private theorem part465 : Route 9 19 32 37 0 110 39 :=
  (Route.bc (Route.split 9 32 9 10 17 20 0 0 19 20 110 (Route.bc part343) (Route.bc part464)))
private theorem part466 : Route 9 32 37 75 0 72 72 :=
  (Route.split 9 32 18 19 38 37 0 0 33 39 72 (Route.bc part385) (Route.bc part465))
private theorem part467 : Route 9 37 63 147 0 143 0 :=
  (Route.split 9 37 31 32 72 75 0 0 71 72 0 (Route.bc part429) (Route.bc part466))
private theorem part468 : Route 9 63 73 290 0 0 0 :=
  (Route.split 9 63 36 37 143 147 0 0 0 0 0 (Route.bc part387) (Route.bc part467))
theorem route_9_63_73 : Route 9 63 73 290 0 0 0 := part468
private theorem part469 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part214)))
private theorem part470 : Route 4 4 7 1 1 15 5 :=
  (Route.split 4 4 2 5 0 1 0 1 5 10 5 (Route.bc (Route.ab part127)) part469)
private theorem part471 : Route 4 7 8 2 2 10 14 :=
  (Route.split 4 7 4 4 1 1 1 1 5 5 14 (Route.bc part470) (Route.bc part470))
private theorem part472 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part13) (Route.bc (Route.ab part18)))
private theorem part473 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part472)))
private theorem part474 : Route 4 4 4 2 0 4 7 :=
  (Route.split 4 4 2 2 1 1 0 0 2 2 7 (Route.bc (Route.ab part473)) (Route.bc (Route.ab part473)))
private theorem part475 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part99))))
private theorem part476 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part475))))
private theorem part477 : Route 4 4 8 2 1 10 7 :=
  (Route.split 4 4 4 4 2 0 0 1 4 6 7 part474 part476)
private theorem part478 : Route 2 4 8 0 12 0 5 :=
  (Route.split 2 4 4 4 0 0 6 6 0 0 5 part127 part127)
private theorem part479 : Route 4 4 8 0 0 12 10 :=
  (Route.bc (Route.split 4 8 2 2 0 0 0 0 5 5 12 (Route.bc (Route.ab part478)) (Route.bc (Route.ab part478))))
private theorem part480 : Route 4 8 8 2 1 10 17 :=
  (Route.bc (Route.split 4 8 4 4 2 0 1 0 7 10 10 (Route.bc part477) (Route.bc part479)))
private theorem part481 : Route 4 8 15 4 3 31 8 :=
  (Route.split 4 8 7 8 2 2 2 1 14 17 8 (Route.bc part471) (Route.bc part480))
private theorem part482 : Route 5 7 8 1 2 19 15 :=
  (Route.bc (Route.split 5 8 2 5 0 1 0 2 5 10 19 (Route.bc (Route.ab part366)) (Route.bc part460)))
private theorem part483 : Route 3 4 4 0 0 6 6 :=
  (Route.split 3 4 2 2 0 0 0 0 3 3 6 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part85)))
private theorem part484 : Route 3 4 8 1 1 10 5 :=
  (Route.split 3 4 4 4 0 1 0 1 6 4 5 part483 part142)
private theorem part485 : Route 4 5 8 1 17 1 9 :=
  (Route.bc (Route.split 4 8 2 3 0 1 7 10 4 5 1 (Route.bc (Route.ab part356)) (Route.bc (Route.ab part484))))
private theorem part486 : Route 5 8 8 2 2 16 18 :=
  (Route.bc (Route.split 5 8 4 4 1 1 1 1 9 9 16 (Route.bc (Route.ab part485)) (Route.bc (Route.ab part485))))
private theorem part487 : Route 5 8 15 3 4 31 17 :=
  (Route.split 5 8 7 8 1 2 2 2 15 16 17 (Route.bc part482) part486)
private theorem part488 : Route 8 9 15 7 62 0 25 :=
  (Route.bc (Route.split 8 15 4 5 4 3 31 31 8 17 0 (Route.bc (Route.ab part481)) (Route.bc (Route.ab part487))))
private theorem part489 : Route 8 9 17 8 70 0 24 :=
  (Route.ab (Route.bc (Route.split 9 17 4 4 4 4 0 0 12 12 70 (Route.bc (Route.ab part331)) (Route.bc (Route.ab part331)))))
private theorem part490 : Route 8 9 32 15 132 0 17 :=
  (Route.split 8 9 15 17 7 8 62 70 0 0 17 part488 part489)
private theorem part491 : Route 9 17 32 32 0 115 36 :=
  (Route.bc (Route.split 9 32 8 9 15 17 0 0 17 19 115 (Route.bc (Route.ab part490)) (Route.bc part343)))
private theorem part492 : Route 9 32 35 70 0 69 77 :=
  (Route.split 9 32 17 18 32 38 0 0 36 33 77 (Route.bc part491) (Route.bc part385))
private theorem part493 : Route 8 9 21 9 75 0 28 :=
  (Route.split 8 9 7 14 3 6 25 50 0 0 28 (Route.bc (Route.ab part112)) part234)
private theorem part494 : Route 9 16 21 18 0 66 56 :=
  (Route.bc (Route.split 9 21 8 8 9 9 0 0 28 28 66 (Route.bc (Route.ab part493)) (Route.bc (Route.ab part493))))
private theorem part495 : Route 2 4 9 0 16 1 4 :=
  (Route.bc (Route.split 2 9 2 2 0 0 8 8 2 2 1 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part218))))
private theorem part496 : Route 2 5 9 1 20 0 4 :=
  (Route.split 2 5 4 5 0 1 10 10 0 0 4 (Route.bc part104) part398)
private theorem part497 : Route 2 9 9 1 36 0 8 :=
  (Route.bc (Route.split 2 9 4 5 0 1 16 20 4 4 0 (Route.bc part495) (Route.bc part496)))
private theorem part498 : Route 2 9 21 3 81 0 6 :=
  (Route.split 2 9 9 12 1 2 36 45 0 0 6 part497 part89)
private theorem part499 : Route 4 9 21 6 78 0 12 :=
  (Route.ab (Route.bc (Route.split 9 21 2 2 3 3 0 0 6 6 78 (Route.bc (Route.ab part498)) (Route.bc (Route.ab part498)))))
private theorem part500 : Route 8 9 21 12 72 0 24 :=
  (Route.ab (Route.bc (Route.split 9 21 4 4 6 6 0 0 12 12 72 (Route.bc (Route.ab part499)) (Route.bc (Route.ab part499)))))
private theorem part501 : Route 9 16 21 21 0 63 52 :=
  (Route.bc (Route.split 9 21 8 8 12 9 0 0 24 28 63 (Route.bc (Route.ab part500)) (Route.bc (Route.ab part493))))
private theorem part502 : Route 9 21 32 39 0 108 45 :=
  (Route.split 9 21 16 16 18 21 0 0 56 52 45 (Route.bc part494) (Route.bc part501))
private theorem part503 : Route 9 32 39 77 0 78 70 :=
  (Route.split 9 32 18 21 38 39 0 0 33 45 70 (Route.bc part385) (Route.bc part502))
private theorem part504 : Route 9 32 74 147 0 147 0 :=
  (Route.split 9 32 35 39 70 77 0 0 69 78 0 part492 part503)
private theorem part505 : Route 9 64 74 294 0 0 0 :=
  (Route.bc (Route.split 9 74 32 32 147 147 0 0 0 0 0 (Route.bc part504) (Route.bc part504)))
theorem route_9_64_74 : Route 9 64 74 294 0 0 0 := part505
private theorem part506 : Route 9 9 32 18 0 129 18 :=
  (Route.split 9 9 15 17 9 9 0 0 60 69 18 part272 part342)
private theorem part507 : Route 9 18 32 36 0 111 36 :=
  (Route.bc (Route.split 9 32 9 9 18 18 0 0 18 18 111 (Route.bc part506) (Route.bc part506)))
private theorem part508 : Route 9 32 37 73 0 75 74 :=
  (Route.split 9 32 18 19 36 37 0 0 36 39 74 (Route.bc part507) (Route.bc part465))
private theorem part509 : Route 9 9 16 9 0 65 27 :=
  (Route.split 9 9 8 8 4 5 0 0 33 32 27 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part271)))
private theorem part510 : Route 9 9 33 18 0 134 18 :=
  (Route.split 9 9 16 17 9 9 0 0 65 69 18 part509 part342)
private theorem part511 : Route 9 18 33 36 0 116 36 :=
  (Route.bc (Route.split 9 33 9 9 18 18 0 0 18 18 116 (Route.bc part510) (Route.bc part510)))
private theorem part512 : Route 4 8 9 2 35 14 0 :=
  (Route.ab (Route.bc (Route.split 8 9 2 2 1 1 7 7 0 0 35 (Route.bc (Route.ab part282)) (Route.bc (Route.ab part282)))))
private theorem part513 : Route 8 9 10 5 35 0 32 :=
  (Route.split 8 9 4 6 2 3 14 21 0 0 32 (Route.bc (Route.ab part512)) (Route.bc (Route.ab part123)))
private theorem part514 : Route 9 10 16 10 0 64 30 :=
  (Route.split 9 10 8 8 5 5 0 0 32 32 30 (Route.bc (Route.ab part513)) (Route.bc (Route.ab part513)))
private theorem part515 : Route 1 2 5 0 5 0 1 :=
  (Route.split 1 2 2 3 0 0 2 3 0 0 1 part12 part22)
private theorem part516 : Route 2 2 5 0 0 5 2 :=
  (Route.bc (Route.split 2 5 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part515))))
private theorem part517 : Route 2 4 5 0 10 0 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 5 5 2 2 0 (Route.bc (Route.ab part516)) (Route.bc (Route.ab part516))))
private theorem part518 : Route 3 4 5 1 9 1 4 :=
  (Route.split 3 4 2 3 1 0 3 6 0 1 4 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part430)))
private theorem part519 : Route 4 5 5 1 1 8 9 :=
  (Route.split 4 5 2 3 0 1 0 1 4 4 9 (Route.bc (Route.ab part517)) (Route.bc (Route.ab part518)))
private theorem part520 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part276) (Route.bc part28)))
private theorem part521 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part450)
private theorem part522 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part521) (Route.bc (Route.ab part28))))
private theorem part523 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part520)) (Route.bc (Route.ab part522)))))
private theorem part524 : Route 2 3 3 1 1 2 2 :=
  (Route.split 2 3 1 2 0 1 0 1 1 1 2 (Route.bc (Route.ab part22)) (Route.bc part523))
private theorem part525 : Route 2 3 5 1 1 4 2 :=
  (Route.split 2 3 2 3 0 1 0 1 2 2 2 (Route.bc part23) part524)
private theorem part526 : Route 2 5 5 1 1 4 4 :=
  (Route.split 2 5 2 3 0 1 0 1 2 2 4 (Route.bc part516) (Route.bc part525))
private theorem part527 : Route 3 3 5 0 1 6 5 :=
  (Route.split 3 3 2 3 0 0 0 1 3 3 5 (Route.bc (Route.ab part71)) part170)
private theorem part528 : Route 3 5 5 0 2 6 8 :=
  (Route.bc (Route.split 3 5 2 3 0 0 1 1 3 5 6 (Route.bc (Route.ab part261)) (Route.bc part527)))
private theorem part529 : Route 5 5 5 1 1 10 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 0 4 6 4 8 1 (Route.bc (Route.ab part526)) (Route.bc (Route.ab part528)))))
private theorem part530 : Route 5 5 9 2 18 21 0 :=
  (Route.split 5 5 4 5 1 1 8 10 9 12 0 (Route.bc (Route.ab part519)) (Route.bc (Route.ab part529)))
private theorem part531 : Route 5 9 9 3 39 0 17 :=
  (Route.split 5 9 4 5 1 2 18 21 0 0 17 (Route.bc (Route.ab part443)) (Route.bc (Route.ab part530)))
private theorem part532 : Route 5 9 17 6 72 0 14 :=
  (Route.split 5 9 8 9 3 3 33 39 0 0 14 (Route.bc part461) part531)
private theorem part533 : Route 9 10 17 11 0 67 29 :=
  (Route.bc (Route.split 9 17 5 5 6 5 0 0 14 15 67 (Route.bc (Route.ab part532)) (Route.bc (Route.ab part341))))
private theorem part534 : Route 9 10 33 21 0 131 19 :=
  (Route.split 9 10 16 17 10 11 0 0 64 67 19 part514 part533)
private theorem part535 : Route 9 19 33 39 0 113 37 :=
  (Route.bc (Route.split 9 33 9 10 18 21 0 0 18 19 113 (Route.bc part510) (Route.bc part534)))
private theorem part536 : Route 9 33 37 75 0 73 77 :=
  (Route.split 9 33 18 19 36 39 0 0 36 37 77 (Route.bc part511) (Route.bc part535))
private theorem part537 : Route 9 37 65 148 0 151 0 :=
  (Route.split 9 37 32 33 73 75 0 0 74 77 0 (Route.bc part508) (Route.bc part536))
private theorem part538 : Route 4 4 4 0 0 6 10 :=
  (Route.split 4 4 2 2 0 0 0 0 3 3 10 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part246)))
private theorem part539 : Route 4 4 8 0 1 19 6 :=
  (Route.split 4 4 4 4 0 0 0 1 10 9 6 (Route.bc part538) (Route.bc part476))
private theorem part540 : Route 4 4 15 1 2 34 5 :=
  (Route.split 4 4 7 8 1 0 1 1 15 19 5 part470 part539)
private theorem part541 : Route 2 2 8 1 0 7 1 :=
  (Route.split 2 2 4 4 0 1 0 0 4 3 1 part132 part134)
private theorem part542 : Route 2 2 15 1 1 13 1 :=
  (Route.split 2 2 7 8 0 1 1 0 6 7 1 part100 part541)
private theorem part543 : Route 2 2 15 0 1 14 2 :=
  (Route.split 2 2 7 8 0 0 0 1 7 7 2 part153 part133)
private theorem part544 : Route 2 4 15 1 2 13 3 :=
  (Route.bc (Route.split 2 15 2 2 1 0 1 1 1 2 13 (Route.bc part542) (Route.bc part543)))
private theorem part545 : Route 1 3 4 0 6 1 1 :=
  (Route.split 1 3 2 2 0 0 4 2 0 1 1 (Route.bc part29) (Route.bc part522))
private theorem part546 : Route 3 3 4 0 1 6 4 :=
  (Route.bc (Route.split 3 4 1 2 0 0 1 0 1 3 6 (Route.bc (Route.ab part545)) (Route.bc (Route.ab part85))))
private theorem part547 : Route 3 4 7 0 1 10 6 :=
  (Route.split 3 4 3 4 0 0 1 0 4 6 6 (Route.bc part546) part483)
private theorem part548 : Route 3 4 15 1 2 20 5 :=
  (Route.split 3 4 7 8 0 1 1 1 10 10 5 part547 part484)
private theorem part549 : Route 4 5 15 2 33 1 8 :=
  (Route.bc (Route.split 4 15 2 3 1 1 13 20 3 5 1 (Route.bc (Route.ab part544)) (Route.bc (Route.ab part548))))
private theorem part550 : Route 4 9 15 3 67 0 13 :=
  (Route.bc (Route.split 4 15 4 5 1 2 34 33 5 8 0 (Route.bc (Route.ab part540)) (Route.bc part549)))
private theorem part551 : Route 8 9 15 6 64 0 26 :=
  (Route.ab (Route.bc (Route.split 9 15 4 4 3 3 0 0 13 13 64 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part550)))))
private theorem part552 : Route 9 11 15 8 0 62 36 :=
  (Route.bc (Route.split 9 15 4 7 3 5 0 0 13 23 62 (Route.bc (Route.ab part550)) (Route.bc (Route.ab part113))))
private theorem part553 : Route 9 15 19 14 0 62 56 :=
  (Route.split 9 15 8 11 6 8 0 0 26 36 56 (Route.bc (Route.ab part551)) (Route.bc part552))
private theorem part554 : Route 2 2 16 1 1 14 1 :=
  (Route.split 2 2 8 8 1 0 0 1 7 7 1 part541 part133)
private theorem part555 : Route 2 2 16 0 2 14 2 :=
  (Route.split 2 2 8 8 0 0 1 1 7 7 2 part133 part133)
private theorem part556 : Route 2 4 16 1 28 1 3 :=
  (Route.bc (Route.split 2 16 2 2 1 0 14 14 1 2 1 (Route.bc (Route.ab part554)) (Route.bc (Route.ab part555))))
private theorem part557 : Route 2 5 16 1 43 1 3 :=
  (Route.split 2 5 7 9 0 1 21 22 0 1 3 part161 part204)
private theorem part558 : Route 2 9 16 2 71 0 6 :=
  (Route.bc (Route.split 2 16 4 5 1 1 28 43 3 3 0 (Route.bc part556) (Route.bc part557)))
private theorem part559 : Route 4 9 16 4 69 0 12 :=
  (Route.ab (Route.bc (Route.split 9 16 2 2 2 2 0 0 6 6 69 (Route.bc (Route.ab part558)) (Route.bc (Route.ab part558)))))
private theorem part560 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part1 part28)
private theorem part561 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part560) (Route.bc part560)))
private theorem part562 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part560) (Route.bc part561)))
private theorem part563 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part33)) part173)
private theorem part564 : Route 3 4 5 2 7 1 3 :=
  (Route.bc (Route.split 3 5 1 3 0 2 4 3 0 3 1 (Route.bc (Route.ab part562)) (Route.bc (Route.ab part563))))
private theorem part565 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part201))))
private theorem part566 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part83)) part565)
private theorem part567 : Route 3 5 5 1 8 2 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 5 3 3 2 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part566))))
private theorem part568 : Route 3 5 9 3 15 9 0 :=
  (Route.split 3 5 4 5 2 1 7 8 3 6 0 (Route.bc part564) (Route.bc part567))
private theorem part569 : Route 3 9 9 3 35 0 9 :=
  (Route.split 3 9 4 5 0 3 20 15 0 0 9 (Route.bc part168) (Route.bc part568))
private theorem part570 : Route 3 9 16 3 70 0 9 :=
  (Route.split 3 9 7 9 0 3 35 35 0 0 9 (Route.bc part169) part569)
private theorem part571 : Route 5 9 16 5 68 0 15 :=
  (Route.ab (Route.bc (Route.split 9 16 2 3 2 3 0 0 6 9 68 (Route.bc (Route.ab part558)) (Route.bc (Route.ab part570)))))
private theorem part572 : Route 9 9 16 9 0 64 27 :=
  (Route.bc (Route.split 9 16 4 5 4 5 0 0 12 15 64 (Route.bc (Route.ab part559)) (Route.bc (Route.ab part571))))
private theorem part573 : Route 9 10 16 10 0 63 30 :=
  (Route.bc (Route.split 9 16 5 5 5 5 0 0 15 15 63 (Route.bc (Route.ab part571)) (Route.bc (Route.ab part571))))
private theorem part574 : Route 9 16 19 19 0 57 54 :=
  (Route.split 9 16 9 10 9 10 0 0 27 30 54 (Route.bc part572) (Route.bc part573))
private theorem part575 : Route 9 19 31 33 0 110 43 :=
  (Route.split 9 19 15 16 14 19 0 0 56 54 43 (Route.bc part553) (Route.bc part574))
private theorem part576 : Route 9 31 38 70 0 81 73 :=
  (Route.split 9 31 19 19 33 37 0 0 43 38 73 (Route.bc part575) (Route.bc part428))
private theorem part577 : Route 2 9 10 2 36 0 7 :=
  (Route.split 2 9 5 5 1 1 18 18 0 0 7 (Route.bc part399) (Route.bc part399))
private theorem part578 : Route 2 9 19 3 72 0 6 :=
  (Route.split 2 9 9 10 1 2 36 36 0 0 6 part497 part577)
private theorem part579 : Route 4 9 19 6 69 0 12 :=
  (Route.ab (Route.bc (Route.split 9 19 2 2 3 3 0 0 6 6 69 (Route.bc (Route.ab part578)) (Route.bc (Route.ab part578)))))
private theorem part580 : Route 8 9 19 12 63 0 24 :=
  (Route.ab (Route.bc (Route.split 9 19 4 4 6 6 0 0 12 12 63 (Route.bc (Route.ab part579)) (Route.bc (Route.ab part579)))))
private theorem part581 : Route 2 4 9 1 16 0 3 :=
  (Route.bc (Route.split 2 9 2 2 0 1 8 8 2 1 0 (Route.bc (Route.ab part218)) (Route.bc (Route.ab part321))))
private theorem part582 : Route 1 1 5 0 0 5 0 :=
  (Route.split 1 1 2 3 0 0 0 0 2 3 0 part1 part2)
private theorem part583 : Route 1 1 9 0 1 8 0 :=
  (Route.split 1 1 4 5 0 0 1 0 3 5 0 part292 part582)
private theorem part584 : Route 1 2 9 0 2 8 0 :=
  (Route.bc (Route.split 1 9 1 1 0 0 1 1 0 0 8 (Route.bc part583) (Route.bc part583)))
private theorem part585 : Route 1 3 9 0 3 8 0 :=
  (Route.bc (Route.split 1 9 1 2 0 0 1 2 0 0 8 (Route.bc part583) (Route.bc part584)))
private theorem part586 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part170 part170)
private theorem part587 : Route 3 3 9 0 3 9 5 :=
  (Route.split 3 3 3 6 0 0 1 2 3 6 5 part170 part586)
private theorem part588 : Route 3 4 9 0 17 3 5 :=
  (Route.bc (Route.split 3 9 1 3 0 0 8 9 0 5 3 (Route.bc (Route.ab part585)) (Route.bc (Route.ab part587))))
private theorem part589 : Route 4 5 9 1 3 16 8 :=
  (Route.bc (Route.split 4 9 2 3 1 0 0 3 3 5 16 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part588))))
private theorem part590 : Route 5 5 5 2 0 9 11 :=
  (Route.bc (Route.split 5 5 2 3 1 1 0 0 4 7 9 (Route.bc (Route.ab part398)) (Route.bc (Route.ab part433))))
private theorem part591 : Route 5 5 9 3 1 16 10 :=
  (Route.split 5 5 4 5 1 2 1 0 7 9 10 (Route.bc (Route.ab part198)) part590)
private theorem part592 : Route 5 9 9 4 32 0 18 :=
  (Route.bc (Route.split 5 9 4 5 1 3 16 16 8 10 0 (Route.bc (Route.ab part589)) (Route.bc (Route.ab part591))))
private theorem part593 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part12 part17)
private theorem part594 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part593) (Route.bc part414))
private theorem part595 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part594)) (Route.bc (Route.ab part246)))))
private theorem part596 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part595)))
private theorem part597 : Route 1 5 5 0 15 0 2 :=
  (Route.split 1 5 2 3 0 0 6 9 0 0 2 (Route.bc part158) (Route.bc part31))
private theorem part598 : Route 2 5 5 0 15 0 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 2 2 15 (Route.bc (Route.ab part597)) (Route.bc (Route.ab part597)))))
private theorem part599 : Route 2 5 5 0 15 1 3 :=
  (Route.split 2 5 2 3 0 0 7 8 0 1 3 (Route.bc (Route.ab part46)) (Route.bc part393))
private theorem part600 : Route 4 5 5 0 15 1 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 1 4 3 15 (Route.bc (Route.ab part598)) (Route.bc (Route.ab part599)))))
private theorem part601 : Route 4 5 9 1 21 16 0 :=
  (Route.split 4 5 4 5 1 0 6 15 9 7 0 (Route.bc (Route.ab part596)) (Route.bc part600))
private theorem part602 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part24)) (Route.bc part389))
private theorem part603 : Route 3 5 5 1 13 1 4 :=
  (Route.split 3 5 2 3 0 1 5 8 1 0 4 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part36)))
private theorem part604 : Route 3 5 9 2 20 9 0 :=
  (Route.split 3 5 4 5 1 1 7 13 5 4 0 (Route.bc part602) (Route.bc part603))
private theorem part605 : Route 5 6 9 4 18 18 0 :=
  (Route.bc (Route.split 5 9 3 3 2 2 9 9 0 0 18 (Route.bc (Route.ab part604)) (Route.bc (Route.ab part604))))
private theorem part606 : Route 5 9 10 5 34 0 17 :=
  (Route.split 5 9 4 6 1 4 16 18 0 0 17 (Route.bc (Route.ab part601)) (Route.bc part605))
private theorem part607 : Route 5 9 19 9 66 0 13 :=
  (Route.split 5 9 9 10 4 5 32 34 0 0 13 part592 part606)
private theorem part608 : Route 9 9 19 15 0 60 25 :=
  (Route.bc (Route.split 9 19 4 5 6 9 0 0 12 13 60 (Route.bc (Route.ab part579)) (Route.bc (Route.ab part607))))
private theorem part609 : Route 9 17 19 27 0 48 49 :=
  (Route.bc (Route.split 9 19 8 9 12 15 0 0 24 25 48 (Route.bc (Route.ab part580)) (Route.bc part608)))
private theorem part610 : Route 9 19 34 43 0 113 32 :=
  (Route.split 9 19 17 17 16 27 0 0 64 49 32 (Route.bc part427) (Route.bc part609))
private theorem part611 : Route 9 10 17 10 0 68 30 :=
  (Route.bc (Route.split 9 17 5 5 5 5 0 0 15 15 68 (Route.bc (Route.ab part341)) (Route.bc (Route.ab part341))))
private theorem part612 : Route 9 17 19 19 0 57 59 :=
  (Route.split 9 17 9 10 9 10 0 0 27 30 59 (Route.bc part342) (Route.bc part611))
private theorem part613 : Route 9 19 34 38 0 118 38 :=
  (Route.split 9 19 17 17 19 19 0 0 59 59 38 (Route.bc part612) (Route.bc part612))
private theorem part614 : Route 9 34 38 81 0 70 75 :=
  (Route.split 9 34 19 19 43 38 0 0 32 38 75 (Route.bc part610) (Route.bc part613))
private theorem part615 : Route 9 38 65 151 0 148 0 :=
  (Route.split 9 38 31 34 70 81 0 0 73 75 0 (Route.bc part576) (Route.bc part614))
private theorem part616 : Route 9 65 75 299 0 0 0 :=
  (Route.split 9 65 37 38 148 151 0 0 0 0 0 (Route.bc part537) (Route.bc part615))
theorem route_9_65_75 : Route 9 65 75 299 0 0 0 := part616
private theorem part617 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part37 part99)
private theorem part618 : Route 2 4 7 1 10 1 3 :=
  (Route.bc (Route.split 2 7 2 2 1 0 5 5 1 2 1 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part617))))
private theorem part619 : Route 2 7 9 2 26 6 0 :=
  (Route.split 2 7 4 5 1 1 10 16 3 3 0 (Route.bc part618) (Route.bc part165))
private theorem part620 : Route 3 7 9 2 26 11 0 :=
  (Route.ab (Route.bc (Route.split 7 9 1 2 0 2 5 6 0 0 26 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part619)))))
private theorem part621 : Route 6 7 9 3 25 24 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 1 11 13 0 0 25 (Route.bc (Route.ab part620)) (Route.bc (Route.ab part107)))))
private theorem part622 : Route 7 9 11 5 45 0 23 :=
  (Route.split 7 9 5 6 2 3 21 24 0 0 23 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part621)))
private theorem part623 : Route 6 7 9 2 26 26 0 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 1 1 13 13 0 0 26 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part107)))))
private theorem part624 : Route 7 9 11 4 47 0 24 :=
  (Route.split 7 9 5 6 2 2 21 26 0 0 24 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part623)))
private theorem part625 : Route 7 9 22 9 92 0 19 :=
  (Route.split 7 9 11 11 5 4 45 47 0 0 19 part622 part624)
private theorem part626 : Route 2 2 11 0 1 10 2 :=
  (Route.split 2 2 5 6 0 0 0 1 5 5 2 part516 part68)
private theorem part627 : Route 2 4 11 0 2 10 4 :=
  (Route.bc (Route.split 2 11 2 2 0 0 1 1 2 2 10 (Route.bc part626) (Route.bc part626)))
private theorem part628 : Route 2 2 11 1 1 9 1 :=
  (Route.split 2 2 5 6 1 0 0 1 4 5 1 part320 part68)
private theorem part629 : Route 2 4 11 1 2 9 3 :=
  (Route.bc (Route.split 2 11 2 2 1 0 1 1 1 2 9 (Route.bc part628) (Route.bc part626)))
private theorem part630 : Route 2 6 11 1 3 9 5 :=
  (Route.bc (Route.split 2 11 2 4 0 1 1 2 2 3 9 (Route.bc part626) (Route.bc part629)))
private theorem part631 : Route 2 10 11 1 5 9 9 :=
  (Route.bc (Route.split 2 11 4 6 0 1 2 3 4 5 9 (Route.bc part627) (Route.bc part630)))
private theorem part632 : Route 2 10 11 2 5 8 8 :=
  (Route.bc (Route.split 2 11 4 6 1 1 2 3 3 5 8 (Route.bc part629) (Route.bc part630)))
private theorem part633 : Route 2 10 22 3 10 17 7 :=
  (Route.split 2 10 11 11 1 2 5 5 9 8 7 part631 part632)
private theorem part634 : Route 4 10 22 6 7 34 14 :=
  (Route.ab (Route.bc (Route.split 10 22 2 2 3 3 17 17 7 7 7 (Route.bc (Route.ab part633)) (Route.bc (Route.ab part633)))))
private theorem part635 : Route 4 4 5 0 8 12 0 :=
  (Route.bc (Route.split 4 5 2 2 0 0 4 4 0 0 12 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part369))))
private theorem part636 : Route 4 5 11 1 30 1 7 :=
  (Route.split 4 5 4 7 0 1 12 18 0 1 7 (Route.bc (Route.ab part635)) part302)
private theorem part637 : Route 2 6 11 0 3 10 6 :=
  (Route.bc (Route.split 2 11 2 4 0 0 1 2 2 4 10 (Route.bc part626) (Route.bc part627)))
private theorem part638 : Route 3 3 3 0 0 3 6 :=
  (Route.split 3 3 1 2 0 0 0 0 1 2 6 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part162)))
private theorem part639 : Route 3 3 5 0 0 10 3 :=
  (Route.split 3 3 2 3 0 0 0 0 4 6 3 (Route.bc (Route.ab part455)) (Route.bc part638))
private theorem part640 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part28) (Route.bc part520))
private theorem part641 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 2 (Route.bc (Route.ab part640)) (Route.bc (Route.ab part51)))))
private theorem part642 : Route 3 3 3 1 0 2 5 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 3 2 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part641))))
private theorem part643 : Route 3 3 6 1 1 10 2 :=
  (Route.split 3 3 3 3 0 1 1 0 5 5 2 (Route.bc part170) (Route.bc part642))
private theorem part644 : Route 3 3 11 1 1 20 2 :=
  (Route.split 3 3 5 6 0 1 0 1 10 10 2 part639 part643)
private theorem part645 : Route 3 3 6 0 1 11 3 :=
  (Route.split 3 3 3 3 0 0 1 0 5 6 3 (Route.bc part170) (Route.bc part638))
private theorem part646 : Route 3 3 11 0 1 21 3 :=
  (Route.split 3 3 5 6 0 0 0 1 10 11 3 part639 part645)
private theorem part647 : Route 3 6 11 1 2 20 5 :=
  (Route.bc (Route.split 3 11 3 3 1 0 1 1 2 3 20 (Route.bc part644) (Route.bc part646)))
private theorem part648 : Route 5 6 11 1 2 30 11 :=
  (Route.ab (Route.bc (Route.split 6 11 2 3 0 1 10 20 6 5 2 (Route.bc (Route.ab part637)) (Route.bc (Route.ab part647)))))
private theorem part649 : Route 5 10 11 2 3 29 18 :=
  (Route.bc (Route.split 5 11 4 6 1 1 1 2 7 11 29 (Route.bc (Route.ab part636)) (Route.bc part648)))
private theorem part650 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part22)) (Route.bc part65))
private theorem part651 : Route 2 3 6 1 0 5 2 :=
  (Route.split 2 3 3 3 0 1 0 0 3 2 2 part5 part650)
private theorem part652 : Route 2 5 6 1 0 5 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 0 0 2 2 5 (Route.bc part79) (Route.bc part651)))
private theorem part653 : Route 2 6 6 1 3 4 5 :=
  (Route.bc (Route.split 2 6 2 4 0 1 1 2 2 3 4 (Route.bc part68) (Route.bc part360)))
private theorem part654 : Route 2 6 11 2 3 8 4 :=
  (Route.split 2 6 5 6 1 1 0 3 4 4 4 (Route.bc part652) part653)
private theorem part655 : Route 2 10 11 3 5 7 7 :=
  (Route.bc (Route.split 2 11 4 6 1 2 2 3 3 4 7 (Route.bc part629) (Route.bc part654)))
private theorem part656 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part50)) (Route.bc part140))
private theorem part657 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part162 part656)
private theorem part658 : Route 2 3 11 1 19 1 1 :=
  (Route.split 2 3 5 6 0 1 10 9 0 1 1 part326 part657)
private theorem part659 : Route 3 3 5 0 1 9 3 :=
  (Route.split 3 3 2 3 0 0 0 1 4 5 3 (Route.bc (Route.ab part455)) (Route.bc part170))
private theorem part660 : Route 3 3 11 0 2 20 3 :=
  (Route.split 3 3 5 6 0 0 1 1 9 11 3 part659 part645)
private theorem part661 : Route 3 5 11 1 3 19 4 :=
  (Route.bc (Route.split 3 11 2 3 1 0 1 2 1 3 19 (Route.bc (Route.ab part658)) (Route.bc part660)))
private theorem part662 : Route 3 10 11 2 6 18 8 :=
  (Route.bc (Route.split 3 11 5 5 1 1 3 3 4 4 18 (Route.bc part661) (Route.bc part661)))
private theorem part663 : Route 5 10 11 5 3 25 15 :=
  (Route.ab (Route.bc (Route.split 10 11 2 3 3 2 7 18 7 8 3 (Route.bc (Route.ab part655)) (Route.bc (Route.ab part662)))))
private theorem part664 : Route 5 10 22 7 6 54 13 :=
  (Route.split 5 10 11 11 2 5 3 3 29 25 13 part649 part663)
private theorem part665 : Route 9 10 22 13 0 88 27 :=
  (Route.ab (Route.bc (Route.split 10 22 4 5 6 7 34 54 14 13 0 (Route.bc (Route.ab part634)) (Route.bc (Route.ab part664)))))
private theorem part666 : Route 9 17 22 22 0 79 46 :=
  (Route.bc (Route.split 9 22 7 10 9 13 0 0 19 27 79 (Route.bc (Route.ab part625)) (Route.bc part665)))
private theorem part667 : Route 5 9 14 4 52 0 19 :=
  (Route.split 5 9 7 7 2 2 26 26 0 0 19 (Route.bc part406) (Route.bc part406))
private theorem part668 : Route 5 9 21 6 78 0 17 :=
  (Route.split 5 9 7 14 2 4 26 52 0 0 17 (Route.bc part406) part667)
private theorem part669 : Route 3 9 14 2 54 0 12 :=
  (Route.split 3 9 7 7 1 1 27 27 0 0 12 (Route.bc part107) (Route.bc part107))
private theorem part670 : Route 3 9 21 3 81 0 11 :=
  (Route.split 3 9 7 14 1 2 27 54 0 0 11 (Route.bc part107) part669)
private theorem part671 : Route 6 9 21 6 78 0 22 :=
  (Route.ab (Route.bc (Route.split 9 21 3 3 3 3 0 0 11 11 78 (Route.bc (Route.ab part670)) (Route.bc (Route.ab part670)))))
private theorem part672 : Route 9 11 21 12 0 72 39 :=
  (Route.bc (Route.split 9 21 5 6 6 6 0 0 17 22 72 (Route.bc (Route.ab part668)) (Route.bc (Route.ab part671))))
private theorem part673 : Route 6 9 21 9 75 0 18 :=
  (Route.ab (Route.bc (Route.split 9 21 2 4 3 6 0 0 6 12 75 (Route.bc (Route.ab part498)) (Route.bc (Route.ab part499)))))
private theorem part674 : Route 9 11 21 15 0 69 35 :=
  (Route.bc (Route.split 9 21 5 6 6 9 0 0 17 18 69 (Route.bc (Route.ab part668)) (Route.bc (Route.ab part673))))
private theorem part675 : Route 9 21 22 27 0 74 57 :=
  (Route.split 9 21 11 11 12 15 0 0 39 35 57 (Route.bc part672) (Route.bc part674))
private theorem part676 : Route 9 22 38 49 0 103 52 :=
  (Route.split 9 22 17 21 22 27 0 0 46 57 52 (Route.bc part666) (Route.bc part675))
private theorem part677 : Route 7 9 9 4 37 0 24 :=
  (Route.split 7 9 4 5 2 2 16 21 0 0 24 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part406)))
private theorem part678 : Route 3 4 5 1 10 5 0 :=
  (Route.bc (Route.split 3 5 2 2 1 0 4 6 0 0 5 (Route.bc (Route.ab part102)) (Route.bc (Route.ab part53))))
private theorem part679 : Route 3 4 9 1 18 10 0 :=
  (Route.split 3 4 4 5 0 1 8 10 5 5 0 (Route.bc part347) part678)
private theorem part680 : Route 4 9 10 2 37 0 17 :=
  (Route.split 4 9 3 7 1 1 10 27 0 0 17 (Route.bc (Route.ab part679)) (Route.bc part109))
private theorem part681 : Route 9 9 10 7 0 32 34 :=
  (Route.bc (Route.split 9 10 4 5 2 5 0 0 17 17 32 (Route.bc (Route.ab part680)) (Route.bc (Route.ab part606))))
private theorem part682 : Route 9 9 17 11 0 56 30 :=
  (Route.split 9 9 7 10 4 7 0 0 24 32 30 (Route.bc (Route.ab part677)) part681)
private theorem part683 : Route 7 9 13 5 55 0 23 :=
  (Route.split 7 9 6 7 2 3 26 29 0 0 23 (Route.bc (Route.ab part623)) (Route.bc (Route.ab part249)))
private theorem part684 : Route 2 4 6 0 15 0 3 :=
  (Route.split 2 4 2 4 0 0 5 10 0 0 3 (Route.bc (Route.ab part10)) part246)
private theorem part685 : Route 4 4 6 0 0 15 6 :=
  (Route.bc (Route.split 4 6 2 2 0 0 0 0 3 3 15 (Route.bc (Route.ab part684)) (Route.bc (Route.ab part684))))
private theorem part686 : Route 1 1 6 0 1 5 0 :=
  (Route.split 1 1 3 3 0 0 0 1 3 2 0 part2 part28)
private theorem part687 : Route 1 2 6 0 10 1 0 :=
  (Route.bc (Route.split 1 6 1 1 0 0 5 5 0 0 1 (Route.bc (Route.ab part686)) (Route.bc (Route.ab part686))))
private theorem part688 : Route 2 2 6 0 2 10 0 :=
  (Route.bc (Route.split 2 6 1 1 0 0 1 1 0 0 10 (Route.bc (Route.ab part687)) (Route.bc (Route.ab part687))))
private theorem part689 : Route 2 4 6 1 14 1 1 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 10 1 0 1 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part688))))
private theorem part690 : Route 4 4 6 1 1 14 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 0 1 3 1 14 (Route.bc (Route.ab part684)) (Route.bc (Route.ab part689))))
private theorem part691 : Route 4 6 6 1 1 7 14 :=
  (Route.split 4 6 2 4 0 1 0 1 3 4 14 (Route.bc (Route.ab part684)) (Route.bc part690))
private theorem part692 : Route 4 6 10 1 1 13 14 :=
  (Route.split 4 6 4 6 0 1 0 1 6 7 14 (Route.bc part685) part691)
private theorem part693 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part38 part650)
private theorem part694 : Route 3 4 6 2 6 2 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 2 2 2 (Route.bc (Route.ab part693)) (Route.bc (Route.ab part693))))
private theorem part695 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab part246)) (Route.bc (Route.ab part419)))
private theorem part696 : Route 4 4 6 0 1 8 10 :=
  (Route.split 4 4 2 4 0 0 0 1 3 5 10 (Route.bc (Route.ab part246)) part695)
private theorem part697 : Route 4 6 7 2 3 14 6 :=
  (Route.split 4 6 3 4 2 0 2 1 4 10 6 (Route.bc (Route.ab part694)) (Route.bc part696))
private theorem part698 : Route 4 7 10 3 4 11 13 :=
  (Route.split 4 7 4 6 1 2 1 3 5 6 13 (Route.bc part470) (Route.bc part697))
private theorem part699 : Route 4 10 13 4 5 27 10 :=
  (Route.split 4 10 6 7 1 3 1 4 14 13 10 (Route.bc part692) (Route.bc part698))
private theorem part700 : Route 4 5 6 1 12 1 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 5 7 4 5 1 (Route.bc (Route.ab part361)) (Route.bc (Route.ab part143))))
private theorem part701 : Route 4 5 7 2 14 0 8 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 0 0 4 4 14 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part105)))))
private theorem part702 : Route 4 5 13 3 26 1 7 :=
  (Route.split 4 5 6 7 1 2 12 14 1 0 7 part700 part701)
private theorem part703 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part23) (Route.bc part23))
private theorem part704 : Route 2 3 7 0 0 7 3 :=
  (Route.split 2 3 3 4 0 0 0 0 3 4 3 part5 part703)
private theorem part705 : Route 2 3 7 1 0 6 2 :=
  (Route.split 2 3 3 4 0 1 0 0 3 3 2 part5 part449)
private theorem part706 : Route 2 6 7 1 0 6 5 :=
  (Route.bc (Route.split 2 7 3 3 0 1 0 0 3 2 6 (Route.bc part704) (Route.bc part705)))
private theorem part707 : Route 2 6 13 2 3 10 4 :=
  (Route.split 2 6 6 7 1 1 3 0 4 6 4 part653 part706)
private theorem part708 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part201 part162)
private theorem part709 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part86)) (Route.bc (Route.ab part708))))
private theorem part710 : Route 3 6 6 0 2 8 9 :=
  (Route.split 3 6 2 4 0 0 0 2 3 5 9 (Route.bc (Route.ab part86)) (Route.bc part709))
private theorem part711 : Route 2 3 7 0 9 1 3 :=
  (Route.split 2 3 3 4 0 0 3 6 1 0 3 part38 part85)
private theorem part712 : Route 3 4 7 0 2 9 6 :=
  (Route.bc (Route.split 3 7 2 2 0 0 1 1 3 3 9 (Route.bc (Route.ab part711)) (Route.bc (Route.ab part711))))
private theorem part713 : Route 3 6 7 0 3 9 9 :=
  (Route.bc (Route.split 3 7 2 4 0 0 1 2 3 6 9 (Route.bc (Route.ab part711)) (Route.bc part712)))
private theorem part714 : Route 3 6 13 0 5 17 9 :=
  (Route.split 3 6 6 7 0 0 2 3 8 9 9 part710 part713)
private theorem part715 : Route 5 6 13 2 3 27 13 :=
  (Route.ab (Route.bc (Route.split 6 13 2 3 2 0 10 17 4 9 3 (Route.bc (Route.ab part707)) (Route.bc (Route.ab part714)))))
private theorem part716 : Route 5 10 13 5 4 24 20 :=
  (Route.bc (Route.split 5 13 4 6 3 2 1 3 7 13 24 (Route.bc (Route.ab part702)) (Route.bc part715)))
private theorem part717 : Route 9 10 13 9 0 51 30 :=
  (Route.ab (Route.bc (Route.split 10 13 4 5 4 5 27 24 10 20 0 (Route.bc (Route.ab part699)) (Route.bc (Route.ab part716)))))
private theorem part718 : Route 9 13 17 14 0 53 46 :=
  (Route.split 9 13 7 10 5 9 0 0 23 30 46 (Route.bc (Route.ab part683)) (Route.bc part717))
private theorem part719 : Route 9 17 22 25 0 76 42 :=
  (Route.split 9 17 9 13 11 14 0 0 30 46 42 (Route.bc part682) (Route.bc part718))
private theorem part720 : Route 9 22 38 52 0 99 49 :=
  (Route.split 9 22 17 21 25 27 0 0 42 57 49 (Route.bc part719) (Route.bc part675))
private theorem part721 : Route 9 22 76 101 0 202 0 :=
  (Route.split 9 22 38 38 49 52 0 0 103 99 0 part676 part720)
private theorem part722 : Route 9 44 76 202 0 101 0 :=
  (Route.bc (Route.split 9 76 22 22 101 101 0 0 0 0 101 (Route.bc part721) (Route.bc part721)))
private theorem part723 : Route 9 66 76 303 0 0 0 :=
  (Route.bc (Route.split 9 76 22 44 101 202 0 0 0 0 0 (Route.bc part721) (Route.bc part722)))
theorem route_9_66_76 : Route 9 66 76 303 0 0 0 := part723

end RectangularH3.SplitRoute26
