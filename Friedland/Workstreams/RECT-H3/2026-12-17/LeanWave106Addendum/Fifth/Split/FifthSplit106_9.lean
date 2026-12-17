import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part2 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part3 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part1 part2)
private theorem part4 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part3) (Route.bc part3)))
private theorem part5 : Route 1 4 4 0 4 0 3 :=
  (Route.split 1 4 2 2 0 0 2 2 0 0 3 (Route.bc part4) (Route.bc part4))
private theorem part6 : Route 2 4 4 0 4 0 6 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 0 0 3 3 4 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5)))))
private theorem part7 : Route 2 4 4 0 4 3 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 3 0 0 3 4 (Route.bc (Route.ab (Route.bc part5))) (Route.bc (Route.ab part5)))))
private theorem part8 : Route 4 4 4 0 3 4 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 3 6 3 4 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part7))))
private theorem part9 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part2) (Route.bc part2))
private theorem part10 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part9)) (Route.bc (Route.ab (Route.bc part9))))
private theorem part11 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part10 part10)
private theorem part12 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part2) part9)
private theorem part13 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part14 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part13)
private theorem part15 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part14) (Route.bc part2))
private theorem part16 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part2) part15)
private theorem part17 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part16))))
private theorem part18 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part19 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part17) (Route.bc part18))
private theorem part20 : Route 2 4 5 1 5 4 1 :=
  (Route.split 2 4 2 3 0 1 2 3 2 2 1 (Route.bc part11) (Route.bc part19))
private theorem part21 : Route 4 4 5 2 4 8 2 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 4 4 1 1 4 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20)))))
private theorem part22 : Route 4 4 9 2 7 17 2 :=
  (Route.split 4 4 4 5 0 2 3 4 9 8 2 (Route.bc part8) part21)
private theorem part23 : Route 4 8 9 4 34 5 4 :=
  (Route.bc (Route.split 4 9 4 4 2 2 17 17 2 2 5 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 8 8 9 8 10 30 8 :=
  (Route.bc (Route.split 8 9 4 4 4 4 5 5 4 4 30 (Route.bc (Route.ab part23)) (Route.bc (Route.ab part23))))
private theorem part25 : Route 8 9 16 16 20 16 22 :=
  (Route.split 8 9 8 8 8 8 10 10 8 8 22 (Route.bc part24) (Route.bc part24))
private theorem part26 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part10) (Route.bc part10))
private theorem part27 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part26))))
private theorem part28 : Route 2 4 5 0 11 2 2 :=
  (Route.split 2 4 2 3 0 0 4 7 1 1 2 (Route.bc (Route.ab part26)) (Route.bc part27))
private theorem part29 : Route 4 4 5 0 4 11 4 :=
  (Route.bc (Route.split 4 5 2 2 0 0 2 2 2 2 11 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part28))))
private theorem part30 : Route 2 4 4 0 4 2 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 2 2 2 2 2 (Route.bc part11) (Route.bc part11)))
private theorem part31 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part2)
private theorem part32 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31))))
private theorem part33 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part32) (Route.bc part16))
private theorem part34 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part33)) (Route.bc (Route.ab part33)))))
private theorem part35 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part34)))
private theorem part36 : Route 4 4 5 2 3 9 2 :=
  (Route.split 4 4 2 3 0 2 2 1 4 5 2 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part35)))
private theorem part37 : Route 4 5 8 2 7 6 9 :=
  (Route.split 4 5 4 4 0 2 4 3 4 2 9 (Route.bc part29) (Route.bc part36))
private theorem part38 : Route 4 5 16 4 14 12 7 :=
  (Route.split 4 5 8 8 2 2 7 7 6 6 7 part37 part37)
private theorem part39 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part1 part31)
private theorem part40 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part39) (Route.bc part39)))
private theorem part41 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part39) (Route.bc part40)))
private theorem part42 : Route 2 3 5 0 3 8 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41)))))
private theorem part43 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part16)) (Route.bc part18))
private theorem part44 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part31) (Route.bc part31)))
private theorem part45 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part31) (Route.bc part44))
private theorem part46 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part45)) (Route.bc (Route.ab (Route.bc part45))))))
private theorem part47 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part43)) part47)
private theorem part49 : Route 3 5 5 1 13 2 3 :=
  (Route.bc (Route.split 3 5 2 3 0 1 8 5 0 3 2 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part48))))
private theorem part50 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part31)) (Route.bc part32))
private theorem part51 : Route 1 3 5 0 9 2 0 :=
  (Route.split 1 3 2 3 0 0 3 6 1 1 0 (Route.bc part12) (Route.bc part50))
private theorem part52 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part31)) (Route.bc part16))
private theorem part53 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part32) part52)
private theorem part54 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 1 2 0 0 0 8 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part53)))))
private theorem part55 : Route 3 4 5 2 4 7 0 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 2 0 0 7 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part54))))
private theorem part56 : Route 4 5 5 3 11 1 3 :=
  (Route.split 4 5 2 3 1 2 4 7 1 0 3 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part55)))
private theorem part57 : Route 5 5 7 4 4 5 10 :=
  (Route.split 5 5 3 4 1 3 3 1 2 3 10 (Route.bc (Route.ab (Route.bc part49))) (Route.bc (Route.ab part56)))
private theorem part58 : Route 5 5 6 2 4 6 12 :=
  (Route.split 5 5 3 3 1 1 2 2 3 3 12 (Route.bc (Route.ab part49)) (Route.bc (Route.ab part49)))
private theorem part59 : Route 5 5 9 3 7 8 11 :=
  (Route.split 5 5 3 6 1 2 3 4 2 6 11 (Route.bc (Route.ab (Route.bc part49))) part58)
private theorem part60 : Route 5 5 16 7 11 13 7 :=
  (Route.split 5 5 7 9 4 3 4 7 5 8 7 part57 part59)
private theorem part61 : Route 5 9 16 11 25 7 14 :=
  (Route.bc (Route.split 5 16 4 5 4 7 12 13 7 7 7 (Route.bc (Route.ab part38)) (Route.bc (Route.ab part60))))
private theorem part62 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part9)) part10)
private theorem part63 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part32))))
private theorem part64 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part62) (Route.bc (Route.ab part63)))
private theorem part65 : Route 2 4 5 0 9 3 2 :=
  (Route.split 2 4 2 3 0 0 4 5 1 2 2 (Route.bc (Route.ab part26)) (Route.bc part64))
private theorem part66 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part10 part62)
private theorem part67 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part1)
private theorem part68 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part69 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part68)
private theorem part70 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part69)
private theorem part71 : Route 1 2 3 0 4 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 3 1 0 1 0 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part70))))
private theorem part72 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part71))))
private theorem part73 : Route 2 2 5 0 2 6 1 :=
  (Route.split 2 2 2 3 0 0 1 1 2 4 1 (Route.bc part10) part72)
private theorem part74 : Route 2 4 5 0 9 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 0 3 6 2 1 2 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part73))))
private theorem part75 : Route 4 4 5 0 5 9 5 :=
  (Route.bc (Route.split 4 5 2 2 0 0 3 2 2 3 9 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part74))))
private theorem part76 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part12)) (Route.bc (Route.ab part12))))
private theorem part77 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part76) (Route.bc part18))
private theorem part78 : Route 2 4 5 0 5 5 2 :=
  (Route.split 2 4 2 3 0 0 2 3 2 3 2 (Route.bc part11) (Route.bc part77))
private theorem part79 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part50)) (Route.bc (Route.ab (Route.bc part50))))))
private theorem part80 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part62)) part79)
private theorem part81 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part9)))
private theorem part82 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part9)) (Route.ab part81))
private theorem part83 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part44)) (Route.bc part82))
private theorem part84 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part63)) part83)
private theorem part85 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 1 1 1 7 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part84))))
private theorem part86 : Route 4 5 5 1 12 4 4 :=
  (Route.split 4 5 2 3 0 1 5 7 2 2 4 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part85)))
private theorem part87 : Route 4 5 9 1 21 9 4 :=
  (Route.split 4 5 4 5 0 1 9 12 5 4 4 (Route.bc (Route.ab part75)) part86)
private theorem part88 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part63)) (Route.bc part82))
private theorem part89 : Route 3 4 4 2 2 2 4 :=
  (Route.split 3 4 2 2 1 1 1 1 1 1 4 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part88)))
private theorem part90 : Route 4 4 5 2 5 7 2 :=
  (Route.split 4 4 2 3 0 2 3 2 3 4 2 (Route.bc (Route.ab part7)) (Route.bc (Route.ab part89)))
private theorem part91 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part9)))
private theorem part92 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part91 part62)
private theorem part93 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part81 part62)
private theorem part94 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part92) (Route.bc part93)))
private theorem part95 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part50)))))
private theorem part96 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part79)))
private theorem part97 : Route 3 4 5 0 3 9 3 :=
  (Route.split 3 4 2 3 0 0 2 1 3 6 3 (Route.bc (Route.ab part77)) (Route.bc part96))
private theorem part98 : Route 4 5 5 1 12 2 6 :=
  (Route.bc (Route.split 4 5 2 3 1 0 3 9 3 3 2 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part97))))
private theorem part99 : Route 4 5 9 3 19 4 4 :=
  (Route.split 4 5 4 5 2 1 7 12 2 2 4 (Route.bc (Route.ab part90)) part98)
private theorem part100 : Route 5 8 9 4 13 18 8 :=
  (Route.bc (Route.split 5 9 4 4 1 3 9 4 4 4 18 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part99))))
private theorem part101 : Route 2 5 8 1 10 3 4 :=
  (Route.split 2 5 4 4 0 1 5 5 2 1 4 (Route.bc part78) (Route.bc part20))
private theorem part102 : Route 4 5 8 2 9 6 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 1 3 3 4 4 9 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part101)))))
private theorem part103 : Route 2 3 8 1 6 3 2 :=
  (Route.split 2 3 4 4 1 0 3 3 1 2 2 part19 part77)
private theorem part104 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part83)) part47)
private theorem part105 : Route 3 3 8 1 6 6 3 :=
  (Route.split 3 3 3 5 0 1 2 4 3 3 3 part47 (Route.ab part104))
private theorem part106 : Route 3 5 8 2 9 5 5 :=
  (Route.bc (Route.split 3 8 2 3 1 1 3 6 2 3 5 (Route.bc (Route.ab part103)) (Route.bc part105)))
private theorem part107 : Route 5 5 8 3 8 8 9 :=
  (Route.bc (Route.split 5 8 2 3 1 2 3 5 4 5 8 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part106))))
private theorem part108 : Route 5 8 9 5 14 17 6 :=
  (Route.split 5 8 4 5 2 3 6 8 8 9 6 (Route.bc (Route.ab part102)) (Route.bc part107))
private theorem part109 : Route 5 9 16 9 27 14 13 :=
  (Route.split 5 9 8 8 4 5 13 14 8 6 13 (Route.bc part100) (Route.bc part108))
private theorem part110 : Route 9 10 16 20 21 16 27 :=
  (Route.bc (Route.split 9 16 5 5 11 9 7 14 14 13 16 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part109))))
private theorem part111 : Route 9 16 18 36 37 49 0 :=
  (Route.split 9 16 8 10 16 20 16 21 22 27 0 (Route.bc (Route.ab part25)) (Route.bc part110))
private theorem part112 : Route 4 5 6 2 14 4 3 :=
  (Route.split 4 5 3 3 1 1 7 7 2 2 3 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part85)))
private theorem part113 : Route 4 5 9 3 21 6 2 :=
  (Route.split 4 5 3 6 1 2 7 14 2 4 2 (Route.bc (Route.ab part85)) part112)
private theorem part114 : Route 4 9 9 5 38 4 4 :=
  (Route.split 4 9 4 5 2 3 17 21 2 2 4 (Route.bc (Route.ab part22)) (Route.bc part113))
private theorem part115 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part4)))))
private theorem part116 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part115)))
private theorem part117 : Route 2 4 5 1 9 2 1 :=
  (Route.split 2 4 2 3 0 1 4 5 1 1 1 (Route.bc (Route.ab part26)) (Route.bc part88))
private theorem part118 : Route 2 4 9 1 19 3 1 :=
  (Route.split 2 4 4 5 0 1 10 9 1 2 1 part116 part117)
private theorem part119 : Route 4 4 9 2 6 18 2 :=
  (Route.bc (Route.split 4 9 2 2 1 1 3 3 1 1 18 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part118))))
private theorem part120 : Route 3 4 5 0 6 8 2 :=
  (Route.bc (Route.split 3 5 2 2 0 0 3 3 1 1 8 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part80))))
private theorem part121 : Route 4 5 5 1 12 3 5 :=
  (Route.split 4 5 2 3 1 0 4 8 1 2 5 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part120)))
private theorem part122 : Route 4 5 9 3 20 5 3 :=
  (Route.split 4 5 4 5 2 1 8 12 2 3 3 (Route.bc (Route.ab part21)) part121)
private theorem part123 : Route 4 9 9 5 38 3 5 :=
  (Route.bc (Route.split 4 9 4 5 2 3 18 20 2 3 3 (Route.bc (Route.ab part119)) (Route.bc part122)))
private theorem part124 : Route 8 9 9 10 33 7 9 :=
  (Route.ab (Route.bc (Route.split 9 9 4 4 5 5 4 3 4 5 33 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part123)))))
private theorem part125 : Route 8 9 9 10 33 8 8 :=
  (Route.ab (Route.bc (Route.split 9 9 4 4 5 5 4 4 4 4 33 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part114)))))
private theorem part126 : Route 9 9 16 20 15 17 23 :=
  (Route.split 9 9 8 8 10 10 7 8 9 8 23 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part125)))
private theorem part127 : Route 2 4 9 1 9 8 1 :=
  (Route.split 2 4 4 5 0 1 4 5 4 4 1 (Route.bc part30) part20)
private theorem part128 : Route 4 4 9 2 8 16 2 :=
  (Route.ab (Route.bc (Route.split 4 9 2 2 1 1 8 8 1 1 8 (Route.bc (Route.ab part127)) (Route.bc (Route.ab part127)))))
private theorem part129 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part2) (Route.bc part69))
private theorem part130 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part129)) (Route.bc part10))
private theorem part131 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 1 0 0 2 1 1 2 (Route.bc part17) (Route.bc part130))
private theorem part132 : Route 3 4 4 1 4 2 5 :=
  (Route.bc (Route.split 3 4 2 2 1 0 2 2 2 3 2 (Route.bc (Route.ab part131)) (Route.bc (Route.ab part77))))
private theorem part133 : Route 2 2 6 0 3 6 1 :=
  (Route.split 2 2 2 4 0 0 1 2 2 4 1 (Route.bc part10) part26)
private theorem part134 : Route 2 4 6 0 12 3 2 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 1 1 3 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133))))
private theorem part135 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part1) (Route.bc part1))
private theorem part136 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part135)) part18)
private theorem part137 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part10 part81)
private theorem part138 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part137))))
private theorem part139 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part136)) part138)
private theorem part140 : Route 4 4 6 1 4 11 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 3 1 2 2 11 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part139))))
private theorem part141 : Route 4 4 9 2 6 16 3 :=
  (Route.split 4 4 3 6 1 1 2 4 5 11 3 (Route.bc (Route.ab part132)) part140)
private theorem part142 : Route 4 8 9 4 14 14 5 :=
  (Route.bc (Route.split 4 9 4 4 2 2 8 6 2 3 14 (Route.bc part128) (Route.bc part141)))
private theorem part143 : Route 4 8 9 4 16 14 4 :=
  (Route.bc (Route.split 4 9 4 4 2 2 8 8 2 2 14 (Route.bc part128) (Route.bc part128)))
private theorem part144 : Route 4 9 16 8 30 9 10 :=
  (Route.split 4 9 8 8 4 4 14 16 5 4 10 (Route.bc part142) (Route.bc part143))
private theorem part145 : Route 5 5 8 2 7 9 11 :=
  (Route.split 5 5 4 4 1 1 3 4 5 4 11 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part86)))
private theorem part146 : Route 5 8 9 4 13 19 7 :=
  (Route.split 5 8 4 5 2 2 6 7 8 11 7 (Route.bc (Route.ab part102)) (Route.bc part145))
private theorem part147 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part62)))
private theorem part148 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part12) (Route.bc part12))
private theorem part149 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part148)) (Route.bc (Route.ab part88))))
private theorem part150 : Route 3 4 5 1 9 2 3 :=
  (Route.split 3 4 2 3 0 1 4 5 1 1 3 (Route.bc (Route.ab part147)) (Route.bc (Route.ab part149)))
private theorem part151 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part12)) (Route.bc part18))
private theorem part152 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part17) part151)
private theorem part153 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part66) (Route.bc part152)))
private theorem part154 : Route 4 5 5 2 4 4 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 2 2 4 4 4 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part153)))))
private theorem part155 : Route 4 5 8 3 6 7 7 :=
  (Route.split 4 5 3 5 1 2 2 4 3 4 7 (Route.bc (Route.ab part150)) part154)
private theorem part156 : Route 5 8 9 5 16 18 4 :=
  (Route.split 5 8 4 5 3 2 7 9 7 11 4 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part145)))
private theorem part157 : Route 5 9 16 9 29 11 14 :=
  (Route.split 5 9 8 8 4 5 13 16 7 4 14 (Route.bc part146) (Route.bc part156))
private theorem part158 : Route 9 9 16 17 20 21 24 :=
  (Route.bc (Route.split 9 16 4 5 8 9 9 11 10 14 21 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part157))))
private theorem part159 : Route 9 16 18 37 36 47 0 :=
  (Route.split 9 16 9 9 20 17 15 21 23 24 0 (Route.bc part126) (Route.bc (Route.ab part158)))
private theorem part160 : Route 16 18 18 73 96 0 0 :=
  (Route.split 16 18 9 9 36 37 49 47 0 0 0 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part159)))
private theorem part161 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 0 1 1 1 2 1 1 part62 part82)
private theorem part162 : Route 2 2 6 0 3 3 2 :=
  (Route.split 2 2 3 3 0 0 1 2 2 1 2 part62 (Route.ab part62))
private theorem part163 : Route 2 4 6 1 6 2 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 3 3 1 2 2 (Route.bc (Route.ab part161)) (Route.bc part162)))
private theorem part164 : Route 4 4 6 2 4 5 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 2 2 3 3 5 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part163))))
private theorem part165 : Route 2 3 3 0 2 1 4 :=
  (Route.split 2 3 1 2 0 0 1 1 0 1 4 (Route.bc (Route.ab part32)) (Route.bc part72))
private theorem part166 : Route 2 3 5 0 4 6 1 :=
  (Route.split 2 3 2 3 0 0 2 2 2 4 1 (Route.bc (Route.ab part62)) (Route.bc part165))
private theorem part167 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part62) part46)
private theorem part168 : Route 3 4 5 0 10 4 3 :=
  (Route.bc (Route.split 3 5 2 2 0 0 6 4 1 2 4 (Route.bc (Route.ab part166)) (Route.bc (Route.ab part167))))
private theorem part169 : Route 4 5 6 1 6 6 9 :=
  (Route.split 4 5 3 3 0 1 4 2 3 3 9 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part150)))
private theorem part170 : Route 4 6 9 3 10 15 4 :=
  (Route.split 4 6 4 5 2 1 4 6 6 9 4 (Route.bc part164) (Route.bc part169))
private theorem part171 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part76) part151)
private theorem part172 : Route 3 4 5 0 11 3 3 :=
  (Route.bc (Route.split 3 5 2 2 0 0 8 3 0 3 3 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part171))))
private theorem part173 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part62) (Route.bc part82))
private theorem part174 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part3) (Route.bc part4)))
private theorem part175 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part173)))))
private theorem part176 : Route 3 4 5 2 9 2 1 :=
  (Route.split 3 4 2 3 1 1 3 6 1 1 1 (Route.bc (Route.ab part173)) (Route.bc (Route.ab part175)))
private theorem part177 : Route 4 5 6 2 5 4 9 :=
  (Route.split 4 5 3 3 0 2 3 2 3 1 9 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part176)))
private theorem part178 : Route 5 5 6 2 5 5 12 :=
  (Route.split 5 5 3 3 1 1 2 3 3 2 12 (Route.bc (Route.ab part49)) (Route.bc (Route.ab (Route.bc part49))))
private theorem part179 : Route 5 6 9 4 9 21 3 :=
  (Route.split 5 6 4 5 2 2 4 5 9 12 3 (Route.bc (Route.ab part177)) (Route.bc part178))
private theorem part180 : Route 6 9 9 7 36 6 7 :=
  (Route.bc (Route.split 6 9 4 5 3 4 15 21 4 3 6 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part179))))
private theorem part181 : Route 9 9 10 12 10 11 31 :=
  (Route.split 9 9 4 6 5 7 4 6 4 7 31 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part180)))
private theorem part182 : Route 2 2 11 0 5 6 2 :=
  (Route.split 2 2 5 6 0 0 2 3 3 3 2 part66 part162)
private theorem part183 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part10 part82)
private theorem part184 : Route 2 2 11 1 5 5 1 :=
  (Route.split 2 2 5 6 1 0 2 3 2 3 1 part183 part162)
private theorem part185 : Route 2 4 11 1 10 5 3 :=
  (Route.bc (Route.split 2 11 2 2 0 1 5 5 2 1 5 (Route.bc part182) (Route.bc part184)))
private theorem part186 : Route 4 4 11 2 9 10 6 :=
  (Route.ab (Route.bc (Route.split 4 11 2 2 1 1 5 5 3 3 9 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part185)))))
private theorem part187 : Route 2 4 6 0 6 3 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 3 3 2 2 3 (Route.bc part162) (Route.bc part162)))
private theorem part188 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part151)))
private theorem part189 : Route 3 4 6 1 5 4 5 :=
  (Route.split 3 4 3 3 0 1 2 3 3 1 5 (Route.bc part188) (Route.bc part149))
private theorem part190 : Route 4 5 6 1 7 5 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 3 4 4 5 5 (Route.bc (Route.ab part187)) (Route.bc (Route.ab part189))))
private theorem part191 : Route 4 5 11 3 11 9 7 :=
  (Route.split 4 5 5 6 2 1 4 7 4 5 7 part154 part190)
private theorem part192 : Route 4 9 11 5 20 7 13 :=
  (Route.bc (Route.split 4 11 4 5 2 3 9 11 6 7 7 (Route.bc part186) (Route.bc part191)))
private theorem part193 : Route 2 5 5 1 13 1 2 :=
  (Route.bc (Route.split 2 5 2 3 0 1 6 7 1 1 1 (Route.bc (Route.ab part73)) (Route.bc part84)))
private theorem part194 : Route 2 5 9 1 24 4 1 :=
  (Route.split 2 5 4 5 0 1 11 13 2 2 1 (Route.bc part28) (Route.bc part193))
private theorem part195 : Route 3 5 9 1 24 6 2 :=
  (Route.split 3 5 4 5 0 1 11 13 3 3 2 (Route.bc part172) (Route.bc part49))
private theorem part196 : Route 5 5 9 2 10 23 3 :=
  (Route.bc (Route.split 5 9 2 3 1 1 4 6 1 2 23 (Route.bc (Route.ab part194)) (Route.bc (Route.ab part195))))
private theorem part197 : Route 5 9 11 6 19 6 19 :=
  (Route.split 5 9 5 6 2 4 10 9 3 3 19 (Route.bc part196) (Route.bc part179))
private theorem part198 : Route 9 9 11 11 13 14 32 :=
  (Route.bc (Route.split 9 11 4 5 5 6 7 6 13 19 14 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part197))))
private theorem part199 : Route 9 9 21 23 23 25 20 :=
  (Route.split 9 9 10 11 12 11 10 13 11 14 20 part181 part198)
private theorem part200 : Route 9 18 21 46 50 0 40 :=
  (Route.bc (Route.split 9 21 9 9 23 23 25 25 20 20 0 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part199))))
private theorem part201 : Route 4 9 10 5 18 6 13 :=
  (Route.split 4 9 4 6 2 3 8 10 2 4 13 (Route.bc part128) (Route.bc part170))
private theorem part202 : Route 2 5 5 1 5 3 3 :=
  (Route.split 2 5 2 3 1 0 1 4 1 2 3 (Route.bc part93) (Route.bc part167))
private theorem part203 : Route 4 5 5 2 4 5 7 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 3 2 3 4 4 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part153)))))
private theorem part204 : Route 2 5 5 0 5 3 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 2 3 2 3 3 (Route.bc part66) (Route.bc part171)))
private theorem part205 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part79)))
private theorem part206 : Route 3 3 5 0 2 3 6 :=
  (Route.split 3 3 2 3 0 0 1 1 1 2 6 (Route.bc (Route.ab part79)) part205)
private theorem part207 : Route 3 5 5 0 5 3 9 :=
  (Route.bc (Route.split 3 5 2 3 0 0 3 2 3 6 3 (Route.bc (Route.ab part171)) (Route.bc part206)))
private theorem part208 : Route 5 5 5 0 5 6 14 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 0 0 3 3 5 9 5 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part207)))))
private theorem part209 : Route 5 5 9 2 10 21 4 :=
  (Route.split 5 5 4 5 2 0 5 5 7 14 4 (Route.bc (Route.ab part203)) (Route.bc part208))
private theorem part210 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part66) (Route.bc part183)))
private theorem part211 : Route 2 5 9 2 9 7 1 :=
  (Route.split 2 5 4 5 1 1 4 5 3 4 1 (Route.bc part210) (Route.bc part153))
private theorem part212 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 4 2 2 2 3 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part152))))
private theorem part213 : Route 3 3 5 0 1 4 6 :=
  (Route.split 3 3 2 3 0 0 0 1 2 2 6 (Route.bc (Route.ab part95)) part205)
private theorem part214 : Route 3 5 5 1 3 3 8 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 1 2 6 3 (Route.bc (Route.ab part152)) (Route.bc part213)))
private theorem part215 : Route 3 5 9 2 9 12 2 :=
  (Route.split 3 5 4 5 1 1 6 3 4 8 2 (Route.bc part212) (Route.bc part214))
private theorem part216 : Route 5 5 9 4 7 19 3 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 2 2 7 12 1 2 7 (Route.bc (Route.ab part211)) (Route.bc (Route.ab part215)))))
private theorem part217 : Route 5 9 10 6 17 7 17 :=
  (Route.split 5 9 5 5 2 4 10 7 4 3 17 (Route.bc part209) (Route.bc part216))
private theorem part218 : Route 9 9 10 11 12 13 30 :=
  (Route.ab (Route.bc (Route.split 9 10 4 5 5 6 6 7 13 17 12 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part217)))))
private theorem part219 : Route 2 4 11 2 10 4 2 :=
  (Route.bc (Route.split 2 11 2 2 1 1 5 5 1 1 4 (Route.bc part184) (Route.bc part184)))
private theorem part220 : Route 4 4 11 4 8 8 4 :=
  (Route.bc (Route.split 4 11 2 2 2 2 4 4 2 2 8 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part219))))
private theorem part221 : Route 4 9 11 7 19 5 11 :=
  (Route.bc (Route.split 4 11 4 5 4 3 8 11 4 7 5 (Route.bc part220) (Route.bc part191)))
private theorem part222 : Route 3 3 5 2 2 7 0 :=
  (Route.bc (Route.split 3 5 1 2 1 1 0 2 0 0 7 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part54))))
private theorem part223 : Route 3 5 5 2 11 2 2 :=
  (Route.split 3 5 2 3 0 2 4 7 2 0 2 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part222)))
private theorem part224 : Route 5 5 7 3 6 6 10 :=
  (Route.split 5 5 3 4 2 1 2 4 2 4 10 (Route.bc (Route.ab part223)) (Route.bc (Route.ab part86)))
private theorem part225 : Route 5 5 11 4 10 10 9 :=
  (Route.split 5 5 4 7 1 3 4 6 4 6 9 (Route.bc (Route.ab part86)) part224)
private theorem part226 : Route 5 9 11 7 19 7 16 :=
  (Route.bc (Route.split 5 11 4 5 3 4 9 10 7 9 7 (Route.bc (Route.ab part191)) (Route.bc part225)))
private theorem part227 : Route 9 9 11 14 12 12 27 :=
  (Route.bc (Route.split 9 11 4 5 7 7 5 7 11 16 12 (Route.bc (Route.ab part221)) (Route.bc (Route.ab part226))))
private theorem part228 : Route 9 9 21 25 24 25 16 :=
  (Route.split 9 9 10 11 11 14 12 12 13 12 16 part218 part227)
private theorem part229 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part174)))))
private theorem part230 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part229)) (Route.bc (Route.ab part173)))
private theorem part231 : Route 4 4 5 1 2 4 9 :=
  (Route.split 4 4 2 3 0 1 1 1 2 2 9 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part230)))
private theorem part232 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part62)) (Route.bc part151))
private theorem part233 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part82) part46)
private theorem part234 : Route 3 4 5 1 8 4 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 5 3 1 1 4 (Route.bc (Route.ab part232)) (Route.bc (Route.ab part233))))
private theorem part235 : Route 4 5 5 1 7 4 8 :=
  (Route.split 4 5 2 3 0 1 3 4 2 2 8 (Route.bc (Route.ab part65)) (Route.bc (Route.ab part234)))
private theorem part236 : Route 4 5 9 2 9 17 3 :=
  (Route.split 4 5 4 5 1 1 2 7 9 8 3 (Route.bc part231) (Route.bc part235))
private theorem part237 : Route 5 9 9 6 36 5 6 :=
  (Route.bc (Route.split 5 9 4 5 2 4 17 19 3 3 5 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part216))))
private theorem part238 : Route 9 9 10 12 10 12 30 :=
  (Route.split 9 9 5 5 6 6 5 5 6 6 30 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part237)))
private theorem part239 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part240 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part239)
private theorem part241 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part240) (Route.bc (Route.ab part70))))
private theorem part242 : Route 2 3 4 0 3 5 1 :=
  (Route.split 2 3 1 3 0 0 0 3 2 3 1 (Route.bc (Route.ab part241)) (Route.bc part151))
private theorem part243 : Route 2 3 9 0 7 11 1 :=
  (Route.split 2 3 4 5 0 0 3 4 5 6 1 part242 part166)
private theorem part244 : Route 2 3 9 1 6 7 1 :=
  (Route.split 2 3 4 5 1 0 2 4 3 4 1 part173 part167)
private theorem part245 : Route 3 4 9 1 18 6 2 :=
  (Route.bc (Route.split 3 9 2 2 0 1 11 7 1 1 6 (Route.bc (Route.ab part243)) (Route.bc (Route.ab part244))))
private theorem part246 : Route 3 4 9 2 17 5 1 :=
  (Route.split 3 4 4 5 1 1 9 8 1 4 1 part230 part234)
private theorem part247 : Route 4 6 9 3 11 16 3 :=
  (Route.bc (Route.split 4 9 3 3 1 2 6 5 2 1 16 (Route.bc (Route.ab part245)) (Route.bc (Route.ab part246))))
private theorem part248 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part70) (Route.bc (Route.ab part31))))
private theorem part249 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part248)) (Route.bc part82)))
private theorem part250 : Route 2 3 5 1 3 4 1 :=
  (Route.split 2 3 2 3 0 1 1 2 2 2 1 (Route.bc part62) (Route.bc part249))
private theorem part251 : Route 3 4 5 1 8 3 3 :=
  (Route.bc (Route.split 3 5 2 2 0 1 4 4 2 1 3 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part250))))
private theorem part252 : Route 3 5 9 2 21 5 2 :=
  (Route.split 3 5 4 5 1 1 8 13 3 2 2 (Route.bc part251) part49)
private theorem part253 : Route 5 6 9 4 10 19 4 :=
  (Route.bc (Route.split 5 9 3 3 2 2 5 5 2 2 19 (Route.bc (Route.ab part252)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 6 9 9 7 35 7 7 :=
  (Route.split 6 9 4 5 3 4 16 19 3 4 7 (Route.bc (Route.ab part247)) (Route.bc (Route.ab part253)))
private theorem part255 : Route 9 9 11 13 12 13 29 :=
  (Route.split 9 9 5 6 6 7 5 7 6 7 29 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part254)))
private theorem part256 : Route 9 9 21 25 22 25 17 :=
  (Route.split 9 9 10 11 12 13 10 12 12 13 17 part238 part255)
private theorem part257 : Route 9 18 21 50 46 0 33 :=
  (Route.bc (Route.split 9 21 9 9 25 25 24 22 16 17 0 (Route.bc part228) (Route.bc part256)))
private theorem part258 : Route 18 18 21 96 0 0 73 :=
  (Route.bc (Route.split 18 21 9 9 46 50 0 0 40 33 0 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part257))))
private theorem part259 : Route 18 18 37 169 0 0 0 :=
  (Route.split 18 18 16 21 73 96 0 0 0 0 0 (Route.bc (Route.ab part160)) part258)
theorem route_18_18_37 : Route 18 18 37 169 0 0 0 := part259
private theorem part260 : Route 2 2 9 1 4 4 1 :=
  (Route.split 2 2 4 5 0 1 2 2 2 2 1 part11 part183)
private theorem part261 : Route 2 2 9 0 4 5 2 :=
  (Route.split 2 2 4 5 0 0 2 2 2 3 2 part11 part66)
private theorem part262 : Route 2 4 9 1 8 4 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 4 4 1 2 4 (Route.bc part260) (Route.bc part261)))
private theorem part263 : Route 2 5 9 1 10 4 4 :=
  (Route.split 2 5 4 5 0 1 5 5 2 2 4 (Route.bc part78) part153)
private theorem part264 : Route 2 9 9 2 18 3 7 :=
  (Route.bc (Route.split 2 9 4 5 1 1 8 10 3 4 3 (Route.bc part262) (Route.bc part263)))
private theorem part265 : Route 4 9 9 4 16 6 14 :=
  (Route.ab (Route.bc (Route.split 9 9 2 2 2 2 3 3 7 7 16 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part264)))))
private theorem part266 : Route 2 4 5 0 6 1 5 :=
  (Route.split 2 4 2 3 0 0 3 3 0 1 5 (Route.bc part136) (Route.bc part242))
private theorem part267 : Route 3 4 5 2 4 2 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 2 2 2 2 (Route.bc (Route.ab part152)) (Route.bc (Route.ab part152))))
private theorem part268 : Route 4 5 5 2 3 4 9 :=
  (Route.bc (Route.split 4 5 2 3 0 2 1 2 5 4 4 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part267))))
private theorem part269 : Route 4 5 9 2 7 8 9 :=
  (Route.split 4 5 4 5 0 2 4 3 4 4 9 (Route.bc part29) part268)
private theorem part270 : Route 2 5 9 2 10 3 3 :=
  (Route.split 2 5 4 5 1 1 5 5 1 2 3 (Route.bc part20) part153)
private theorem part271 : Route 4 5 9 4 8 6 6 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 2 3 3 3 3 8 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part270)))))
private theorem part272 : Route 4 9 10 6 15 15 4 :=
  (Route.split 4 9 5 5 2 4 7 8 9 6 4 (Route.bc part269) (Route.bc part271))
private theorem part273 : Route 4 9 19 10 31 29 0 :=
  (Route.split 4 9 9 10 4 6 16 15 14 15 0 (Route.bc part265) part272)
private theorem part274 : Route 2 2 5 0 3 5 1 :=
  (Route.split 2 2 2 3 0 0 1 2 2 3 1 (Route.bc part10) part130)
private theorem part275 : Route 2 5 5 1 6 2 4 :=
  (Route.split 2 5 2 3 0 1 3 3 1 1 4 (Route.bc part274) (Route.bc part250))
private theorem part276 : Route 2 5 9 1 11 4 4 :=
  (Route.split 2 5 4 5 0 1 5 6 2 2 4 (Route.bc part78) part275)
private theorem part277 : Route 4 5 9 3 9 7 7 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 1 3 4 3 4 9 (Route.bc (Route.ab part270)) (Route.bc (Route.ab part276)))))
private theorem part278 : Route 5 5 9 3 6 9 11 :=
  (Route.split 5 5 3 6 1 2 2 4 3 6 11 (Route.bc (Route.ab part49)) part58)
private theorem part279 : Route 5 9 9 6 13 6 18 :=
  (Route.bc (Route.split 5 9 4 5 3 3 7 6 7 11 6 (Route.bc (Route.ab part277)) (Route.bc part278)))
private theorem part280 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part249))))
private theorem part281 : Route 3 3 5 1 2 7 2 :=
  (Route.split 3 3 2 3 0 1 1 1 3 4 2 (Route.bc (Route.ab part151)) (Route.bc part280))
private theorem part282 : Route 3 5 5 1 5 3 7 :=
  (Route.split 3 5 2 3 0 1 3 2 1 2 7 (Route.bc (Route.ab part80)) (Route.bc part281))
private theorem part283 : Route 3 5 9 2 9 5 6 :=
  (Route.split 3 5 4 5 1 1 4 5 2 3 6 (Route.bc part85) part282)
private theorem part284 : Route 5 5 9 3 8 9 10 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 1 2 4 5 4 6 8 (Route.bc (Route.ab part263)) (Route.bc (Route.ab part283)))))
private theorem part285 : Route 5 9 10 6 16 20 6 :=
  (Route.split 5 9 5 5 3 3 8 8 10 10 6 (Route.bc part284) (Route.bc part284))
private theorem part286 : Route 5 9 19 12 29 38 0 :=
  (Route.split 5 9 9 10 6 6 13 16 18 20 0 (Route.bc part279) part285)
private theorem part287 : Route 9 9 19 22 19 67 0 :=
  (Route.ab (Route.bc (Route.split 9 19 4 5 10 12 29 38 0 0 19 (Route.bc (Route.ab part273)) (Route.bc (Route.ab part286)))))
private theorem part288 : Route 4 5 5 0 5 5 11 :=
  (Route.split 4 5 2 3 0 0 2 3 2 3 11 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part172)))
private theorem part289 : Route 3 5 5 2 3 3 6 :=
  (Route.split 3 5 2 3 1 1 1 2 1 2 6 (Route.bc (Route.ab part84)) (Route.bc part281))
private theorem part290 : Route 5 5 5 2 3 6 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 0 2 3 3 5 6 3 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part289)))))
private theorem part291 : Route 5 5 9 2 11 22 3 :=
  (Route.split 5 5 4 5 0 2 5 6 11 11 3 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part290)))
private theorem part292 : Route 2 4 5 0 4 3 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 2 2 2 2 3 (Route.bc part66) (Route.bc part66)))
private theorem part293 : Route 2 5 9 1 9 8 2 :=
  (Route.split 2 5 4 5 0 1 4 5 4 4 2 (Route.bc part292) (Route.bc part153))
private theorem part294 : Route 3 5 9 3 7 12 1 :=
  (Route.split 3 5 4 5 2 1 4 3 4 8 1 (Route.bc part267) (Route.bc part214))
private theorem part295 : Route 5 5 9 4 6 20 3 :=
  (Route.ab (Route.bc (Route.split 5 9 2 3 1 3 8 12 2 1 6 (Route.bc (Route.ab part293)) (Route.bc (Route.ab part294)))))
private theorem part296 : Route 5 9 10 6 17 6 18 :=
  (Route.split 5 9 5 5 2 4 11 6 3 3 18 (Route.bc part291) (Route.bc part295))
private theorem part297 : Route 9 10 10 12 12 11 36 :=
  (Route.bc (Route.split 9 10 5 5 6 6 6 6 18 18 11 (Route.bc (Route.ab part296)) (Route.bc (Route.ab part296))))
private theorem part298 : Route 9 10 19 23 25 66 0 :=
  (Route.split 9 10 9 10 11 12 13 12 30 36 0 (Route.bc (Route.ab part218)) (Route.bc part297))
private theorem part299 : Route 9 19 19 45 44 0 44 :=
  (Route.split 9 19 9 10 22 23 19 25 0 0 44 (Route.bc part287) (Route.bc part298))
private theorem part300 : Route 4 4 5 1 3 3 9 :=
  (Route.split 4 4 2 3 0 1 2 1 1 2 9 (Route.bc (Route.ab (Route.bc part116))) (Route.bc (Route.ab part230)))
private theorem part301 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part88)) (Route.bc part188))
private theorem part302 : Route 4 5 5 1 7 3 9 :=
  (Route.bc (Route.split 4 5 2 3 0 1 3 4 4 5 3 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part301))))
private theorem part303 : Route 4 5 9 2 10 18 2 :=
  (Route.split 4 5 4 5 1 1 3 7 9 9 2 (Route.bc part300) (Route.bc part302))
private theorem part304 : Route 5 9 9 4 39 6 8 :=
  (Route.split 5 9 4 5 2 2 18 21 2 4 8 (Route.bc (Route.ab part303)) (Route.bc (Route.ab part209)))
private theorem part305 : Route 9 9 9 9 10 12 34 :=
  (Route.split 9 9 4 5 5 4 4 6 4 8 34 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part304)))
private theorem part306 : Route 5 9 9 6 15 6 17 :=
  (Route.bc (Route.split 5 9 4 5 3 3 7 8 7 10 6 (Route.bc (Route.ab part277)) (Route.bc part284)))
private theorem part307 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part13 part68)
private theorem part308 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part307)
private theorem part309 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part308) (Route.bc part31)))
private theorem part310 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part309)))))
private theorem part311 : Route 2 3 4 1 2 1 3 :=
  (Route.split 2 3 2 2 1 0 1 1 0 1 3 (Route.bc part310) (Route.bc part72))
private theorem part312 : Route 2 4 5 1 4 5 1 :=
  (Route.split 2 4 2 3 0 1 2 2 2 3 1 (Route.bc part11) (Route.bc part311))
private theorem part313 : Route 4 4 5 1 4 10 3 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 5 5 2 1 4 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part312)))))
private theorem part314 : Route 3 4 5 1 4 2 6 :=
  (Route.split 3 4 2 3 0 1 2 2 1 1 6 (Route.bc (Route.ab part27)) (Route.bc part175))
private theorem part315 : Route 4 5 5 2 4 3 9 :=
  (Route.bc (Route.split 4 5 2 3 1 1 2 2 3 6 3 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part314))))
private theorem part316 : Route 4 5 9 3 8 6 8 :=
  (Route.split 4 5 4 5 1 2 4 4 3 3 8 (Route.bc part313) part315)
private theorem part317 : Route 5 9 9 6 15 5 18 :=
  (Route.bc (Route.split 5 9 4 5 3 3 6 9 8 10 5 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part284))))
private theorem part318 : Route 9 9 10 12 11 35 9 :=
  (Route.split 9 9 5 5 6 6 6 5 17 18 9 (Route.bc (Route.ab part306)) (Route.bc (Route.ab part317)))
private theorem part319 : Route 9 9 19 21 21 69 0 :=
  (Route.split 9 9 9 10 9 12 10 11 34 35 0 (Route.bc part305) part318)
private theorem part320 : Route 9 9 10 11 12 12 31 :=
  (Route.bc (Route.split 9 10 4 5 5 6 6 6 13 18 12 (Route.bc (Route.ab part201)) (Route.bc (Route.ab part296))))
private theorem part321 : Route 9 10 19 23 24 67 0 :=
  (Route.split 9 10 9 10 11 12 12 12 31 36 0 (Route.bc part320) (Route.bc part297))
private theorem part322 : Route 9 19 19 44 45 0 46 :=
  (Route.split 9 19 9 10 21 23 21 24 0 0 46 (Route.bc part319) (Route.bc part321))
private theorem part323 : Route 18 19 19 89 0 0 90 :=
  (Route.ab (Route.bc (Route.split 19 19 9 9 45 44 0 0 44 46 0 (Route.bc (Route.ab part299)) (Route.bc (Route.ab part322)))))
private theorem part324 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part239 part308)
private theorem part325 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part2 part31)
private theorem part326 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part324) (Route.bc (Route.ab part325))))
private theorem part327 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part9 part248)
private theorem part328 : Route 2 2 5 1 2 3 1 :=
  (Route.bc (Route.split 2 5 1 1 1 0 1 1 0 1 3 (Route.bc (Route.ab part326)) (Route.bc (Route.ab part327))))
private theorem part329 : Route 2 4 5 1 5 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 3 2 1 2 (Route.bc part66) (Route.bc (Route.ab part328))))
private theorem part330 : Route 2 4 5 0 6 2 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 3 3 2 2 2 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part66))))
private theorem part331 : Route 4 4 5 1 4 5 7 :=
  (Route.bc (Route.split 4 5 2 2 1 0 2 2 3 4 5 (Route.bc (Route.ab part329)) (Route.bc (Route.ab part330))))
private theorem part332 : Route 4 5 9 3 8 15 3 :=
  (Route.split 4 5 4 5 1 2 4 4 7 8 3 (Route.bc part331) (Route.bc part154))
private theorem part333 : Route 2 5 5 0 6 2 6 :=
  (Route.split 2 5 2 3 0 0 2 4 1 1 6 (Route.bc part73) (Route.bc part166))
private theorem part334 : Route 4 5 5 1 5 4 10 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 0 2 2 4 6 5 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part333)))))
private theorem part335 : Route 2 3 3 1 5 0 1 :=
  (Route.split 2 3 1 2 0 1 2 3 0 0 1 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part310)))
private theorem part336 : Route 3 3 3 1 1 1 5 :=
  (Route.split 3 3 1 2 0 1 0 1 1 0 5 (Route.bc (Route.ab part50)) (Route.bc (Route.ab (Route.bc part335))))
private theorem part337 : Route 3 3 5 1 2 2 5 :=
  (Route.split 3 3 2 3 0 1 1 1 1 1 5 (Route.bc (Route.ab part79)) part336)
private theorem part338 : Route 3 5 5 1 5 2 8 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 2 3 5 2 (Route.bc (Route.ab part171)) (Route.bc part337)))
private theorem part339 : Route 5 5 5 2 4 4 12 :=
  (Route.bc (Route.split 5 5 2 3 1 1 2 2 4 8 4 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part338))))
private theorem part340 : Route 5 5 9 3 8 22 3 :=
  (Route.split 5 5 4 5 1 2 4 4 10 12 3 (Route.bc (Route.ab part334)) (Route.bc part339))
private theorem part341 : Route 5 9 9 6 37 5 6 :=
  (Route.bc (Route.split 5 9 4 5 3 3 15 22 3 3 5 (Route.bc (Route.ab part332)) (Route.bc (Route.ab part340))))
private theorem part342 : Route 2 3 5 0 4 1 4 :=
  (Route.split 2 3 2 3 0 0 2 2 0 1 4 (Route.bc part63) part165)
private theorem part343 : Route 3 4 5 0 5 4 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 1 2 4 4 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part342))))
private theorem part344 : Route 4 5 5 1 6 4 9 :=
  (Route.bc (Route.split 4 5 2 3 1 0 2 4 3 6 4 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part343))))
private theorem part345 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part248)) (Route.bc part62)))
private theorem part346 : Route 2 3 5 0 4 3 3 :=
  (Route.split 2 3 2 3 0 0 2 2 1 2 3 (Route.bc part130) part345)
private theorem part347 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part130)))
private theorem part348 : Route 3 3 5 1 3 3 4 :=
  (Route.split 3 3 2 3 0 1 1 2 2 1 4 (Route.bc (Route.ab part347)) (Route.ab part280))
private theorem part349 : Route 3 5 5 1 6 3 7 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 3 3 4 3 (Route.bc (Route.ab part346)) (Route.bc part348)))
private theorem part350 : Route 5 5 5 2 5 5 11 :=
  (Route.bc (Route.split 5 5 2 3 1 1 2 3 4 7 5 (Route.bc (Route.ab part275)) (Route.bc (Route.ab part349))))
private theorem part351 : Route 5 5 9 3 9 20 4 :=
  (Route.split 5 5 4 5 1 2 4 5 9 11 4 (Route.bc (Route.ab part344)) (Route.bc part350))
private theorem part352 : Route 5 5 5 2 4 5 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 1 2 3 4 7 4 (Route.bc (Route.ab part153)) (Route.bc (Route.ab part282)))))
private theorem part353 : Route 5 5 9 3 9 21 3 :=
  (Route.split 5 5 4 5 1 2 4 5 10 11 3 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part352)))
private theorem part354 : Route 5 9 10 6 41 7 6 :=
  (Route.split 5 9 5 5 3 3 20 21 4 3 6 (Route.bc (Route.ab part351)) (Route.bc (Route.ab part353)))
private theorem part355 : Route 5 9 19 12 78 12 0 :=
  (Route.split 5 9 9 10 6 6 37 41 5 7 0 part341 part354)
private theorem part356 : Route 9 10 19 24 24 66 0 :=
  (Route.bc (Route.split 9 19 5 5 12 12 12 12 0 0 66 (Route.bc (Route.ab part355)) (Route.bc (Route.ab part355))))
private theorem part357 : Route 9 19 19 45 45 0 45 :=
  (Route.split 9 19 9 10 21 24 21 24 0 0 45 (Route.bc part319) (Route.bc part356))
private theorem part358 : Route 4 9 9 4 16 5 15 :=
  (Route.split 4 9 4 5 2 2 7 9 2 3 15 (Route.bc part22) (Route.bc part236))
private theorem part359 : Route 5 9 9 6 14 7 17 :=
  (Route.split 5 9 4 5 3 3 5 9 3 4 17 (Route.bc (Route.ab part122)) (Route.bc part351))
private theorem part360 : Route 9 9 9 10 10 12 32 :=
  (Route.ab (Route.bc (Route.split 9 9 4 5 4 6 5 7 15 17 10 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part359)))))
private theorem part361 : Route 4 5 9 3 7 7 8 :=
  (Route.split 4 5 4 5 1 2 4 3 3 4 8 (Route.bc part313) part268)
private theorem part362 : Route 4 9 10 6 16 15 4 :=
  (Route.split 4 9 5 5 3 3 9 7 7 8 4 (Route.bc part277) (Route.bc part361))
private theorem part363 : Route 9 9 10 12 10 35 10 :=
  (Route.ab (Route.bc (Route.split 9 10 4 5 6 6 15 20 4 6 10 (Route.bc (Route.ab part362)) (Route.bc (Route.ab part285)))))
private theorem part364 : Route 9 9 19 22 20 67 0 :=
  (Route.split 9 9 9 10 10 12 10 10 32 35 0 (Route.bc part360) part363)
private theorem part365 : Route 9 19 19 45 45 0 44 :=
  (Route.split 9 19 9 10 22 23 20 25 0 0 44 (Route.bc part364) (Route.bc part298))
private theorem part366 : Route 18 19 19 90 0 0 89 :=
  (Route.ab (Route.bc (Route.split 19 19 9 9 45 45 0 0 45 44 0 (Route.bc (Route.ab part357)) (Route.bc (Route.ab part365)))))
private theorem part367 : Route 18 19 38 179 0 0 0 :=
  (Route.split 18 19 19 19 89 90 0 0 0 0 0 part323 part366)
theorem route_18_19_38 : Route 18 19 38 179 0 0 0 := part367
private theorem part368 : Route 4 5 9 2 9 8 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 1 1 4 4 4 4 9 (Route.bc (Route.ab part263)) (Route.bc (Route.ab part263)))))
private theorem part369 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part68)))
private theorem part370 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part2) (Route.bc (Route.ab part369)))
private theorem part371 : Route 2 2 2 0 1 1 3 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 3 (Route.bc (Route.ab part370)) (Route.bc (Route.ab (Route.bc part370))))
private theorem part372 : Route 1 2 3 1 1 0 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 0 0 1 0 (Route.bc (Route.ab part308)) (Route.bc part70)))
private theorem part373 : Route 2 2 3 1 1 1 2 :=
  (Route.bc (Route.split 2 3 1 1 0 1 1 0 1 1 1 (Route.bc (Route.ab part248)) (Route.bc (Route.ab part372))))
private theorem part374 : Route 2 2 5 1 2 2 2 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 2 part371 part373)
private theorem part375 : Route 2 5 5 1 5 2 5 :=
  (Route.bc (Route.split 2 5 2 3 1 0 2 3 2 3 2 (Route.bc part374) (Route.bc part171)))
private theorem part376 : Route 2 5 9 2 9 3 4 :=
  (Route.split 2 5 4 5 1 1 4 5 1 2 4 (Route.bc part312) part375)
private theorem part377 : Route 4 5 9 3 8 7 8 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 1 3 4 4 4 8 (Route.bc (Route.ab part376)) (Route.bc (Route.ab part263)))))
private theorem part378 : Route 4 9 10 5 17 16 5 :=
  (Route.split 4 9 5 5 2 3 9 8 8 8 5 (Route.bc part368) (Route.bc part377))
private theorem part379 : Route 9 9 10 11 11 36 11 :=
  (Route.ab (Route.bc (Route.split 9 10 4 5 5 6 16 20 5 6 11 (Route.bc (Route.ab part378)) (Route.bc (Route.ab part285)))))
private theorem part380 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part63)) part46)
private theorem part381 : Route 2 5 5 1 10 1 3 :=
  (Route.bc (Route.split 2 5 2 3 1 0 3 7 1 2 1 (Route.bc (Route.ab part93)) (Route.bc part380)))
private theorem part382 : Route 2 5 9 1 21 5 1 :=
  (Route.split 2 5 4 5 0 1 11 10 2 3 1 (Route.bc part28) (Route.bc part381))
private theorem part383 : Route 3 3 5 1 4 8 0 :=
  (Route.bc (Route.split 3 5 1 2 0 1 2 2 0 0 8 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part54))))
private theorem part384 : Route 3 5 5 2 11 1 3 :=
  (Route.split 3 5 2 3 1 1 3 8 1 0 3 (Route.bc (Route.ab part233)) (Route.bc (Route.ab part383)))
private theorem part385 : Route 3 5 9 3 19 3 2 :=
  (Route.split 3 5 4 5 1 2 8 11 2 1 2 (Route.bc part234) part384)
private theorem part386 : Route 5 5 9 4 8 18 3 :=
  (Route.bc (Route.split 5 9 2 3 1 3 5 3 1 2 18 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part385))))
private theorem part387 : Route 5 9 10 6 41 6 6 :=
  (Route.split 5 9 5 5 4 2 18 23 3 3 6 (Route.bc (Route.ab part386)) (Route.bc (Route.ab part196)))
private theorem part388 : Route 9 10 10 12 12 12 35 :=
  (Route.split 9 10 5 5 6 6 6 6 6 6 35 (Route.bc (Route.ab part387)) (Route.bc (Route.ab part387)))
private theorem part389 : Route 9 10 19 23 23 23 24 :=
  (Route.split 9 10 9 10 11 12 11 12 11 12 24 (Route.bc part379) part388)
private theorem part390 : Route 9 10 20 24 24 24 23 :=
  (Route.split 9 10 10 10 12 12 12 12 12 12 23 part388 part388)
private theorem part391 : Route 9 10 39 47 47 47 0 :=
  (Route.split 9 10 19 20 23 24 23 24 23 24 0 part389 part390)
private theorem part392 : Route 9 20 39 94 94 0 0 :=
  (Route.bc (Route.split 9 39 10 10 47 47 47 47 0 0 0 (Route.bc part391) (Route.bc part391)))
private theorem part393 : Route 18 20 39 188 0 0 0 :=
  (Route.ab (Route.bc (Route.split 20 39 9 9 94 94 0 0 0 0 0 (Route.bc (Route.ab part392)) (Route.bc (Route.ab part392)))))
theorem route_18_20_39 : Route 18 20 39 188 0 0 0 := part393
private theorem part394 : Route 4 5 5 0 5 6 10 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 3 3 5 5 5 (Route.bc (Route.ab part204)) (Route.bc (Route.ab part204)))))
private theorem part395 : Route 5 5 9 2 12 21 3 :=
  (Route.split 5 5 4 5 0 2 6 6 10 11 3 (Route.bc (Route.ab part394)) (Route.bc (Route.ab part290)))
private theorem part396 : Route 5 9 10 6 19 6 17 :=
  (Route.split 5 9 5 5 4 2 7 12 3 3 17 (Route.bc part216) (Route.bc part395))
private theorem part397 : Route 2 3 5 0 5 2 3 :=
  (Route.split 2 3 2 3 0 0 2 3 1 1 3 (Route.bc part130) part151)
private theorem part398 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part68) part68)
private theorem part399 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part398)
private theorem part400 : Route 1 2 3 0 3 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 2 1 0 1 (Route.bc part399) (Route.bc (Route.ab part31))))
private theorem part401 : Route 1 3 3 0 5 1 1 :=
  (Route.split 1 3 1 2 0 0 2 3 0 1 1 (Route.bc (Route.ab part31)) (Route.bc part400))
private theorem part402 : Route 2 3 3 1 4 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 1 0 1 4 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part401)))))
private theorem part403 : Route 3 3 3 1 2 2 4 :=
  (Route.split 3 3 1 2 0 1 1 1 1 1 4 (Route.bc (Route.ab part401)) (Route.bc (Route.ab part402)))
private theorem part404 : Route 3 3 5 1 3 4 4 :=
  (Route.split 3 3 2 3 0 1 1 2 2 2 4 (Route.bc (Route.ab part347)) part403)
private theorem part405 : Route 3 5 5 1 5 4 7 :=
  (Route.bc (Route.split 3 5 2 3 0 1 2 3 3 4 4 (Route.bc (Route.ab part397)) (Route.bc part404)))
private theorem part406 : Route 5 5 5 2 4 6 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 1 2 4 5 7 4 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part405)))))
private theorem part407 : Route 5 5 9 3 10 22 3 :=
  (Route.split 5 5 4 5 1 2 4 6 10 12 3 (Route.bc (Route.ab part334)) (Route.bc (Route.ab part406)))
private theorem part408 : Route 5 9 10 5 20 6 20 :=
  (Route.split 5 9 5 5 3 2 10 10 3 3 20 (Route.bc part407) (Route.bc part196))
private theorem part409 : Route 9 10 10 11 12 14 37 :=
  (Route.bc (Route.split 9 10 5 5 6 5 6 6 17 20 14 (Route.bc (Route.ab part396)) (Route.bc (Route.ab part408))))
private theorem part410 : Route 3 5 5 1 8 2 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 5 3 3 2 (Route.bc (Route.ab part171)) (Route.bc (Route.ab part48))))
private theorem part411 : Route 3 5 9 2 12 12 1 :=
  (Route.split 3 5 4 5 1 1 4 8 6 6 1 (Route.bc part314) (Route.bc part410))
private theorem part412 : Route 3 9 10 4 21 3 10 :=
  (Route.split 3 9 5 5 2 2 9 12 2 1 10 (Route.bc part215) (Route.bc part411))
private theorem part413 : Route 6 9 10 8 17 6 20 :=
  (Route.ab (Route.bc (Route.split 9 10 3 3 4 4 3 3 10 10 17 (Route.bc (Route.ab part412)) (Route.bc (Route.ab part412)))))
private theorem part414 : Route 9 10 11 14 12 37 11 :=
  (Route.split 9 10 5 6 6 8 6 6 17 20 11 (Route.bc (Route.ab part396)) (Route.bc (Route.ab part413)))
private theorem part415 : Route 9 10 21 25 24 74 0 :=
  (Route.split 9 10 10 11 11 14 12 12 37 37 0 (Route.bc part409) part414)
private theorem part416 : Route 3 4 5 1 5 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 2 3 2 3 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part152))))
private theorem part417 : Route 3 5 9 2 10 12 2 :=
  (Route.split 3 5 4 5 1 1 5 5 5 7 2 (Route.bc part416) (Route.bc part282))
private theorem part418 : Route 3 5 9 2 11 12 2 :=
  (Route.split 3 5 4 5 1 1 5 6 5 7 2 (Route.bc part416) (Route.bc part349))
private theorem part419 : Route 3 9 10 4 21 4 10 :=
  (Route.split 3 9 5 5 2 2 10 11 2 2 10 (Route.bc part417) (Route.bc part418))
private theorem part420 : Route 6 9 10 8 17 7 20 :=
  (Route.ab (Route.bc (Route.split 9 10 3 3 4 4 4 3 10 10 17 (Route.bc (Route.ab part419)) (Route.bc (Route.ab part412)))))
private theorem part421 : Route 9 10 11 14 13 37 11 :=
  (Route.split 9 10 5 6 6 8 6 7 17 20 11 (Route.bc (Route.ab part396)) (Route.bc (Route.ab part420)))
private theorem part422 : Route 9 10 21 25 25 74 0 :=
  (Route.split 9 10 10 11 11 14 12 13 37 37 0 (Route.bc part409) part421)
private theorem part423 : Route 9 20 21 50 49 49 0 :=
  (Route.bc (Route.split 9 21 10 10 25 25 24 25 0 0 49 (Route.bc part415) (Route.bc part422)))
private theorem part424 : Route 2 4 10 1 20 4 1 :=
  (Route.split 2 4 5 5 1 0 9 11 2 2 1 part117 part28)
private theorem part425 : Route 4 4 10 2 8 19 2 :=
  (Route.bc (Route.split 4 10 2 2 1 1 4 4 1 1 19 (Route.bc (Route.ab part424)) (Route.bc (Route.ab part424))))
private theorem part426 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 1 0 1 1 1 2 0 (Route.bc (Route.ab part81)) (Route.bc part10))
private theorem part427 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part426)))
private theorem part428 : Route 4 4 6 1 3 6 8 :=
  (Route.split 4 4 2 4 1 0 0 3 2 4 8 (Route.bc (Route.ab part427)) part8)
private theorem part429 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part62) (Route.bc part62))
private theorem part430 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part62) part429)
private theorem part431 : Route 3 4 6 0 12 3 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 2 2 3 (Route.bc (Route.ab part430)) (Route.bc (Route.ab part430))))
private theorem part432 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part151)))
private theorem part433 : Route 3 4 6 1 11 4 2 :=
  (Route.split 3 4 3 3 0 1 5 6 3 1 2 (Route.bc (Route.ab part432)) (Route.bc (Route.ab part175)))
private theorem part434 : Route 4 6 6 1 7 6 11 :=
  (Route.split 4 6 3 3 0 1 3 4 4 2 11 (Route.bc (Route.ab part431)) (Route.bc (Route.ab part433)))
private theorem part435 : Route 4 6 10 2 10 19 5 :=
  (Route.split 4 6 4 6 1 1 3 7 8 11 5 (Route.bc part428) (Route.bc part434))
private theorem part436 : Route 4 10 10 4 18 7 17 :=
  (Route.split 4 10 4 6 2 2 8 10 2 5 17 (Route.bc part425) (Route.bc part435))
private theorem part437 : Route 2 5 10 1 10 5 4 :=
  (Route.split 2 5 5 5 1 0 5 5 2 3 4 part153 part204)
private theorem part438 : Route 2 10 10 2 20 4 8 :=
  (Route.bc (Route.split 2 10 5 5 1 1 10 10 4 4 4 (Route.bc part437) (Route.bc part437)))
private theorem part439 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part151))))
private theorem part440 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part151)) (Route.bc part439))
private theorem part441 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part84)) (Route.bc part440))
private theorem part442 : Route 3 5 10 2 6 14 3 :=
  (Route.split 3 5 5 5 1 1 3 3 7 7 3 (Route.bc part441) (Route.bc part441))
private theorem part443 : Route 3 5 10 1 13 15 2 :=
  (Route.split 3 5 5 5 0 1 5 8 9 6 2 (Route.bc part207) (Route.bc part410))
private theorem part444 : Route 3 10 10 3 19 5 13 :=
  (Route.split 3 10 5 5 2 1 6 13 3 2 13 (Route.bc part442) (Route.bc part443))
private theorem part445 : Route 5 10 10 5 17 9 21 :=
  (Route.ab (Route.bc (Route.split 10 10 2 3 2 3 4 5 8 13 17 (Route.bc (Route.ab part438)) (Route.bc (Route.ab part444)))))
private theorem part446 : Route 9 10 10 9 13 16 38 :=
  (Route.ab (Route.bc (Route.split 10 10 4 5 4 5 7 9 17 21 13 (Route.bc (Route.ab part436)) (Route.bc (Route.ab part445)))))
private theorem part447 : Route 5 5 9 2 9 22 4 :=
  (Route.split 5 5 4 5 2 0 4 5 8 14 4 (Route.bc (Route.ab part154)) (Route.bc part208))
private theorem part448 : Route 5 9 10 6 41 7 5 :=
  (Route.split 5 9 5 5 2 4 22 19 4 3 5 (Route.bc (Route.ab part447)) (Route.bc (Route.ab part216)))
private theorem part449 : Route 2 5 5 1 10 2 2 :=
  (Route.split 2 5 2 3 1 0 2 8 1 1 2 (Route.bc part183) (Route.bc part80))
private theorem part450 : Route 2 5 9 2 19 3 1 :=
  (Route.split 2 5 4 5 1 1 9 10 1 2 1 (Route.bc part117) part449)
private theorem part451 : Route 3 5 9 2 19 6 2 :=
  (Route.split 3 5 4 5 1 1 6 13 4 2 2 (Route.bc part212) part49)
private theorem part452 : Route 5 5 9 4 9 17 3 :=
  (Route.bc (Route.split 5 9 2 3 2 2 3 6 1 2 17 (Route.bc (Route.ab part450)) (Route.bc (Route.ab part451))))
private theorem part453 : Route 5 5 6 2 7 15 2 :=
  (Route.split 5 5 3 3 1 1 3 4 8 7 2 (Route.bc (Route.ab part214)) (Route.bc (Route.ab part441)))
private theorem part454 : Route 5 5 9 3 10 23 1 :=
  (Route.split 5 5 3 6 1 2 3 7 8 15 1 (Route.bc (Route.ab part214)) part453)
private theorem part455 : Route 5 9 10 7 40 4 6 :=
  (Route.split 5 9 5 5 4 3 17 23 3 1 6 (Route.bc (Route.ab part452)) (Route.bc (Route.ab part454)))
private theorem part456 : Route 9 10 10 13 11 11 34 :=
  (Route.split 9 10 5 5 6 7 7 4 5 6 34 (Route.bc (Route.ab part448)) (Route.bc (Route.ab part455)))
private theorem part457 : Route 9 10 20 22 24 27 25 :=
  (Route.split 9 10 10 10 9 13 13 11 16 11 25 part446 part456)
private theorem part458 : Route 2 4 6 0 14 2 2 :=
  (Route.split 2 4 3 3 0 0 7 7 1 1 2 (Route.bc part27) (Route.bc part27))
private theorem part459 : Route 3 4 6 1 13 4 1 :=
  (Route.split 3 4 2 4 0 1 4 9 2 2 1 (Route.bc (Route.ab part429)) (Route.bc part230))
private theorem part460 : Route 4 5 6 1 6 13 3 :=
  (Route.bc (Route.split 4 6 2 3 0 1 2 4 2 1 13 (Route.bc (Route.ab part458)) (Route.bc (Route.ab part459))))
private theorem part461 : Route 3 5 5 1 8 3 5 :=
  (Route.bc (Route.split 3 5 2 3 0 1 4 4 2 3 3 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part104))))
private theorem part462 : Route 5 5 6 2 5 11 7 :=
  (Route.split 5 5 3 3 1 1 3 2 5 6 7 (Route.bc (Route.ab part461)) (Route.bc (Route.ab part410)))
private theorem part463 : Route 5 6 9 3 24 10 4 :=
  (Route.split 5 6 4 5 1 2 13 11 3 7 4 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part462)))
private theorem part464 : Route 5 9 11 5 46 7 8 :=
  (Route.split 5 9 5 6 2 3 22 24 3 4 8 (Route.bc (Route.ab part291)) (Route.bc part463))
private theorem part465 : Route 5 6 9 4 24 7 4 :=
  (Route.bc (Route.split 5 9 3 3 2 2 12 12 2 2 7 (Route.bc (Route.ab part215)) (Route.bc (Route.ab part215))))
private theorem part466 : Route 5 9 11 8 43 7 3 :=
  (Route.split 5 9 5 6 4 4 19 24 3 4 3 (Route.bc (Route.ab part216)) (Route.bc part465))
private theorem part467 : Route 9 10 11 13 14 38 11 :=
  (Route.bc (Route.split 9 11 5 5 5 8 7 7 8 3 38 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part466))))
private theorem part468 : Route 9 11 20 27 26 22 24 :=
  (Route.split 9 11 10 10 14 13 12 14 11 11 24 (Route.bc part414) (Route.bc part467))
private theorem part469 : Route 9 20 21 49 50 49 0 :=
  (Route.split 9 20 10 11 22 27 24 26 25 24 0 (Route.bc part457) (Route.bc part468))
private theorem part470 : Route 18 20 21 99 0 98 0 :=
  (Route.ab (Route.bc (Route.split 20 21 9 9 50 49 49 49 0 0 0 (Route.bc (Route.ab part423)) (Route.bc (Route.ab part469)))))
private theorem part471 : Route 5 5 9 4 8 20 2 :=
  (Route.split 5 5 4 5 2 2 3 5 9 11 2 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part352)))
private theorem part472 : Route 5 5 18 6 17 42 0 :=
  (Route.split 5 5 9 9 4 2 8 9 20 22 0 part471 part447)
private theorem part473 : Route 5 5 9 0 11 25 5 :=
  (Route.split 5 5 4 5 0 0 5 6 11 14 5 (Route.bc (Route.ab part288)) (Route.bc (Route.ab part208)))
private theorem part474 : Route 1 2 5 0 8 1 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 4 4 0 0 1 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part39))))
private theorem part475 : Route 2 2 5 0 2 8 0 :=
  (Route.bc (Route.split 2 5 1 1 0 0 1 1 0 0 8 (Route.bc (Route.ab part474)) (Route.bc (Route.ab part474))))
private theorem part476 : Route 2 4 5 1 11 1 1 :=
  (Route.bc (Route.split 2 5 2 2 1 0 3 8 1 0 1 (Route.bc (Route.ab part93)) (Route.bc (Route.ab part475))))
private theorem part477 : Route 2 5 9 2 21 4 0 :=
  (Route.split 2 5 4 5 1 1 11 10 1 3 0 (Route.bc part476) (Route.bc part381))
private theorem part478 : Route 3 5 9 3 20 6 0 :=
  (Route.split 3 5 4 5 1 2 9 11 3 3 0 (Route.bc part150) (Route.bc part384))
private theorem part479 : Route 5 5 9 5 10 18 0 :=
  (Route.bc (Route.split 5 9 2 3 2 3 4 6 0 0 18 (Route.bc (Route.ab part477)) (Route.bc (Route.ab part478))))
private theorem part480 : Route 5 5 18 5 21 43 0 :=
  (Route.split 5 5 9 9 0 5 11 10 25 18 0 part473 part479)
private theorem part481 : Route 5 10 18 11 38 37 0 :=
  (Route.bc (Route.split 5 18 5 5 6 5 17 21 0 0 37 (Route.bc part472) (Route.bc part480)))
private theorem part482 : Route 10 10 18 22 27 74 0 :=
  (Route.ab (Route.bc (Route.split 10 18 5 5 11 11 37 37 0 0 27 (Route.bc (Route.ab part481)) (Route.bc (Route.ab part481)))))
private theorem part483 : Route 3 4 5 0 8 4 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 4 4 2 2 4 (Route.bc (Route.ab part167)) (Route.bc (Route.ab part167))))
private theorem part484 : Route 3 5 9 1 21 6 3 :=
  (Route.split 3 5 4 5 0 1 8 13 4 2 3 (Route.bc part483) part49)
private theorem part485 : Route 5 5 9 2 11 20 4 :=
  (Route.bc (Route.split 5 9 2 3 1 1 5 6 1 3 20 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part484))))
private theorem part486 : Route 5 9 10 6 19 7 16 :=
  (Route.split 5 9 5 5 4 2 8 11 3 4 16 (Route.bc part386) (Route.bc part485))
private theorem part487 : Route 9 10 11 14 13 36 11 :=
  (Route.split 9 10 5 6 6 8 7 6 16 20 11 (Route.bc (Route.ab part486)) (Route.bc (Route.ab part413)))
private theorem part488 : Route 10 11 18 27 74 22 0 :=
  (Route.split 10 11 9 9 13 14 38 36 11 11 0 (Route.bc (Route.ab part467)) (Route.bc (Route.ab part487)))
private theorem part489 : Route 10 18 21 49 148 0 0 :=
  (Route.split 10 18 10 11 22 27 74 74 0 0 0 (Route.bc (Route.ab part482)) (Route.bc part488))
private theorem part490 : Route 18 20 21 98 0 99 0 :=
  (Route.bc (Route.split 18 21 10 10 49 49 0 0 0 0 99 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part489))))
private theorem part491 : Route 18 21 40 197 0 0 0 :=
  (Route.split 18 21 20 20 99 98 0 0 0 0 0 (Route.bc part470) (Route.bc part490))
theorem route_18_21_40 : Route 18 21 40 197 0 0 0 := part491
private theorem part492 : Route 3 4 4 0 4 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 2 2 3 3 3 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part77))))
private theorem part493 : Route 3 4 9 1 8 13 2 :=
  (Route.split 3 4 4 5 0 1 4 4 6 7 2 (Route.bc part492) part85)
private theorem part494 : Route 3 9 9 3 17 4 11 :=
  (Route.split 3 9 4 5 1 2 8 9 2 2 11 (Route.bc part493) (Route.bc part215))
private theorem part495 : Route 5 9 9 5 15 7 18 :=
  (Route.ab (Route.bc (Route.split 9 9 2 3 2 3 3 4 7 11 15 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part494)))))
private theorem part496 : Route 9 9 9 9 11 12 33 :=
  (Route.ab (Route.bc (Route.split 9 9 4 5 4 5 5 7 15 18 11 (Route.bc (Route.ab part358)) (Route.bc (Route.ab part495)))))
private theorem part497 : Route 9 9 19 21 22 23 21 :=
  (Route.split 9 9 9 10 9 12 12 10 11 12 21 (Route.ab part496) part238)
private theorem part498 : Route 5 9 9 5 15 6 19 :=
  (Route.bc (Route.split 5 9 4 5 2 3 8 7 8 11 6 (Route.bc (Route.ab part368)) (Route.bc part59)))
private theorem part499 : Route 5 9 19 11 32 12 13 :=
  (Route.split 5 9 9 10 5 6 15 17 6 6 13 part498 part296)
private theorem part500 : Route 5 9 19 11 32 14 12 :=
  (Route.split 5 9 9 10 5 6 15 17 7 7 12 part495 part217)
private theorem part501 : Route 9 10 19 22 26 21 25 :=
  (Route.bc (Route.split 9 19 5 5 11 11 12 14 13 12 21 (Route.bc (Route.ab part499)) (Route.bc (Route.ab part500))))
private theorem part502 : Route 9 19 19 43 49 0 46 :=
  (Route.bc (Route.split 9 19 9 10 21 22 23 26 21 25 0 (Route.bc (Route.ab part497)) (Route.bc part501)))
private theorem part503 : Route 9 19 20 46 50 0 43 :=
  (Route.split 9 19 10 10 23 23 25 25 0 0 43 (Route.bc part298) (Route.bc part298))
private theorem part504 : Route 9 19 39 89 99 0 0 :=
  (Route.split 9 19 19 20 43 46 49 50 0 0 0 part502 part503)
private theorem part505 : Route 2 3 5 0 3 5 2 :=
  (Route.split 2 3 2 3 0 0 1 2 2 3 2 (Route.bc part62) (Route.bc part345))
private theorem part506 : Route 2 5 6 0 8 3 5 :=
  (Route.split 2 5 3 3 0 0 5 3 1 2 5 (Route.bc part232) (Route.bc part505))
private theorem part507 : Route 3 5 6 1 7 3 7 :=
  (Route.split 3 5 2 4 0 1 3 4 1 2 7 (Route.bc (Route.ab part80)) (Route.bc part85))
private theorem part508 : Route 5 5 6 1 6 7 12 :=
  (Route.bc (Route.split 5 6 2 3 0 1 3 3 5 7 7 (Route.bc (Route.ab part506)) (Route.bc (Route.ab part507))))
private theorem part509 : Route 5 5 10 2 10 11 11 :=
  (Route.split 5 5 4 6 1 1 4 6 4 7 11 (Route.bc (Route.ab part86)) part508)
private theorem part510 : Route 2 5 10 2 10 4 3 :=
  (Route.split 2 5 5 5 1 1 5 5 2 2 3 part153 part153)
private theorem part511 : Route 3 5 6 2 5 3 6 :=
  (Route.split 3 5 2 4 1 1 1 4 1 2 6 (Route.bc (Route.ab part84)) (Route.bc part85))
private theorem part512 : Route 3 5 10 3 9 5 5 :=
  (Route.split 3 5 4 6 1 2 4 5 2 3 5 (Route.bc part85) part511)
private theorem part513 : Route 5 5 10 5 7 9 8 :=
  (Route.ab (Route.bc (Route.split 5 10 2 3 2 3 4 5 3 5 7 (Route.bc (Route.ab part510)) (Route.bc (Route.ab part512)))))
private theorem part514 : Route 5 10 10 7 20 5 19 :=
  (Route.bc (Route.split 5 10 5 5 2 5 11 9 11 8 5 (Route.bc (Route.ab part509)) (Route.bc (Route.ab part513))))
private theorem part515 : Route 5 10 19 13 36 11 13 :=
  (Route.split 5 10 9 10 6 7 16 20 6 5 13 (Route.bc part285) part514)
private theorem part516 : Route 10 10 19 26 22 23 26 :=
  (Route.bc (Route.split 10 19 5 5 13 13 11 11 13 13 23 (Route.bc (Route.ab part515)) (Route.bc (Route.ab part515))))
private theorem part517 : Route 10 19 19 48 44 0 51 :=
  (Route.bc (Route.split 10 19 9 10 22 26 21 23 25 26 0 (Route.bc (Route.ab part501)) (Route.bc (Route.ab part516))))
private theorem part518 : Route 3 4 5 1 3 3 6 :=
  (Route.bc (Route.split 3 5 2 2 0 1 1 2 4 2 3 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part152))))
private theorem part519 : Route 4 5 5 1 6 3 10 :=
  (Route.bc (Route.split 4 5 2 3 0 1 3 3 4 6 3 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part518))))
private theorem part520 : Route 4 5 10 3 10 6 8 :=
  (Route.split 4 5 5 5 1 2 6 4 3 3 8 part519 part315)
private theorem part521 : Route 3 5 10 2 11 5 6 :=
  (Route.split 3 5 4 6 1 1 4 7 2 3 6 (Route.bc part85) part507)
private theorem part522 : Route 5 6 10 4 10 9 12 :=
  (Route.bc (Route.split 5 10 3 3 2 2 5 5 6 6 9 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part521))))
private theorem part523 : Route 5 10 10 7 16 6 20 :=
  (Route.bc (Route.split 5 10 4 6 3 4 6 10 8 12 6 (Route.bc (Route.ab part520)) (Route.bc part522)))
private theorem part524 : Route 5 10 19 13 33 37 0 :=
  (Route.split 5 10 9 10 6 7 17 16 17 20 0 (Route.bc part217) (Route.bc part523))
private theorem part525 : Route 5 5 10 4 10 22 2 :=
  (Route.split 5 5 5 5 2 2 5 5 11 11 2 (Route.bc (Route.ab part352)) (Route.bc (Route.ab part352)))
private theorem part526 : Route 5 5 19 6 19 44 0 :=
  (Route.split 5 5 9 10 2 4 9 10 22 22 0 part447 part525)
private theorem part527 : Route 5 10 19 12 38 38 0 :=
  (Route.bc (Route.split 5 19 5 5 6 6 19 19 0 0 38 (Route.bc part526) (Route.bc part526)))
private theorem part528 : Route 5 19 20 25 71 0 25 :=
  (Route.split 5 19 10 10 13 12 33 38 0 0 25 (Route.bc part524) (Route.bc part527))
private theorem part529 : Route 5 10 19 13 35 36 0 :=
  (Route.split 5 10 9 10 6 7 19 16 16 20 0 (Route.bc part486) (Route.bc part523))
private theorem part530 : Route 5 19 20 26 70 0 23 :=
  (Route.split 5 19 10 10 13 13 35 35 0 0 23 (Route.bc part529) (Route.bc part529))
private theorem part531 : Route 10 19 20 51 45 0 48 :=
  (Route.ab (Route.bc (Route.split 19 20 5 5 25 26 0 0 25 23 45 (Route.bc (Route.ab part528)) (Route.bc (Route.ab part530)))))
private theorem part532 : Route 10 19 39 99 89 0 0 :=
  (Route.split 10 19 19 20 48 51 44 45 0 0 0 part517 part531)
private theorem part533 : Route 19 19 39 188 0 0 0 :=
  (Route.bc (Route.split 19 39 9 10 89 99 0 0 0 0 0 (Route.bc (Route.ab part504)) (Route.bc (Route.ab part532))))
theorem route_19_19_39 : Route 19 19 39 188 0 0 0 := part533
private theorem part534 : Route 5 5 10 4 8 10 9 :=
  (Route.split 5 5 5 5 2 2 4 4 5 5 9 part352 part352)
private theorem part535 : Route 5 10 10 6 21 6 20 :=
  (Route.bc (Route.split 5 10 5 5 2 4 11 10 11 9 6 (Route.bc (Route.ab part509)) (Route.bc (Route.ab part534))))
private theorem part536 : Route 10 10 10 12 12 15 40 :=
  (Route.bc (Route.split 10 10 5 5 6 6 6 6 20 20 15 (Route.bc (Route.ab part535)) (Route.bc (Route.ab part535))))
private theorem part537 : Route 10 10 19 24 27 75 0 :=
  (Route.split 10 10 9 10 12 12 12 15 35 40 0 (Route.bc (Route.ab part388)) (Route.bc (Route.ab part536)))
private theorem part538 : Route 10 19 20 48 54 0 51 :=
  (Route.split 10 19 10 10 24 24 27 27 0 0 51 (Route.bc part537) (Route.bc part537))
private theorem part539 : Route 10 19 40 99 99 0 0 :=
  (Route.split 10 19 20 20 48 51 54 45 0 0 0 part538 part531)
private theorem part540 : Route 19 20 40 198 0 0 0 :=
  (Route.bc (Route.split 19 40 10 10 99 99 0 0 0 0 0 (Route.bc (Route.ab part539)) (Route.bc (Route.ab part539))))
theorem route_19_20_40 : Route 19 20 40 198 0 0 0 := part540

end RectangularH3.SplitRoute26
