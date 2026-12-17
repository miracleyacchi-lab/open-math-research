import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part2 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part3 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part2)
private theorem part4 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part3) (Route.bc part1))
private theorem part5 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part4)
private theorem part6 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part7 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part5)) (Route.bc part6))
private theorem part8 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part9 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part8) (Route.bc part8)))
private theorem part10 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part8) (Route.bc part9))
private theorem part11 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part10)) (Route.bc (Route.ab (Route.bc part10))))))
private theorem part12 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part11))))
private theorem part13 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part7)) part12)
private theorem part14 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part15 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part14)
private theorem part16 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part15)) (Route.bc part6))
private theorem part17 : Route 2 3 5 0 6 1 3 :=
  (Route.split 2 3 2 3 0 0 3 3 0 1 3 (Route.bc part6) part16)
private theorem part18 : Route 3 4 5 0 2 6 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 1 1 3 3 6 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part19 : Route 3 5 7 1 4 9 5 :=
  (Route.split 3 5 3 4 1 0 2 2 3 6 5 (Route.bc part13) (Route.bc part18))
private theorem part20 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part15))))
private theorem part21 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part20) part16)
private theorem part22 : Route 3 4 5 0 6 3 6 :=
  (Route.bc (Route.split 3 5 2 2 0 0 3 3 3 3 3 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part21))))
private theorem part23 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab (Route.bc part14))))
private theorem part24 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part23) (Route.bc part23))
private theorem part25 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part26 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part25 part1)
private theorem part27 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part26) (Route.bc part26)))
private theorem part28 : Route 2 2 4 0 2 6 0 :=
  (Route.ab (Route.bc (Route.split 2 4 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part27)))))
private theorem part29 : Route 2 4 4 0 10 1 2 :=
  (Route.split 2 4 2 2 0 0 4 6 1 0 2 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part28)))
private theorem part30 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part14 part4)
private theorem part31 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part26)) (Route.bc (Route.ab part26))))
private theorem part32 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part30) (Route.bc part31))
private theorem part33 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part25) (Route.bc part25))
private theorem part34 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part33)) part6)
private theorem part35 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part34)))
private theorem part36 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part35)))))
private theorem part37 : Route 4 4 5 1 1 5 9 :=
  (Route.split 4 4 2 3 0 1 1 0 2 3 9 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part36)))
private theorem part38 : Route 4 5 7 1 4 15 5 :=
  (Route.split 4 5 3 4 0 1 3 1 6 9 5 (Route.bc (Route.ab part22)) (Route.bc part37))
private theorem part39 : Route 5 7 7 2 24 3 10 :=
  (Route.bc (Route.split 5 7 3 4 1 1 9 15 5 5 3 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part38))))
private theorem part40 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 0 1 3 3 1 0 2 part16 part7)
private theorem part41 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part8))))
private theorem part42 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part41))))
private theorem part43 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part42)) part11)
private theorem part44 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part6) part7)
private theorem part45 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part44))))
private theorem part46 : Route 3 5 6 1 4 6 6 :=
  (Route.split 3 5 2 4 0 1 2 2 2 4 6 (Route.bc (Route.ab part43)) (Route.bc part45))
private theorem part47 : Route 3 6 7 2 5 8 5 :=
  (Route.split 3 6 2 5 1 1 1 4 2 6 5 (Route.bc (Route.ab part40)) (Route.bc part46))
private theorem part48 : Route 1 1 2 0 0 0 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 0 1 part0 part0)
private theorem part49 : Route 1 1 3 0 0 0 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 0 1 part0 part48)
private theorem part50 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part51 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part50)
private theorem part52 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part51)
private theorem part53 : Route 1 2 3 0 1 0 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 1 0 (Route.bc part49) (Route.bc (Route.ab part52))))
private theorem part54 : Route 1 3 4 0 4 3 0 :=
  (Route.split 1 3 2 2 0 0 1 3 2 1 0 (Route.bc part53) (Route.bc part15))
private theorem part55 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part14)) part23)
private theorem part56 : Route 2 3 4 0 4 4 1 :=
  (Route.split 2 3 2 2 0 0 2 2 2 2 1 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part55)))
private theorem part57 : Route 3 3 4 0 4 7 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 0 3 4 0 1 4 (Route.bc (Route.ab part54)) (Route.bc (Route.ab part56)))))
private theorem part58 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part26) (Route.bc part27)))
private theorem part59 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part14)))
private theorem part60 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part14)) (Route.ab part59))
private theorem part61 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part55) (Route.bc part60))
private theorem part62 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part61)))))
private theorem part63 : Route 3 4 6 1 6 2 6 :=
  (Route.split 3 4 3 3 0 1 4 2 1 1 6 (Route.bc part57) (Route.bc part62))
private theorem part64 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 1 0 1 1 1 2 0 (Route.bc (Route.ab part59)) (Route.bc part23))
private theorem part65 : Route 2 4 4 1 8 0 2 :=
  (Route.split 2 4 2 2 0 1 5 3 0 0 2 (Route.bc (Route.ab part34)) (Route.bc (Route.ab part64)))
private theorem part66 : Route 1 4 4 0 4 0 3 :=
  (Route.split 1 4 2 2 0 0 2 2 0 0 3 (Route.bc part27) (Route.bc part27))
private theorem part67 : Route 2 4 4 0 4 0 6 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 0 0 3 3 4 (Route.bc (Route.ab part66)) (Route.bc (Route.ab part66)))))
private theorem part68 : Route 2 4 4 0 4 3 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 1 0 0 3 0 0 3 4 (Route.bc (Route.ab (Route.bc part66))) (Route.bc (Route.ab part66)))))
private theorem part69 : Route 4 4 4 0 3 4 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 3 6 3 4 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part68))))
private theorem part70 : Route 4 4 6 1 3 6 8 :=
  (Route.split 4 4 2 4 1 0 0 3 2 4 8 (Route.bc (Route.ab part65)) part69)
private theorem part71 : Route 4 6 7 2 5 14 5 :=
  (Route.split 4 6 3 4 1 1 2 3 6 8 5 (Route.bc (Route.ab part63)) (Route.bc part70))
private theorem part72 : Route 6 7 7 4 22 3 10 :=
  (Route.bc (Route.split 6 7 3 4 2 2 8 14 5 5 3 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part71))))
private theorem part73 : Route 7 7 11 6 6 20 20 :=
  (Route.split 7 7 5 6 2 4 3 3 10 10 20 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part72)))
private theorem part74 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part8)) (Route.bc part41))
private theorem part75 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part74)) (Route.bc (Route.ab (Route.bc part74))))))
private theorem part76 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part75)))
private theorem part77 : Route 3 3 5 0 2 3 6 :=
  (Route.split 3 3 2 3 0 0 1 1 1 2 6 (Route.bc (Route.ab part75)) part76)
private theorem part78 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part20)))
private theorem part79 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part15) (Route.bc part15))
private theorem part80 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part42)) (Route.bc part60))
private theorem part81 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part80))))
private theorem part82 : Route 3 4 5 1 7 1 5 :=
  (Route.split 3 4 2 3 0 1 4 3 0 1 5 (Route.bc (Route.ab part78)) (Route.bc part81))
private theorem part83 : Route 3 5 7 1 10 11 1 :=
  (Route.split 3 5 3 4 0 1 3 7 6 5 1 (Route.bc (Route.ab part77)) (Route.bc part82))
private theorem part84 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part24))))
private theorem part85 : Route 3 4 5 1 4 2 6 :=
  (Route.split 3 4 2 3 0 1 2 2 1 1 6 (Route.bc (Route.ab part84)) (Route.bc part62))
private theorem part86 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part23) (Route.ab (Route.bc part23)))
private theorem part87 : Route 2 4 4 0 6 2 3 :=
  (Route.split 2 4 2 2 0 0 3 3 1 1 3 (Route.bc part86) (Route.bc part86))
private theorem part88 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part20) (Route.bc part6))
private theorem part89 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part61))))
private theorem part90 : Route 4 4 5 1 4 7 5 :=
  (Route.split 4 4 2 3 0 1 2 2 3 4 5 (Route.bc (Route.ab part87)) (Route.bc (Route.ab part89)))
private theorem part91 : Route 4 5 7 2 9 11 3 :=
  (Route.split 4 5 3 4 1 1 2 7 6 5 3 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part90)))
private theorem part92 : Route 5 7 7 3 22 4 8 :=
  (Route.split 5 7 3 4 1 2 11 11 1 3 8 (Route.bc (Route.ab part83)) (Route.bc (Route.ab part91)))
private theorem part93 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part16))))
private theorem part94 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part2 part50)
private theorem part95 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part94)
private theorem part96 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part95) (Route.bc part8)))
private theorem part97 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part8) (Route.bc part96))
private theorem part98 : Route 2 3 3 1 2 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 1 2 2 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part10)))))
private theorem part99 : Route 3 3 4 1 1 6 2 :=
  (Route.split 3 3 2 2 1 0 0 1 3 3 2 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part16)))
private theorem part100 : Route 3 3 7 1 2 11 2 :=
  (Route.split 3 3 3 4 0 1 1 1 5 6 2 (Route.bc part93) part99)
private theorem part101 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part25)
private theorem part102 : Route 1 1 7 0 1 6 0 :=
  (Route.split 1 1 3 4 0 0 0 1 3 3 0 part101 part26)
private theorem part103 : Route 1 2 7 0 2 6 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 1 1 0 0 6 (Route.bc part102) (Route.bc part102)))
private theorem part104 : Route 1 3 7 0 3 6 0 :=
  (Route.bc (Route.split 1 7 1 2 0 0 1 2 0 0 6 (Route.bc part102) (Route.bc part103)))
private theorem part105 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part9) (Route.bc part9))
private theorem part106 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part15)) (Route.bc (Route.ab part5))))
private theorem part107 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 1 0 0 3 1 0 2 (Route.bc part106) (Route.bc part6))
private theorem part108 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part107))))
private theorem part109 : Route 3 3 7 1 2 6 4 :=
  (Route.split 3 3 3 4 0 1 1 1 3 3 4 part93 part108)
private theorem part110 : Route 3 4 7 1 12 2 4 :=
  (Route.bc (Route.split 3 7 1 3 0 1 6 6 0 4 2 (Route.bc (Route.ab part104)) (Route.bc (Route.ab part109))))
private theorem part111 : Route 3 7 7 2 23 1 6 :=
  (Route.bc (Route.split 3 7 3 4 1 1 11 12 2 4 1 (Route.bc (Route.ab part100)) (Route.bc part110)))
private theorem part112 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part52) (Route.bc (Route.ab part8))))
private theorem part113 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part112)) (Route.bc part60)))
private theorem part114 : Route 3 3 4 1 2 5 2 :=
  (Route.split 3 3 2 2 1 0 1 1 2 3 2 (Route.bc (Route.ab part113)) (Route.bc (Route.ab part16)))
private theorem part115 : Route 3 3 7 1 3 10 2 :=
  (Route.split 3 3 3 4 0 1 1 2 5 5 2 (Route.bc part93) part114)
private theorem part116 : Route 3 4 4 0 8 2 4 :=
  (Route.split 3 4 2 2 0 0 4 4 1 1 4 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part56)))
private theorem part117 : Route 3 4 7 1 13 3 3 :=
  (Route.split 3 4 3 4 1 0 5 8 1 2 3 (Route.bc (Route.ab part81)) part116)
private theorem part118 : Route 3 7 7 2 23 2 5 :=
  (Route.bc (Route.split 3 7 3 4 1 1 10 13 2 3 2 (Route.bc (Route.ab part115)) (Route.bc part117)))
private theorem part119 : Route 6 7 7 4 21 3 11 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 2 2 1 2 6 5 21 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part118)))))
private theorem part120 : Route 7 7 11 7 7 19 18 :=
  (Route.split 7 7 5 6 3 4 4 3 8 11 18 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part119)))
private theorem part121 : Route 7 11 14 13 13 38 13 :=
  (Route.split 7 11 7 7 6 7 6 7 20 18 13 (Route.bc part73) (Route.bc part120))
private theorem part122 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))
private theorem part123 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part80)) (Route.bc part122))
private theorem part124 : Route 2 3 6 0 6 2 3 :=
  (Route.split 2 3 3 3 0 0 3 3 1 1 3 part16 part16)
private theorem part125 : Route 3 4 6 0 4 6 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 2 2 3 3 6 (Route.bc (Route.ab part124)) (Route.bc (Route.ab part124))))
private theorem part126 : Route 3 4 11 1 7 10 5 :=
  (Route.split 3 4 5 6 1 0 3 4 4 6 5 part123 part125)
private theorem part127 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part59 part55)
private theorem part128 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part55 part55)
private theorem part129 : Route 2 2 11 1 3 7 1 :=
  (Route.split 2 2 5 6 1 0 1 2 3 4 1 part127 part128)
private theorem part130 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part23 part55)
private theorem part131 : Route 2 2 11 0 4 7 2 :=
  (Route.split 2 2 5 6 0 0 2 2 3 4 2 part130 part128)
private theorem part132 : Route 2 4 11 1 14 3 3 :=
  (Route.bc (Route.split 2 11 2 2 1 0 7 7 1 2 3 (Route.bc (Route.ab part129)) (Route.bc (Route.ab part131))))
private theorem part133 : Route 4 4 11 2 6 13 6 :=
  (Route.bc (Route.split 4 11 2 2 1 1 3 3 3 3 13 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part132))))
private theorem part134 : Route 4 7 11 3 23 5 11 :=
  (Route.bc (Route.split 4 11 3 4 1 2 10 13 5 6 5 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part133))))
private theorem part135 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part58)))))
private theorem part136 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part135)) (Route.bc (Route.ab part61)))
private theorem part137 : Route 4 4 5 1 2 4 9 :=
  (Route.split 4 4 2 3 0 1 1 1 2 2 9 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part136)))
private theorem part138 : Route 4 5 7 2 10 13 1 :=
  (Route.split 4 5 3 4 1 1 6 4 4 9 1 (Route.bc (Route.ab part45)) (Route.bc (Route.ab part137)))
private theorem part139 : Route 1 2 2 1 2 0 0 :=
  (Route.split 1 2 1 1 1 0 1 1 0 0 0 (Route.bc (Route.ab part94)) (Route.bc part1))
private theorem part140 : Route 1 2 4 1 4 0 0 :=
  (Route.split 1 2 2 2 0 1 2 2 0 0 0 part14 part139)
private theorem part141 : Route 2 3 4 1 3 4 0 :=
  (Route.bc (Route.split 2 4 1 2 1 0 0 3 0 0 4 (Route.bc (Route.ab part140)) (Route.bc part34)))
private theorem part142 : Route 3 4 4 1 8 1 3 :=
  (Route.split 3 4 2 2 0 1 4 4 1 0 3 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part141)))
private theorem part143 : Route 3 4 7 1 14 6 1 :=
  (Route.split 3 4 3 4 0 1 6 8 3 3 1 (Route.bc (Route.ab part122)) (Route.bc part142))
private theorem part144 : Route 4 6 7 2 12 13 2 :=
  (Route.bc (Route.split 4 7 3 3 1 1 6 6 1 1 13 (Route.bc (Route.ab part143)) (Route.bc (Route.ab part143))))
private theorem part145 : Route 4 7 11 4 22 3 11 :=
  (Route.split 4 7 5 6 2 2 10 12 1 2 11 (Route.bc part138) (Route.bc part144))
private theorem part146 : Route 7 8 11 7 8 19 22 :=
  (Route.bc (Route.split 7 11 4 4 3 4 5 3 11 11 19 (Route.bc (Route.ab part134)) (Route.bc (Route.ab part145))))
private theorem part147 : Route 7 11 15 13 14 42 13 :=
  (Route.split 7 11 7 8 6 7 6 8 20 22 13 (Route.bc part73) (Route.bc part146))
private theorem part148 : Route 7 11 29 26 27 80 0 :=
  (Route.split 7 11 14 15 13 13 13 14 38 42 0 part121 part147)
private theorem part149 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part74)) (Route.bc (Route.ab part74)))))
private theorem part150 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part55) (Route.bc (Route.ab part42)))
private theorem part151 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part149 part150)
private theorem part152 : Route 3 3 7 0 3 11 3 :=
  (Route.split 3 3 3 4 0 0 1 2 5 6 3 (Route.bc part93) part122)
private theorem part153 : Route 3 5 7 0 5 11 5 :=
  (Route.bc (Route.split 3 7 2 3 0 0 2 3 2 3 11 (Route.bc (Route.ab part151)) (Route.bc part152)))
private theorem part154 : Route 1 1 3 0 2 2 0 :=
  (Route.split 1 1 1 2 0 0 1 1 1 1 0 (Route.bc (Route.ab part50)) part1)
private theorem part155 : Route 1 2 3 0 3 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 1 0 0 2 (Route.bc part154) (Route.bc part8)))
private theorem part156 : Route 1 3 3 0 4 0 2 :=
  (Route.split 1 3 1 2 0 0 1 3 0 0 2 (Route.bc part8) (Route.bc part155))
private theorem part157 : Route 3 3 3 1 0 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 0 2 2 3 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part7))))
private theorem part158 : Route 3 3 6 1 1 6 4 :=
  (Route.split 3 3 3 3 0 1 1 0 3 3 4 part93 part157)
private theorem part159 : Route 3 4 6 2 2 5 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 1 1 2 2 5 (Route.bc (Route.ab part40)) (Route.bc (Route.ab part40))))
private theorem part160 : Route 3 6 7 3 3 8 4 :=
  (Route.split 3 6 3 4 1 2 1 2 4 4 4 (Route.bc part158) (Route.bc part159))
private theorem part161 : Route 3 7 11 3 8 9 8 :=
  (Route.split 3 7 5 6 0 3 5 3 5 4 8 (Route.bc part153) (Route.bc part160))
private theorem part162 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part55) part11)
private theorem part163 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part106) part16)
private theorem part164 : Route 3 4 5 1 6 3 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 4 2 2 2 3 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part163))))
private theorem part165 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part36)))
private theorem part166 : Route 4 5 7 2 3 13 5 :=
  (Route.split 4 5 3 4 1 1 3 0 4 9 5 (Route.bc (Route.ab part164)) (Route.bc part165))
private theorem part167 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part101) (Route.bc part101)))
private theorem part168 : Route 1 3 3 0 0 0 3 :=
  (Route.split 1 3 1 2 0 0 0 0 0 0 3 (Route.bc part101) (Route.bc part167))
private theorem part169 : Route 2 3 3 0 0 3 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 3 3 0 0 (Route.bc (Route.ab part168)) (Route.bc (Route.ab (Route.bc part168))))))
private theorem part170 : Route 2 3 6 0 3 4 3 :=
  (Route.split 2 3 3 3 0 0 0 3 3 1 3 part169 part16)
private theorem part171 : Route 3 4 6 0 8 3 6 :=
  (Route.bc (Route.split 3 6 2 2 0 0 4 4 3 3 3 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part170))))
private theorem part172 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part23 part59)
private theorem part173 : Route 2 4 4 1 8 1 1 :=
  (Route.split 2 4 2 2 0 1 6 2 0 1 1 (Route.bc (Route.ab part28)) (Route.bc (Route.ab part172)))
private theorem part174 : Route 2 4 4 0 6 0 5 :=
  (Route.split 2 4 2 2 0 0 3 3 0 0 5 (Route.bc part34) (Route.bc part34))
private theorem part175 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14)))
private theorem part176 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part175 part23)
private theorem part177 : Route 2 4 4 0 6 1 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 3 3 2 2 1 (Route.bc (Route.ab part176)) (Route.bc (Route.ab part176))))
private theorem part178 : Route 4 4 4 0 1 6 9 :=
  (Route.bc (Route.split 4 4 2 2 0 0 0 1 5 4 6 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part177))))
private theorem part179 : Route 4 4 6 1 2 7 8 :=
  (Route.split 4 4 2 4 1 0 1 1 1 6 8 (Route.bc (Route.ab part173)) part178)
private theorem part180 : Route 4 6 7 1 5 14 7 :=
  (Route.split 4 6 3 4 0 1 3 2 6 8 7 (Route.bc (Route.ab part171)) (Route.bc part179))
private theorem part181 : Route 4 7 11 3 8 12 12 :=
  (Route.split 4 7 5 6 2 1 3 5 5 7 12 (Route.bc part166) (Route.bc part180))
private theorem part182 : Route 7 7 11 6 5 21 20 :=
  (Route.ab (Route.bc (Route.split 7 11 3 4 3 3 9 12 8 12 5 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part181)))))
private theorem part183 : Route 2 3 7 0 10 5 1 :=
  (Route.split 2 3 3 4 0 0 3 7 3 2 1 (Route.bc part16) part84)
private theorem part184 : Route 3 3 7 1 6 9 1 :=
  (Route.split 3 3 3 4 0 1 3 3 4 5 1 (Route.bc (Route.ab part12)) part81)
private theorem part185 : Route 3 5 7 1 11 9 2 :=
  (Route.bc (Route.split 3 7 2 3 0 1 5 6 1 1 9 (Route.bc (Route.ab part183)) (Route.bc part184)))
private theorem part186 : Route 5 7 7 3 22 3 9 :=
  (Route.split 5 7 3 4 1 2 9 13 2 1 9 (Route.bc (Route.ab part185)) (Route.bc (Route.ab part138)))
private theorem part187 : Route 7 7 11 7 6 20 18 :=
  (Route.split 7 7 5 6 3 4 3 3 9 11 18 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part119)))
private theorem part188 : Route 7 11 14 13 11 38 14 :=
  (Route.split 7 11 7 7 6 7 5 6 20 18 14 (Route.bc part182) (Route.bc part187))
private theorem part189 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part51))
private theorem part190 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part189)) (Route.bc part23))
private theorem part191 : Route 2 3 5 0 5 2 3 :=
  (Route.split 2 3 2 3 0 0 2 3 1 1 3 (Route.bc part190) part16)
private theorem part192 : Route 2 4 5 1 6 1 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 3 3 2 1 1 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part127))))
private theorem part193 : Route 2 5 7 1 11 6 1 :=
  (Route.split 2 5 3 4 0 1 5 6 3 3 1 (Route.bc part191) (Route.bc part192))
private theorem part194 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part55 part106)
private theorem part195 : Route 2 4 6 1 8 1 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 4 2 1 1 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part194))))
private theorem part196 : Route 2 6 7 1 14 6 1 :=
  (Route.split 2 6 3 4 0 1 6 8 3 3 1 (Route.bc part124) (Route.bc part195))
private theorem part197 : Route 2 7 11 2 25 2 5 :=
  (Route.split 2 7 5 6 1 1 11 14 1 1 5 (Route.bc part193) (Route.bc part196))
private theorem part198 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part96)))))
private theorem part199 : Route 1 2 3 0 4 0 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 3 1 0 1 0 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part52))))
private theorem part200 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part199))))
private theorem part201 : Route 2 3 3 0 2 1 4 :=
  (Route.split 2 3 1 2 0 0 1 1 0 1 4 (Route.bc (Route.ab part41)) (Route.bc part200))
private theorem part202 : Route 2 3 5 1 3 1 3 :=
  (Route.split 2 3 2 3 1 0 1 2 0 1 3 (Route.bc part198) part201)
private theorem part203 : Route 2 4 5 0 6 2 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 3 3 2 2 2 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part130))))
private theorem part204 : Route 2 5 7 1 9 7 1 :=
  (Route.split 2 5 3 4 1 0 3 6 3 4 1 (Route.bc part202) (Route.bc part203))
private theorem part205 : Route 1 1 3 0 0 2 1 :=
  (Route.split 1 1 1 2 0 0 0 0 1 1 1 part50 part51)
private theorem part206 : Route 1 2 3 0 1 2 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 1 1 0 2 (Route.bc part205) (Route.bc part8)))
private theorem part207 : Route 1 2 6 0 2 4 1 :=
  (Route.split 1 2 3 3 0 0 1 1 2 2 1 part206 part206)
private theorem part208 : Route 1 2 3 0 0 1 2 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 1 1 1 (Route.bc part52) (Route.bc part52)))
private theorem part209 : Route 1 1 3 1 1 1 0 :=
  (Route.split 1 1 1 2 0 1 0 1 1 0 0 part50 (Route.ab part94))
private theorem part210 : Route 1 2 3 1 1 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 1 0 1 1 0 1 (Route.bc part205) (Route.bc part209)))
private theorem part211 : Route 1 2 6 1 1 2 1 :=
  (Route.split 1 2 3 3 0 1 0 1 1 1 1 part208 part210)
private theorem part212 : Route 2 2 6 1 1 6 2 :=
  (Route.ab (Route.bc (Route.split 2 6 1 1 0 1 4 2 1 1 1 (Route.bc (Route.ab part207)) (Route.bc (Route.ab part211)))))
private theorem part213 : Route 2 4 6 1 10 1 4 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 6 2 2 1 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part212))))
private theorem part214 : Route 2 6 7 1 16 7 1 :=
  (Route.split 2 6 3 4 0 1 6 10 3 4 1 (Route.bc part124) (Route.bc part213))
private theorem part215 : Route 2 7 11 2 25 2 6 :=
  (Route.split 2 7 5 6 1 1 9 16 1 1 6 (Route.bc part204) (Route.bc part214))
private theorem part216 : Route 4 7 11 4 23 4 11 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 2 2 2 2 5 6 23 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part215)))))
private theorem part217 : Route 2 3 11 0 12 3 3 :=
  (Route.split 2 3 5 6 0 0 6 6 1 2 3 part17 part124)
private theorem part218 : Route 2 3 4 0 3 5 1 :=
  (Route.split 2 3 1 3 0 0 0 3 2 3 1 (Route.bc (Route.ab part53)) (Route.bc part16))
private theorem part219 : Route 2 4 5 0 6 1 5 :=
  (Route.split 2 4 2 3 0 0 3 3 0 1 5 (Route.bc part34) (Route.bc part218))
private theorem part220 : Route 1 1 2 0 1 1 1 :=
  (Route.split 1 1 1 1 0 0 1 0 0 1 1 (Route.ab part50) part50)
private theorem part221 : Route 1 1 3 0 1 1 1 :=
  (Route.split 1 1 1 2 0 0 0 1 0 1 1 part0 part220)
private theorem part222 : Route 1 2 3 1 2 0 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 1 0 1 0 (Route.bc (Route.ab part95)) (Route.bc part221)))
private theorem part223 : Route 2 2 3 1 0 2 2 :=
  (Route.bc (Route.split 2 3 1 1 1 0 0 0 1 1 2 (Route.bc (Route.ab part222)) (Route.bc (Route.ab part15))))
private theorem part224 : Route 2 2 3 0 1 2 3 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 0 2 2 1 1 (Route.bc (Route.ab part53)) (Route.bc (Route.ab part206)))))
private theorem part225 : Route 2 2 6 1 1 4 2 :=
  (Route.split 2 2 3 3 1 0 0 1 2 2 2 part223 part224)
private theorem part226 : Route 2 4 6 1 8 1 4 :=
  (Route.bc (Route.split 2 6 2 2 1 0 4 4 2 2 1 (Route.bc (Route.ab part225)) (Route.bc (Route.ab part128))))
private theorem part227 : Route 2 4 11 1 14 2 4 :=
  (Route.split 2 4 5 6 0 1 6 8 1 1 4 part219 part226)
private theorem part228 : Route 2 7 11 1 26 2 7 :=
  (Route.bc (Route.split 2 11 3 4 0 1 12 14 3 4 2 (Route.bc part217) (Route.bc part227)))
private theorem part229 : Route 4 7 11 3 24 4 12 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 2 1 2 2 5 7 24 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part228)))))
private theorem part230 : Route 7 8 11 7 8 20 23 :=
  (Route.bc (Route.split 7 11 4 4 4 3 4 4 11 12 20 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part229))))
private theorem part231 : Route 7 11 15 14 14 41 13 :=
  (Route.split 7 11 7 8 7 7 6 8 18 23 13 (Route.bc part187) (Route.bc part230))
private theorem part232 : Route 7 11 29 27 25 79 0 :=
  (Route.split 7 11 14 15 13 14 11 14 38 41 0 part188 part231)
private theorem part233 : Route 7 22 29 53 52 53 0 :=
  (Route.bc (Route.split 7 29 11 11 26 27 27 25 0 0 53 (Route.bc part148) (Route.bc part232)))
private theorem part234 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part190)))
private theorem part235 : Route 3 3 5 0 2 5 5 :=
  (Route.split 3 3 2 3 0 0 1 1 2 3 5 (Route.bc (Route.ab part234)) part93)
private theorem part236 : Route 3 5 7 1 5 10 4 :=
  (Route.split 3 5 3 4 0 1 2 3 5 5 4 (Route.bc part235) (Route.bc part123))
private theorem part237 : Route 1 2 5 0 4 1 1 :=
  (Route.split 1 2 2 3 0 0 2 2 0 1 1 part14 part112)
private theorem part238 : Route 2 3 5 1 2 3 2 :=
  (Route.bc (Route.split 2 5 1 2 0 1 1 1 1 1 3 (Route.bc (Route.ab part237)) (Route.bc part127)))
private theorem part239 : Route 3 4 5 1 6 2 5 :=
  (Route.bc (Route.split 3 5 2 2 1 0 3 3 2 3 2 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part21))))
private theorem part240 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part50)))
private theorem part241 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part240)))
private theorem part242 : Route 1 2 4 0 5 0 1 :=
  (Route.split 1 2 2 2 0 0 3 2 0 0 1 part241 part14)
private theorem part243 : Route 2 2 4 0 0 5 2 :=
  (Route.bc (Route.split 2 4 1 1 0 0 0 0 1 1 5 (Route.bc (Route.ab part242)) (Route.bc (Route.ab part242))))
private theorem part244 : Route 2 4 5 0 3 3 5 :=
  (Route.split 2 4 2 3 0 0 0 3 2 1 5 (Route.bc part243) (Route.bc part218))
private theorem part245 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part175 part55)
private theorem part246 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part245) (Route.bc part127)))
private theorem part247 : Route 4 4 5 1 2 6 8 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 3 3 5 3 2 (Route.bc (Route.ab part244)) (Route.bc (Route.ab part246)))))
private theorem part248 : Route 4 5 7 2 4 13 5 :=
  (Route.split 4 5 3 4 1 1 2 2 5 8 5 (Route.bc (Route.ab part239)) (Route.bc part247))
private theorem part249 : Route 5 7 7 3 23 3 9 :=
  (Route.bc (Route.split 5 7 3 4 1 2 10 13 4 5 3 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part248))))
private theorem part250 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part93 part93)
private theorem part251 : Route 2 3 3 0 1 2 4 :=
  (Route.split 2 3 1 2 0 0 0 1 1 1 4 (Route.bc (Route.ab part199)) (Route.bc part200))
private theorem part252 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part15)) (Route.bc part106))
private theorem part253 : Route 3 3 4 1 4 6 0 :=
  (Route.split 3 3 2 2 0 1 2 2 4 2 0 (Route.bc (Route.ab part251)) (Route.bc (Route.ab part252)))
private theorem part254 : Route 3 4 6 1 8 1 6 :=
  (Route.split 3 4 3 3 0 1 4 4 1 0 6 (Route.bc part57) (Route.bc part253))
private theorem part255 : Route 3 6 7 1 14 11 1 :=
  (Route.split 3 6 3 4 0 1 6 8 5 6 1 (Route.bc (Route.ab part250)) (Route.bc part254))
private theorem part256 : Route 4 6 7 2 13 12 2 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 6 6 1 1 13 (Route.bc (Route.ab part196)) (Route.bc (Route.ab part196)))))
private theorem part257 : Route 6 7 7 3 23 3 12 :=
  (Route.split 6 7 3 4 1 2 11 12 1 2 12 (Route.bc (Route.ab part255)) (Route.bc (Route.ab part256)))
private theorem part258 : Route 7 7 11 6 6 21 20 :=
  (Route.split 7 7 5 6 3 3 3 3 9 12 20 (Route.bc (Route.ab part249)) (Route.bc (Route.ab part257)))
private theorem part259 : Route 7 11 14 13 12 38 14 :=
  (Route.split 7 11 7 7 7 6 6 6 18 20 14 (Route.bc part187) (Route.bc part258))
private theorem part260 : Route 7 11 29 27 26 79 0 :=
  (Route.split 7 11 14 15 13 14 12 14 38 41 0 part259 part231)
private theorem part261 : Route 7 22 29 53 53 53 0 :=
  (Route.bc (Route.split 7 29 11 11 26 27 27 26 0 0 53 (Route.bc part148) (Route.bc part260)))
private theorem part262 : Route 7 29 44 106 105 0 0 :=
  (Route.split 7 29 22 22 53 53 52 53 0 0 0 (Route.bc part233) (Route.bc part261))
private theorem part263 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part16)))
private theorem part264 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part6) (Route.bc part6))
private theorem part265 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part264)) (Route.bc (Route.ab part80)))
private theorem part266 : Route 3 4 7 1 4 8 4 :=
  (Route.split 3 4 3 4 0 1 3 1 3 5 4 (Route.bc part263) (Route.bc part265))
private theorem part267 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part41) (Route.bc part5))
private theorem part268 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part267)) (Route.bc (Route.ab part267)))))
private theorem part269 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part84)) (Route.bc (Route.ab part268)))
private theorem part270 : Route 4 4 4 0 2 4 10 :=
  (Route.split 4 4 2 2 0 0 1 1 2 2 10 (Route.bc (Route.ab part29)) (Route.bc (Route.ab part29)))
private theorem part271 : Route 4 4 7 2 3 15 2 :=
  (Route.split 4 4 3 4 2 0 1 2 5 10 2 (Route.bc (Route.ab part269)) (Route.bc part270))
private theorem part272 : Route 4 7 7 3 23 2 6 :=
  (Route.bc (Route.split 4 7 3 4 1 2 8 15 4 2 2 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part271))))
private theorem part273 : Route 7 7 9 5 5 16 21 :=
  (Route.split 7 7 4 5 3 2 2 3 6 10 21 (Route.bc (Route.ab part272)) (Route.bc (Route.ab part39)))
private theorem part274 : Route 3 3 7 0 4 10 3 :=
  (Route.split 3 3 3 4 0 0 2 2 4 6 3 (Route.bc part12) part122)
private theorem part275 : Route 3 7 8 1 8 8 9 :=
  (Route.split 3 7 3 5 0 1 4 4 3 5 9 (Route.bc part274) (Route.bc part19))
private theorem part276 : Route 3 7 13 2 12 13 8 :=
  (Route.split 3 7 5 8 1 1 4 8 5 8 8 (Route.bc part19) part275)
private theorem part277 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part16 part252)
private theorem part278 : Route 3 4 6 2 6 2 4 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 3 2 2 2 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part277))))
private theorem part279 : Route 4 4 4 0 1 5 10 :=
  (Route.split 4 4 2 2 0 0 0 1 3 2 10 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part29)))
private theorem part280 : Route 4 4 6 0 1 8 10 :=
  (Route.split 4 4 2 4 0 0 0 1 3 5 10 (Route.bc (Route.ab part35)) part279)
private theorem part281 : Route 4 6 7 2 3 14 6 :=
  (Route.split 4 6 3 4 2 0 2 1 4 10 6 (Route.bc (Route.ab part278)) (Route.bc part280))
private theorem part282 : Route 3 4 7 2 14 1 2 :=
  (Route.split 3 4 3 4 1 1 5 9 1 0 2 (Route.bc (Route.ab part81)) part36)
private theorem part283 : Route 2 4 7 1 15 2 1 :=
  (Route.split 2 4 3 4 0 1 7 8 1 1 1 (Route.bc part84) part173)
private theorem part284 : Route 4 4 7 2 4 14 2 :=
  (Route.bc (Route.split 4 7 2 2 1 1 2 2 1 1 14 (Route.bc (Route.ab part283)) (Route.bc (Route.ab part283))))
private theorem part285 : Route 4 7 7 4 5 4 12 :=
  (Route.split 4 7 3 4 2 2 1 4 2 2 12 (Route.bc (Route.ab part282)) (Route.bc part284))
private theorem part286 : Route 4 7 13 6 8 10 10 :=
  (Route.split 4 7 6 7 2 4 3 5 6 4 10 (Route.bc part281) part285)
private theorem part287 : Route 7 7 13 8 6 23 18 :=
  (Route.ab (Route.bc (Route.split 7 13 3 4 2 6 13 10 8 10 6 (Route.bc (Route.ab part276)) (Route.bc (Route.ab part286)))))
private theorem part288 : Route 7 7 22 13 11 39 13 :=
  (Route.split 7 7 9 13 5 8 5 6 16 23 13 part273 part287)
private theorem part289 : Route 3 3 4 0 1 3 6 :=
  (Route.split 3 3 2 2 0 0 0 1 2 1 6 (Route.bc (Route.ab part149)) (Route.bc (Route.ab part75)))
private theorem part290 : Route 1 2 4 0 4 0 1 :=
  (Route.split 1 2 2 2 0 0 2 2 0 0 1 part14 part14)
private theorem part291 : Route 1 4 4 0 8 0 2 :=
  (Route.bc (Route.split 1 4 2 2 0 0 4 4 1 1 0 (Route.bc part290) (Route.bc part290)))
private theorem part292 : Route 2 4 4 0 8 1 3 :=
  (Route.split 2 4 2 2 0 0 3 5 1 0 3 (Route.bc part86) (Route.bc (Route.ab part34)))
private theorem part293 : Route 3 4 4 0 8 1 5 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 0 0 0 1 2 3 8 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part292)))))
private theorem part294 : Route 3 4 7 0 11 11 1 :=
  (Route.split 3 4 3 4 0 0 3 8 6 5 1 (Route.bc (Route.ab part289)) (Route.bc part293))
private theorem part295 : Route 3 5 7 2 9 9 1 :=
  (Route.split 3 5 3 4 1 1 5 4 3 6 1 (Route.bc (Route.ab part13)) (Route.bc part85))
private theorem part296 : Route 3 7 9 2 20 2 9 :=
  (Route.split 3 7 4 5 0 2 11 9 1 1 9 (Route.bc part294) (Route.bc part295))
private theorem part297 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part105)) (Route.bc (Route.ab part105)))))
private theorem part298 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part107)) (Route.bc (Route.ab part297))))
private theorem part299 : Route 4 4 4 0 2 6 8 :=
  (Route.split 4 4 2 2 0 0 1 1 3 3 8 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part292)))
private theorem part300 : Route 4 4 7 1 9 14 1 :=
  (Route.split 4 4 3 4 1 0 3 6 6 8 1 (Route.bc (Route.ab part298)) (Route.bc (Route.ab part299)))
private theorem part301 : Route 4 7 9 3 19 2 12 :=
  (Route.split 4 7 4 5 1 2 9 10 1 1 12 (Route.bc part300) (Route.bc part138))
private theorem part302 : Route 7 7 9 5 4 17 21 :=
  (Route.bc (Route.split 7 9 3 4 2 3 2 2 9 12 17 (Route.bc (Route.ab part296)) (Route.bc (Route.ab part301))))
private theorem part303 : Route 7 7 22 13 10 40 13 :=
  (Route.split 7 7 9 13 5 8 4 6 17 23 13 part302 part287)
private theorem part304 : Route 7 7 44 26 21 79 0 :=
  (Route.split 7 7 22 22 13 13 11 10 39 40 0 part288 part303)
private theorem part305 : Route 7 7 10 6 8 16 19 :=
  (Route.split 7 7 5 5 3 3 4 4 8 8 19 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part92)))
private theorem part306 : Route 5 7 7 3 22 2 10 :=
  (Route.bc (Route.split 5 7 3 4 1 2 9 13 5 5 2 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part166))))
private theorem part307 : Route 7 7 10 6 5 19 19 :=
  (Route.split 7 7 5 5 3 3 3 2 9 10 19 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part306)))
private theorem part308 : Route 7 7 20 12 13 35 13 :=
  (Route.split 7 7 10 10 6 6 8 5 16 19 13 part305 part307)
private theorem part309 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part150)))
private theorem part310 : Route 3 4 7 1 5 9 3 :=
  (Route.split 3 4 3 4 1 0 1 4 4 5 3 (Route.bc part108) (Route.bc part309))
private theorem part311 : Route 3 7 9 2 9 8 8 :=
  (Route.split 3 7 4 5 1 1 5 4 3 5 8 (Route.bc part310) (Route.bc part19))
private theorem part312 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part78)) (Route.bc (Route.ab part80)))
private theorem part313 : Route 4 4 7 1 2 14 5 :=
  (Route.split 4 4 3 4 1 0 1 1 5 9 5 (Route.bc (Route.ab part312)) (Route.bc part178))
private theorem part314 : Route 2 4 4 0 8 2 2 :=
  (Route.split 2 4 2 2 0 0 4 4 1 1 2 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part24)))
private theorem part315 : Route 2 4 7 0 15 3 2 :=
  (Route.split 2 4 3 4 0 0 7 8 1 2 2 (Route.bc part84) part314)
private theorem part316 : Route 3 4 4 0 8 3 3 :=
  (Route.split 3 4 2 2 0 0 2 6 3 0 3 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part135)))
private theorem part317 : Route 3 4 7 1 14 4 2 :=
  (Route.split 3 4 3 4 1 0 6 8 1 3 2 (Route.bc (Route.ab part62)) part316)
private theorem part318 : Route 4 5 7 1 7 14 4 :=
  (Route.bc (Route.split 4 7 2 3 0 1 3 4 2 2 14 (Route.bc (Route.ab part315)) (Route.bc (Route.ab part317))))
private theorem part319 : Route 4 7 9 2 9 9 13 :=
  (Route.split 4 7 4 5 1 1 2 7 5 4 13 (Route.bc part313) (Route.bc part318))
private theorem part320 : Route 7 7 9 4 7 17 21 :=
  (Route.ab (Route.bc (Route.split 7 9 3 4 2 2 8 9 8 13 7 (Route.bc (Route.ab part311)) (Route.bc (Route.ab part319)))))
private theorem part321 : Route 7 7 14 7 10 26 18 :=
  (Route.split 7 7 5 9 3 4 3 7 9 17 18 (Route.bc (Route.ab part186)) part320)
private theorem part322 : Route 7 7 24 13 15 45 12 :=
  (Route.split 7 7 10 14 6 7 5 10 19 26 12 part307 part321)
private theorem part323 : Route 7 7 44 25 28 80 0 :=
  (Route.split 7 7 20 24 12 13 13 15 35 45 0 part308 part322)
private theorem part324 : Route 7 14 44 51 49 54 0 :=
  (Route.bc (Route.split 7 44 7 7 26 25 21 28 0 0 54 (Route.bc part304) (Route.bc part323)))
private theorem part325 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10)))))
private theorem part326 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part325)) (Route.bc (Route.ab part16)))
private theorem part327 : Route 3 4 6 1 3 4 6 :=
  (Route.split 3 4 3 3 0 1 1 2 3 1 6 (Route.bc part326) (Route.bc part62))
private theorem part328 : Route 4 4 6 2 2 7 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 1 1 3 3 7 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part195))))
private theorem part329 : Route 4 6 7 3 11 12 1 :=
  (Route.split 4 6 3 4 1 2 4 7 6 6 1 (Route.bc (Route.ab part327)) (Route.bc (Route.ab part328)))
private theorem part330 : Route 4 7 11 5 21 2 10 :=
  (Route.split 4 7 5 6 2 3 10 11 1 1 10 (Route.bc part138) (Route.bc part329))
private theorem part331 : Route 7 8 11 8 7 18 21 :=
  (Route.bc (Route.split 7 11 4 4 5 3 2 5 10 11 18 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part134))))
private theorem part332 : Route 7 8 22 16 14 36 13 :=
  (Route.split 7 8 11 11 8 8 7 7 18 18 13 part331 part331)
private theorem part333 : Route 2 3 4 0 8 0 2 :=
  (Route.split 2 3 2 2 0 0 4 4 0 0 2 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))
private theorem part334 : Route 2 3 8 0 13 2 2 :=
  (Route.split 2 3 4 4 0 0 8 5 0 2 2 part333 part150)
private theorem part335 : Route 3 3 8 0 3 13 3 :=
  (Route.split 3 3 4 4 0 0 2 1 6 7 3 part122 part326)
private theorem part336 : Route 3 5 8 0 5 13 5 :=
  (Route.bc (Route.split 3 8 2 3 0 0 2 3 2 3 13 (Route.bc (Route.ab part334)) (Route.bc part335)))
private theorem part337 : Route 2 4 5 0 2 4 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 1 1 2 2 4 (Route.bc part245) (Route.bc part245)))
private theorem part338 : Route 2 5 8 1 4 7 3 :=
  (Route.split 2 5 4 4 1 0 2 2 3 4 3 (Route.bc part246) (Route.bc part337))
private theorem part339 : Route 4 5 8 2 3 14 6 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 1 7 7 3 3 3 (Route.bc (Route.ab part338)) (Route.bc (Route.ab part338)))))
private theorem part340 : Route 5 7 8 2 27 3 11 :=
  (Route.bc (Route.split 5 8 3 4 0 2 13 14 5 6 3 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part339))))
private theorem part341 : Route 2 3 8 1 10 3 1 :=
  (Route.split 2 3 4 4 0 1 5 5 2 1 1 part150 part80)
private theorem part342 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part6) part264)
private theorem part343 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part11 part149)
private theorem part344 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part342)) (Route.bc (Route.ab part343))))
private theorem part345 : Route 3 4 8 0 4 11 5 :=
  (Route.split 3 4 2 6 0 0 2 2 2 9 5 (Route.bc (Route.ab part150)) part344)
private theorem part346 : Route 3 6 8 1 7 10 6 :=
  (Route.bc (Route.split 3 8 2 4 1 0 3 4 1 5 10 (Route.bc (Route.ab part341)) (Route.bc part345)))
private theorem part347 : Route 4 6 8 2 6 16 5 :=
  (Route.split 4 6 4 4 1 1 3 3 8 8 5 (Route.bc part70) (Route.bc part70))
private theorem part348 : Route 6 7 8 3 26 5 11 :=
  (Route.bc (Route.split 6 8 3 4 1 2 10 16 6 5 5 (Route.bc (Route.ab part346)) (Route.bc (Route.ab part347))))
private theorem part349 : Route 7 8 11 5 8 22 24 :=
  (Route.split 7 8 5 6 2 3 3 5 11 11 24 (Route.bc (Route.ab part340)) (Route.bc (Route.ab part348)))
private theorem part350 : Route 7 8 22 13 15 40 16 :=
  (Route.split 7 8 11 11 8 5 7 8 18 22 16 part331 part349)
private theorem part351 : Route 7 8 44 29 29 76 0 :=
  (Route.split 7 8 22 22 16 13 14 15 36 40 0 part332 part350)
private theorem part352 : Route 7 15 44 54 57 51 0 :=
  (Route.bc (Route.split 7 44 7 8 25 29 28 29 0 0 51 (Route.bc part323) (Route.bc part351)))
private theorem part353 : Route 7 29 44 105 106 0 0 :=
  (Route.bc (Route.split 7 44 14 15 51 54 49 57 0 0 0 (Route.bc part324) (Route.bc part352)))
private theorem part354 : Route 14 29 44 211 0 0 0 :=
  (Route.ab (Route.bc (Route.split 29 44 7 7 106 105 0 0 0 0 0 (Route.bc (Route.ab part262)) (Route.bc (Route.ab part353)))))
theorem route_14_29_44 : Route 14 29 44 211 0 0 0 := part354
private theorem part355 : Route 4 7 7 2 15 2 13 :=
  (Route.split 4 7 3 4 1 1 6 9 1 1 13 (Route.bc (Route.ab part143)) (Route.bc part300))
private theorem part356 : Route 4 7 11 3 24 3 12 :=
  (Route.split 4 7 4 7 1 2 9 15 1 2 12 (Route.bc part300) part355)
private theorem part357 : Route 4 4 5 2 2 5 6 :=
  (Route.bc (Route.split 4 5 2 2 1 1 1 1 3 3 5 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part192))))
private theorem part358 : Route 4 5 7 3 9 11 1 :=
  (Route.split 4 5 3 4 1 2 4 5 5 6 1 (Route.bc (Route.ab part123)) (Route.bc (Route.ab part357)))
private theorem part359 : Route 4 7 11 5 22 3 9 :=
  (Route.split 4 7 5 6 3 2 9 13 1 2 9 (Route.bc part358) (Route.bc part256))
private theorem part360 : Route 7 8 11 8 6 19 21 :=
  (Route.bc (Route.split 7 11 4 4 3 5 3 3 12 9 19 (Route.bc (Route.ab part356)) (Route.bc (Route.ab part359))))
private theorem part361 : Route 7 11 15 14 12 41 13 :=
  (Route.split 7 11 7 8 6 8 6 6 20 21 13 (Route.bc part258) (Route.bc part360))
private theorem part362 : Route 7 15 22 27 26 26 28 :=
  (Route.split 7 15 11 11 13 14 14 12 13 13 28 (Route.bc part147) (Route.bc part361))
private theorem part363 : Route 2 3 3 0 4 1 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 2 2 1 2 1 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part55))))
private theorem part364 : Route 1 2 3 1 2 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 1 1 0 0 1 (Route.bc part8) (Route.bc part209)))
private theorem part365 : Route 1 3 3 1 3 0 1 :=
  (Route.split 1 3 1 2 0 1 1 2 0 0 1 (Route.bc part8) (Route.bc part364))
private theorem part366 : Route 2 3 3 1 3 0 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 1 0 0 2 1 3 (Route.bc (Route.ab part156)) (Route.bc (Route.ab part365)))))
private theorem part367 : Route 3 3 4 1 1 6 3 :=
  (Route.split 3 3 2 2 0 1 1 0 3 3 3 (Route.bc (Route.ab part363)) (Route.bc (Route.ab part366)))
private theorem part368 : Route 3 4 6 1 2 6 6 :=
  (Route.split 3 4 3 3 1 0 1 1 3 3 6 (Route.bc part367) (Route.bc part326))
private theorem part369 : Route 4 6 7 2 13 14 1 :=
  (Route.split 4 6 3 4 1 1 6 7 6 8 1 (Route.bc (Route.ab part368)) (Route.bc (Route.ab part179)))
private theorem part370 : Route 6 7 8 4 26 3 11 :=
  (Route.split 6 7 4 4 2 2 14 12 1 2 11 (Route.bc (Route.ab part369)) (Route.bc (Route.ab part256)))
private theorem part371 : Route 6 7 15 8 47 6 7 :=
  (Route.split 6 7 7 8 4 4 21 26 3 3 7 part119 part370)
private theorem part372 : Route 6 7 15 7 48 8 7 :=
  (Route.split 6 7 7 8 4 3 22 26 3 5 7 part72 part348)
private theorem part373 : Route 7 12 15 15 14 40 14 :=
  (Route.bc (Route.split 7 15 6 6 8 7 6 8 7 7 40 (Route.bc (Route.ab part371)) (Route.bc (Route.ab part372))))
private theorem part374 : Route 7 15 23 28 28 27 27 :=
  (Route.split 7 15 11 12 13 15 14 14 13 14 27 (Route.bc part147) (Route.bc part373))
private theorem part375 : Route 7 15 45 55 54 53 0 :=
  (Route.split 7 15 22 23 27 28 26 28 26 27 0 part362 part374)
private theorem part376 : Route 1 1 5 1 0 1 0 :=
  (Route.split 1 1 2 3 0 1 0 0 0 1 0 part48 part95)
private theorem part377 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part8)
private theorem part378 : Route 1 2 5 1 3 1 0 :=
  (Route.bc (Route.split 1 5 1 1 1 0 0 3 0 0 1 (Route.bc part376) (Route.bc (Route.ab part377))))
private theorem part379 : Route 2 2 5 1 2 3 1 :=
  (Route.bc (Route.split 2 5 1 1 1 0 1 1 0 1 3 (Route.bc (Route.ab part378)) (Route.bc (Route.ab part237))))
private theorem part380 : Route 2 4 5 1 3 3 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 2 1 1 2 3 (Route.bc part379) (Route.bc part245)))
private theorem part381 : Route 2 4 6 0 4 4 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 2 2 2 2 4 (Route.bc part128) (Route.bc part128)))
private theorem part382 : Route 2 4 11 1 7 7 3 :=
  (Route.split 2 4 5 6 1 0 3 4 3 4 3 part380 part381)
private theorem part383 : Route 4 4 11 2 6 14 6 :=
  (Route.ab (Route.bc (Route.split 4 11 2 2 1 1 7 7 3 3 6 (Route.bc (Route.ab part382)) (Route.bc (Route.ab part382)))))
private theorem part384 : Route 4 7 11 3 24 5 11 :=
  (Route.bc (Route.split 4 11 3 4 1 2 10 14 5 6 5 (Route.bc (Route.ab part126)) (Route.bc (Route.ab part383))))
private theorem part385 : Route 4 7 11 4 23 4 10 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 2 2 2 2 5 5 23 (Route.bc (Route.ab part197)) (Route.bc (Route.ab part197)))))
private theorem part386 : Route 7 8 11 7 9 20 21 :=
  (Route.bc (Route.split 7 11 4 4 3 4 5 4 11 10 20 (Route.bc (Route.ab part384)) (Route.bc (Route.ab part385))))
private theorem part387 : Route 7 11 15 13 14 41 14 :=
  (Route.split 7 11 7 8 6 7 5 9 20 21 14 (Route.bc part182) (Route.bc part386))
private theorem part388 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part169)) (Route.bc (Route.ab part169)))
private theorem part389 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part388) (Route.bc part81))
private theorem part390 : Route 3 6 7 1 15 10 1 :=
  (Route.split 3 6 3 4 0 1 6 9 5 5 1 (Route.bc (Route.ab part250)) (Route.bc part389))
private theorem part391 : Route 3 7 11 3 24 2 8 :=
  (Route.split 3 7 5 6 2 1 9 15 1 1 8 (Route.bc part295) (Route.bc part390))
private theorem part392 : Route 7 7 11 8 5 19 17 :=
  (Route.bc (Route.split 7 11 3 4 3 5 2 3 8 9 19 (Route.bc (Route.ab part391)) (Route.bc (Route.ab part359))))
private theorem part393 : Route 7 11 15 13 13 41 14 :=
  (Route.split 7 11 7 8 8 5 5 8 17 24 14 (Route.bc part392) (Route.bc part349))
private theorem part394 : Route 7 15 22 26 27 28 28 :=
  (Route.split 7 15 11 11 13 13 14 13 14 14 28 (Route.bc part387) (Route.bc part393))
private theorem part395 : Route 3 6 7 0 8 10 6 :=
  (Route.bc (Route.split 3 7 3 3 0 0 4 4 3 3 10 (Route.bc part274) (Route.bc part274)))
private theorem part396 : Route 3 4 6 0 2 6 7 :=
  (Route.split 3 4 3 3 0 0 1 1 3 3 7 (Route.bc part326) (Route.bc part326))
private theorem part397 : Route 3 4 4 2 2 2 4 :=
  (Route.split 3 4 2 2 1 1 1 1 1 1 4 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part80)))
private theorem part398 : Route 3 4 6 3 3 3 3 :=
  (Route.split 3 4 2 4 1 2 1 2 1 2 3 (Route.bc (Route.ab part80)) part397)
private theorem part399 : Route 3 6 8 3 5 10 3 :=
  (Route.split 3 6 4 4 0 3 2 3 7 3 3 (Route.bc part396) (Route.bc part398))
private theorem part400 : Route 3 6 15 3 13 20 3 :=
  (Route.split 3 6 7 8 0 3 8 5 10 10 3 part395 part399)
private theorem part401 : Route 3 4 8 1 16 3 3 :=
  (Route.split 3 4 4 4 0 1 8 8 2 1 3 part116 part142)
private theorem part402 : Route 3 4 15 2 29 6 2 :=
  (Route.split 3 4 7 8 1 1 13 16 3 3 2 part117 part401)
private theorem part403 : Route 4 6 15 4 12 27 4 :=
  (Route.bc (Route.split 4 15 3 3 2 2 6 6 2 2 27 (Route.bc (Route.ab part402)) (Route.bc (Route.ab part402))))
private theorem part404 : Route 6 7 15 7 47 9 7 :=
  (Route.bc (Route.split 6 15 3 4 3 4 20 27 3 4 9 (Route.bc (Route.ab part400)) (Route.bc (Route.ab part403))))
private theorem part405 : Route 3 6 7 0 6 11 6 :=
  (Route.bc (Route.split 3 7 3 3 0 0 3 3 3 3 11 (Route.bc part152) (Route.bc part152)))
private theorem part406 : Route 3 6 15 3 11 21 3 :=
  (Route.split 3 6 7 8 0 3 6 5 11 10 3 part405 part399)
private theorem part407 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part112)) (Route.bc part55)))
private theorem part408 : Route 2 3 6 1 2 4 2 :=
  (Route.split 2 3 3 3 1 0 0 2 2 2 2 part252 part407)
private theorem part409 : Route 3 4 6 1 8 2 5 :=
  (Route.bc (Route.split 3 6 2 2 0 1 4 4 3 2 2 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part408))))
private theorem part410 : Route 4 6 7 3 4 11 6 :=
  (Route.split 4 6 3 4 1 2 2 2 5 6 6 (Route.bc (Route.ab part409)) (Route.bc part328))
private theorem part411 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 1 0 2 3 2 part55 part20)
private theorem part412 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part23) part86)
private theorem part413 : Route 2 4 6 0 5 5 3 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 4 2 1 5 (Route.bc part411) (Route.bc part412)))
private theorem part414 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 0 1 1 1 2 1 1 part55 part60)
private theorem part415 : Route 2 4 6 1 4 3 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 2 2 2 1 3 (Route.bc part128) (Route.bc part414)))
private theorem part416 : Route 4 4 6 1 4 8 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 0 1 5 3 3 3 4 (Route.bc (Route.ab part413)) (Route.bc (Route.ab part415)))))
private theorem part417 : Route 2 4 6 0 9 0 5 :=
  (Route.split 2 4 2 4 0 0 3 6 0 0 5 (Route.bc part34) part174)
private theorem part418 : Route 4 4 6 1 1 8 8 :=
  (Route.bc (Route.split 4 6 2 2 1 0 1 0 3 5 8 (Route.bc (Route.ab part195)) (Route.bc (Route.ab part417))))
private theorem part419 : Route 4 6 8 2 5 14 7 :=
  (Route.split 4 6 4 4 1 1 4 1 6 8 7 (Route.bc part416) (Route.bc part418))
private theorem part420 : Route 4 6 15 5 9 25 4 :=
  (Route.split 4 6 7 8 3 2 4 5 11 14 4 part410 part419)
private theorem part421 : Route 6 7 15 8 46 6 7 :=
  (Route.bc (Route.split 6 15 3 4 3 5 21 25 3 4 6 (Route.bc (Route.ab part406)) (Route.bc (Route.ab part420))))
private theorem part422 : Route 7 12 15 15 15 39 14 :=
  (Route.bc (Route.split 7 15 6 6 7 8 9 6 7 7 39 (Route.bc (Route.ab part404)) (Route.bc (Route.ab part421))))
private theorem part423 : Route 7 15 23 28 28 28 26 :=
  (Route.split 7 15 11 12 13 15 13 15 14 14 26 (Route.bc part393) (Route.bc part422))
private theorem part424 : Route 7 15 45 54 55 56 0 :=
  (Route.split 7 15 22 23 26 28 27 28 28 28 0 part394 part423)
private theorem part425 : Route 14 15 45 109 0 109 0 :=
  (Route.ab (Route.bc (Route.split 15 45 7 7 55 54 53 56 0 0 0 (Route.bc (Route.ab part375)) (Route.bc (Route.ab part424)))))
private theorem part426 : Route 14 30 45 218 0 0 0 :=
  (Route.bc (Route.split 14 45 15 15 109 109 0 0 0 0 0 (Route.bc part425) (Route.bc part425)))
theorem route_14_30_45 : Route 14 30 45 218 0 0 0 := part426
private theorem part427 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part55) (Route.bc part55))
private theorem part428 : Route 2 3 7 0 3 8 2 :=
  (Route.split 2 3 3 4 0 0 1 2 4 4 2 (Route.bc part251) part427)
private theorem part429 : Route 1 2 7 0 6 1 1 :=
  (Route.split 1 2 3 4 0 0 2 4 1 0 1 part112 part290)
private theorem part430 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part106 part176)
private theorem part431 : Route 2 3 7 1 2 5 2 :=
  (Route.bc (Route.split 2 7 1 2 0 1 1 1 1 1 5 (Route.bc (Route.ab part429)) (Route.bc part430)))
private theorem part432 : Route 3 4 7 1 13 2 4 :=
  (Route.bc (Route.split 3 7 2 2 0 1 8 5 2 2 2 (Route.bc (Route.ab part428)) (Route.bc (Route.ab part431))))
private theorem part433 : Route 3 7 7 1 24 2 7 :=
  (Route.bc (Route.split 3 7 3 4 0 1 11 13 3 4 2 (Route.bc (Route.ab part152)) (Route.bc part432)))
private theorem part434 : Route 6 7 7 3 22 3 13 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 2 1 1 2 6 7 22 (Route.bc (Route.ab part111)) (Route.bc (Route.ab part433)))))
private theorem part435 : Route 7 7 11 6 6 22 19 :=
  (Route.split 7 7 5 6 3 3 3 3 9 13 19 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part434)))
private theorem part436 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 4 4 1 0 1 4 6 5 3 (Route.bc part298) (Route.bc part309))
private theorem part437 : Route 3 4 7 1 3 7 5 :=
  (Route.split 3 4 3 4 0 1 2 1 3 4 5 (Route.bc part122) part265)
private theorem part438 : Route 3 7 8 2 6 10 6 :=
  (Route.split 3 7 4 4 1 1 3 3 5 5 6 (Route.bc part437) (Route.bc part437))
private theorem part439 : Route 3 8 11 3 11 9 9 :=
  (Route.split 3 8 4 7 1 2 5 6 3 6 9 (Route.bc part436) (Route.bc part438))
private theorem part440 : Route 2 2 11 0 3 8 2 :=
  (Route.split 2 2 5 6 0 0 1 2 4 4 2 part245 part128)
private theorem part441 : Route 2 4 11 1 6 7 3 :=
  (Route.bc (Route.split 2 11 2 2 0 1 3 3 2 1 7 (Route.bc part440) (Route.bc part129)))
private theorem part442 : Route 2 2 2 0 1 1 3 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 3 (Route.bc (Route.ab part241)) (Route.bc (Route.ab (Route.bc part241))))
private theorem part443 : Route 2 2 5 0 2 3 3 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 3 part442 part224)
private theorem part444 : Route 2 2 11 1 3 7 2 :=
  (Route.split 2 2 5 6 0 1 2 1 3 4 2 part443 part225)
private theorem part445 : Route 2 4 11 1 6 7 4 :=
  (Route.bc (Route.split 2 11 2 2 0 1 3 3 2 2 7 (Route.bc part440) (Route.bc part444)))
private theorem part446 : Route 2 8 11 2 12 6 7 :=
  (Route.bc (Route.split 2 11 4 4 1 1 6 6 3 4 6 (Route.bc part441) (Route.bc part445)))
private theorem part447 : Route 4 8 11 4 10 12 14 :=
  (Route.ab (Route.bc (Route.split 8 11 2 2 2 2 6 6 7 7 10 (Route.bc (Route.ab part446)) (Route.bc (Route.ab part446)))))
private theorem part448 : Route 7 8 11 7 7 21 23 :=
  (Route.ab (Route.bc (Route.split 8 11 3 4 3 4 9 12 9 14 7 (Route.bc (Route.ab part439)) (Route.bc (Route.ab part447)))))
private theorem part449 : Route 7 11 15 13 13 42 15 :=
  (Route.split 7 11 7 8 6 7 6 7 19 23 15 (Route.bc part435) (Route.bc part448))
private theorem part450 : Route 7 15 23 28 27 29 27 :=
  (Route.split 7 15 11 12 13 15 13 14 15 14 27 (Route.bc part449) (Route.bc part373))
private theorem part451 : Route 2 2 3 1 1 2 1 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 0 1 1 (Route.bc (Route.ab part96)) (Route.bc (Route.ab part112)))))
private theorem part452 : Route 2 3 4 1 1 3 2 :=
  (Route.split 2 3 2 2 0 1 0 1 2 1 2 (Route.bc part20) (Route.bc part451))
private theorem part453 : Route 3 4 4 1 7 1 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 4 3 2 2 1 (Route.bc (Route.ab part427)) (Route.bc (Route.ab part452))))
private theorem part454 : Route 3 4 7 1 13 7 1 :=
  (Route.split 3 4 3 4 0 1 6 7 3 4 1 (Route.bc (Route.ab part122)) (Route.bc part453))
private theorem part455 : Route 2 2 3 1 1 2 2 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 1 0 1 1 1 1 1 (Route.bc (Route.ab part210)) (Route.bc (Route.ab part112)))))
private theorem part456 : Route 2 3 4 1 1 4 2 :=
  (Route.split 2 3 2 2 0 1 0 1 2 2 2 (Route.bc part20) (Route.bc part455))
private theorem part457 : Route 3 4 4 1 8 1 4 :=
  (Route.bc (Route.split 3 4 2 2 1 0 4 4 2 2 1 (Route.bc (Route.ab part456)) (Route.bc (Route.ab part427))))
private theorem part458 : Route 3 4 7 1 14 7 1 :=
  (Route.split 3 4 3 4 0 1 6 8 3 4 1 (Route.bc (Route.ab part122)) (Route.bc part457))
private theorem part459 : Route 3 7 8 2 27 2 6 :=
  (Route.split 3 7 4 4 1 1 13 14 1 1 6 (Route.bc part454) (Route.bc part458))
private theorem part460 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part106)))
private theorem part461 : Route 3 4 4 2 6 0 3 :=
  (Route.split 3 4 2 2 1 1 3 3 0 0 3 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part460)))
private theorem part462 : Route 3 4 8 2 14 1 3 :=
  (Route.split 3 4 4 4 0 2 8 6 1 0 3 part293 part461)
private theorem part463 : Route 3 7 8 2 27 1 6 :=
  (Route.bc (Route.split 3 8 3 4 0 2 13 14 3 3 1 (Route.bc (Route.ab part335)) (Route.bc part462)))
private theorem part464 : Route 6 7 8 4 25 3 12 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 2 2 2 1 6 6 25 (Route.bc (Route.ab part459)) (Route.bc (Route.ab part463)))))
private theorem part465 : Route 4 6 7 2 13 13 2 :=
  (Route.bc (Route.split 4 7 3 3 1 1 7 6 1 1 13 (Route.bc (Route.ab part458)) (Route.bc (Route.ab part143))))
private theorem part466 : Route 6 7 8 4 25 4 11 :=
  (Route.split 6 7 4 4 2 2 13 12 2 2 11 (Route.bc (Route.ab part465)) (Route.bc (Route.ab part256)))
private theorem part467 : Route 7 8 12 8 7 23 21 :=
  (Route.split 7 8 6 6 4 4 3 4 12 11 21 (Route.bc (Route.ab part464)) (Route.bc (Route.ab part466)))
private theorem part468 : Route 7 8 23 15 15 42 14 :=
  (Route.split 7 8 11 12 7 8 8 7 19 23 14 part146 part467)
private theorem part469 : Route 2 3 8 0 12 0 3 :=
  (Route.split 2 3 4 4 0 0 6 6 0 0 3 part264 part264)
private theorem part470 : Route 3 6 8 1 5 11 6 :=
  (Route.bc (Route.split 3 8 2 4 0 1 0 5 3 3 11 (Route.bc (Route.ab part469)) (Route.bc part436)))
private theorem part471 : Route 3 6 8 2 5 10 5 :=
  (Route.split 3 6 3 5 1 1 1 4 4 6 5 (Route.bc part158) (Route.bc part46))
private theorem part472 : Route 3 8 12 3 10 11 9 :=
  (Route.split 3 8 6 6 1 2 5 5 6 5 9 (Route.bc part470) (Route.bc part471))
private theorem part473 : Route 2 2 12 0 4 8 2 :=
  (Route.split 2 2 6 6 0 0 2 2 4 4 2 part128 part128)
private theorem part474 : Route 2 2 12 1 3 8 1 :=
  (Route.split 2 2 6 6 0 1 2 1 4 4 1 part128 part194)
private theorem part475 : Route 2 4 12 1 16 3 3 :=
  (Route.bc (Route.split 2 12 2 2 0 1 8 8 2 1 3 (Route.bc (Route.ab part473)) (Route.bc (Route.ab part474))))
private theorem part476 : Route 4 4 12 2 6 15 6 :=
  (Route.bc (Route.split 4 12 2 2 1 1 3 3 3 3 15 (Route.bc (Route.ab part475)) (Route.bc (Route.ab part475))))
private theorem part477 : Route 4 4 12 2 3 15 7 :=
  (Route.split 4 4 6 6 1 1 2 1 7 8 7 part179 part418)
private theorem part478 : Route 4 8 12 4 9 13 13 :=
  (Route.bc (Route.split 4 12 4 4 2 2 6 3 6 7 13 (Route.bc part476) (Route.bc part477)))
private theorem part479 : Route 7 8 12 7 6 24 22 :=
  (Route.ab (Route.bc (Route.split 8 12 3 4 3 4 11 13 9 13 6 (Route.bc (Route.ab part472)) (Route.bc (Route.ab part478)))))
private theorem part480 : Route 7 8 23 14 14 43 15 :=
  (Route.split 7 8 11 12 7 7 8 6 19 24 15 part146 part479)
private theorem part481 : Route 7 16 23 29 29 28 29 :=
  (Route.bc (Route.split 7 23 8 8 15 14 15 14 14 15 28 (Route.bc part468) (Route.bc part480)))
private theorem part482 : Route 7 23 31 57 56 56 0 :=
  (Route.split 7 23 15 16 28 29 27 29 27 29 0 (Route.bc part450) (Route.bc part481))
private theorem part483 : Route 3 7 7 2 25 1 5 :=
  (Route.bc (Route.split 3 7 3 4 0 2 11 14 3 2 1 (Route.bc (Route.ab part152)) (Route.bc part282)))
private theorem part484 : Route 3 3 5 0 3 7 3 :=
  (Route.split 3 3 2 3 0 0 1 2 3 4 3 (Route.bc (Route.ab part16)) (Route.bc part12))
private theorem part485 : Route 3 4 5 1 9 2 3 :=
  (Route.split 3 4 2 3 0 1 4 5 1 1 3 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part81)))
private theorem part486 : Route 3 5 7 1 16 6 2 :=
  (Route.split 3 5 3 4 0 1 7 9 3 3 2 (Route.bc (Route.ab part484)) (Route.bc part485))
private theorem part487 : Route 3 7 8 2 25 3 5 :=
  (Route.split 3 7 3 5 1 1 9 16 1 2 5 (Route.bc (Route.ab part184)) (Route.bc part486))
private theorem part488 : Route 3 7 15 4 50 4 3 :=
  (Route.split 3 7 7 8 2 2 25 25 1 3 3 part483 part487)
private theorem part489 : Route 6 7 15 8 46 8 6 :=
  (Route.ab (Route.bc (Route.split 7 15 3 3 4 4 4 4 3 3 46 (Route.bc (Route.ab part488)) (Route.bc (Route.ab part488)))))
private theorem part490 : Route 3 6 15 3 10 19 4 :=
  (Route.split 3 6 7 8 2 1 5 5 8 11 4 part47 part470)
private theorem part491 : Route 4 4 6 0 4 8 8 :=
  (Route.split 4 4 3 3 0 0 2 2 4 4 8 (Route.bc (Route.ab part116)) (Route.bc (Route.ab part116)))
private theorem part492 : Route 4 6 8 1 6 16 7 :=
  (Route.split 4 6 4 4 1 0 2 4 8 8 7 (Route.bc part179) (Route.bc part491))
private theorem part493 : Route 4 6 15 2 11 30 6 :=
  (Route.split 4 6 7 8 1 1 5 6 14 16 6 part180 part492)
private theorem part494 : Route 6 7 15 5 49 8 10 :=
  (Route.bc (Route.split 6 15 3 4 3 2 19 30 4 6 8 (Route.bc (Route.ab part490)) (Route.bc (Route.ab part493))))
private theorem part495 : Route 7 12 15 13 16 41 16 :=
  (Route.bc (Route.split 7 15 6 6 8 5 8 8 6 10 41 (Route.bc (Route.ab part489)) (Route.bc (Route.ab part494))))
private theorem part496 : Route 7 15 23 26 29 30 28 :=
  (Route.split 7 15 11 12 13 13 13 16 14 16 28 (Route.bc part393) (Route.bc part495))
private theorem part497 : Route 3 6 8 0 6 13 6 :=
  (Route.bc (Route.split 3 8 3 3 0 0 3 3 3 3 13 (Route.bc part335) (Route.bc part335)))
private theorem part498 : Route 3 8 12 3 11 9 10 :=
  (Route.split 3 8 6 6 3 0 5 6 3 6 10 (Route.bc part399) (Route.bc part497))
private theorem part499 : Route 2 2 12 0 3 9 2 :=
  (Route.split 2 2 6 6 0 0 1 2 5 4 2 part411 part128)
private theorem part500 : Route 2 4 12 1 6 8 3 :=
  (Route.bc (Route.split 2 12 2 2 1 0 3 3 1 2 8 (Route.bc part474) (Route.bc part499)))
private theorem part501 : Route 4 4 12 2 5 16 6 :=
  (Route.ab (Route.bc (Route.split 4 12 2 2 1 1 8 8 3 3 5 (Route.bc (Route.ab part500)) (Route.bc (Route.ab part500)))))
private theorem part502 : Route 4 8 12 4 10 14 12 :=
  (Route.bc (Route.split 4 12 4 4 2 2 5 5 6 6 14 (Route.bc part501) (Route.bc part501)))
private theorem part503 : Route 7 8 12 7 7 23 22 :=
  (Route.ab (Route.bc (Route.split 8 12 3 4 3 4 9 14 10 12 7 (Route.bc (Route.ab part498)) (Route.bc (Route.ab part502)))))
private theorem part504 : Route 7 8 23 15 14 41 14 :=
  (Route.split 7 8 11 12 8 7 7 7 18 23 14 part331 part503)
private theorem part505 : Route 7 16 23 30 28 26 28 :=
  (Route.bc (Route.split 7 23 8 8 15 15 14 14 14 14 26 (Route.bc part504) (Route.bc part504)))
private theorem part506 : Route 7 23 31 56 57 56 0 :=
  (Route.split 7 23 15 16 26 30 29 28 28 28 0 (Route.bc part496) (Route.bc part505))
private theorem part507 : Route 14 23 31 113 0 112 0 :=
  (Route.ab (Route.bc (Route.split 23 31 7 7 57 56 56 56 0 0 0 (Route.bc (Route.ab part482)) (Route.bc (Route.ab part506)))))
private theorem part508 : Route 7 7 14 7 7 27 19 :=
  (Route.split 7 7 5 9 2 5 3 4 10 17 19 (Route.bc (Route.ab part39)) part302)
private theorem part509 : Route 7 7 23 12 12 43 14 :=
  (Route.split 7 7 9 14 5 7 5 7 16 27 14 part273 part508)
private theorem part510 : Route 2 3 4 0 4 3 2 :=
  (Route.split 2 3 2 2 0 0 1 3 2 1 2 (Route.bc part55) (Route.bc (Route.ab part190)))
private theorem part511 : Route 2 4 5 0 7 3 3 :=
  (Route.split 2 4 2 3 0 0 3 4 1 2 3 (Route.bc part86) (Route.bc part510))
private theorem part512 : Route 4 4 5 1 4 6 6 :=
  (Route.bc (Route.split 4 5 2 2 1 0 1 3 3 3 6 (Route.bc (Route.ab part192)) (Route.bc (Route.ab part511))))
private theorem part513 : Route 4 5 7 2 8 12 3 :=
  (Route.split 4 5 3 4 1 1 2 6 6 6 3 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part512)))
private theorem part514 : Route 4 7 11 4 21 5 10 :=
  (Route.split 4 7 5 6 2 2 8 13 3 2 10 (Route.bc part513) (Route.bc part256))
private theorem part515 : Route 4 6 7 1 12 14 3 :=
  (Route.split 4 6 3 4 0 1 6 6 6 8 3 (Route.bc (Route.ab part125)) (Route.bc (Route.ab part70)))
private theorem part516 : Route 4 7 11 3 22 4 12 :=
  (Route.split 4 7 5 6 2 1 10 12 1 3 12 (Route.bc part138) (Route.bc part515))
private theorem part517 : Route 7 8 11 7 9 18 22 :=
  (Route.bc (Route.split 7 11 4 4 4 3 5 4 10 12 18 (Route.bc (Route.ab part514)) (Route.bc (Route.ab part516))))
private theorem part518 : Route 7 8 23 14 16 41 15 :=
  (Route.split 7 8 11 12 7 7 9 7 18 23 15 part517 part503)
private theorem part519 : Route 7 15 23 26 28 29 29 :=
  (Route.bc (Route.split 7 23 7 8 12 14 12 16 14 15 29 (Route.bc part509) (Route.bc part518)))
private theorem part520 : Route 6 7 8 4 24 4 11 :=
  (Route.split 6 7 4 4 2 2 12 12 2 2 11 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part256)))
private theorem part521 : Route 6 7 15 7 47 7 8 :=
  (Route.split 6 7 7 8 3 4 23 24 3 4 8 part257 part520)
private theorem part522 : Route 7 12 15 15 13 39 15 :=
  (Route.bc (Route.split 7 15 6 6 7 8 7 6 8 7 39 (Route.bc (Route.ab part521)) (Route.bc (Route.ab part421))))
private theorem part523 : Route 7 15 23 28 26 29 26 :=
  (Route.split 7 15 11 12 13 15 13 13 14 15 26 (Route.bc part393) (Route.bc part522))
private theorem part524 : Route 14 15 23 54 0 58 55 :=
  (Route.ab (Route.bc (Route.split 15 23 7 7 26 28 29 29 29 26 0 (Route.bc (Route.ab part519)) (Route.bc (Route.ab part523)))))
private theorem part525 : Route 7 8 23 14 15 42 15 :=
  (Route.split 7 8 11 12 7 7 8 7 19 23 15 part146 part503)
private theorem part526 : Route 8 14 23 29 83 0 29 :=
  (Route.bc (Route.split 8 23 7 7 15 14 41 42 14 15 0 (Route.bc (Route.ab part504)) (Route.bc (Route.ab part525))))
private theorem part527 : Route 14 16 23 58 0 54 58 :=
  (Route.bc (Route.split 14 23 8 8 29 29 0 0 29 29 54 (Route.bc (Route.ab part526)) (Route.bc (Route.ab part526))))
private theorem part528 : Route 14 23 31 112 0 113 0 :=
  (Route.split 14 23 15 16 54 58 0 0 55 58 0 (Route.bc part524) (Route.bc part527))
private theorem part529 : Route 14 31 46 225 0 0 0 :=
  (Route.split 14 31 23 23 113 112 0 0 0 0 0 (Route.bc part507) (Route.bc part528))
theorem route_14_31_46 : Route 14 31 46 225 0 0 0 := part529
private theorem part530 : Route 4 7 12 4 25 3 11 :=
  (Route.split 4 7 5 7 2 2 10 15 1 2 11 (Route.bc part138) part355)
private theorem part531 : Route 2 3 7 1 5 5 1 :=
  (Route.split 2 3 3 4 0 1 3 2 2 3 1 part11 part61)
private theorem part532 : Route 2 3 7 0 6 8 1 :=
  (Route.split 2 3 3 4 0 0 3 3 3 5 1 (Route.bc part16) part218)
private theorem part533 : Route 3 4 7 1 13 5 2 :=
  (Route.bc (Route.split 3 7 2 2 1 0 5 8 1 1 5 (Route.bc (Route.ab part531)) (Route.bc (Route.ab part532))))
private theorem part534 : Route 4 6 7 2 12 12 3 :=
  (Route.bc (Route.split 4 7 3 3 1 1 7 5 1 2 12 (Route.bc (Route.ab part454)) (Route.bc (Route.ab part533))))
private theorem part535 : Route 4 7 12 4 25 5 10 :=
  (Route.split 4 7 6 6 2 2 13 12 2 3 10 (Route.bc part256) (Route.bc part534))
private theorem part536 : Route 7 8 12 8 8 21 21 :=
  (Route.bc (Route.split 7 12 4 4 4 4 3 5 11 10 21 (Route.bc (Route.ab part530)) (Route.bc (Route.ab part535))))
private theorem part537 : Route 7 8 24 15 15 44 14 :=
  (Route.split 7 8 12 12 7 8 7 8 23 21 14 part503 part536)
private theorem part538 : Route 7 8 47 29 29 87 0 :=
  (Route.split 7 8 23 24 14 15 14 15 43 44 0 part480 part537)
private theorem part539 : Route 7 16 47 58 58 58 0 :=
  (Route.bc (Route.split 7 47 8 8 29 29 29 29 0 0 58 (Route.bc part538) (Route.bc part538)))
private theorem part540 : Route 7 32 47 116 116 0 0 :=
  (Route.bc (Route.split 7 47 16 16 58 58 58 58 0 0 0 (Route.bc part539) (Route.bc part539)))
private theorem part541 : Route 14 32 47 232 0 0 0 :=
  (Route.ab (Route.bc (Route.split 32 47 7 7 116 116 0 0 0 0 0 (Route.bc (Route.ab part540)) (Route.bc (Route.ab part540)))))
theorem route_14_32_47 : Route 14 32 47 232 0 0 0 := part541
private theorem part542 : Route 3 4 8 1 17 2 3 :=
  (Route.split 3 4 4 4 0 1 8 9 2 0 3 part116 part36)
private theorem part543 : Route 3 7 8 1 30 2 6 :=
  (Route.bc (Route.split 3 8 3 4 0 1 13 17 3 3 2 (Route.bc (Route.ab part335)) (Route.bc part542)))
private theorem part544 : Route 3 8 14 3 57 12 0 :=
  (Route.split 3 8 7 7 1 2 30 27 6 6 0 (Route.bc part543) (Route.bc part463))
private theorem part545 : Route 2 3 7 1 7 6 0 :=
  (Route.split 2 3 3 4 0 1 3 4 3 3 0 (Route.bc part16) part460)
private theorem part546 : Route 2 3 7 0 7 7 1 :=
  (Route.split 2 3 3 4 0 0 3 4 3 4 1 (Route.bc part16) part56)
private theorem part547 : Route 2 3 14 1 14 13 0 :=
  (Route.split 2 3 7 7 1 0 7 7 6 7 0 part545 part546)
private theorem part548 : Route 3 4 14 2 26 13 0 :=
  (Route.bc (Route.split 3 14 2 2 1 1 13 13 0 0 13 (Route.bc (Route.ab part547)) (Route.bc (Route.ab part547))))
private theorem part549 : Route 3 8 14 4 52 11 0 :=
  (Route.bc (Route.split 3 14 4 4 2 2 26 26 0 0 11 (Route.bc part548) (Route.bc part548)))
private theorem part550 : Route 3 14 16 7 109 0 8 :=
  (Route.split 3 14 8 8 3 4 57 52 0 0 8 (Route.bc part544) (Route.bc part549))
private theorem part551 : Route 3 3 5 0 2 8 3 :=
  (Route.split 3 3 2 3 0 0 1 1 3 5 3 (Route.bc (Route.ab part16)) (Route.bc part93))
private theorem part552 : Route 2 3 4 0 6 3 1 :=
  (Route.split 2 3 2 2 0 0 2 4 2 1 1 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part200)))
private theorem part553 : Route 3 3 4 0 5 6 1 :=
  (Route.bc (Route.split 3 4 1 2 0 0 2 3 0 1 6 (Route.bc (Route.ab part79)) (Route.bc (Route.ab part552))))
private theorem part554 : Route 3 4 5 1 9 1 4 :=
  (Route.split 3 4 2 3 1 0 3 6 0 1 4 (Route.bc (Route.ab part460)) (Route.bc (Route.ab part553)))
private theorem part555 : Route 3 5 7 1 17 7 1 :=
  (Route.split 3 5 3 4 0 1 8 9 3 4 1 (Route.bc (Route.ab part551)) (Route.bc part554))
private theorem part556 : Route 3 7 9 2 31 2 6 :=
  (Route.split 3 7 4 5 1 1 14 17 1 1 6 (Route.bc part458) (Route.bc part555))
private theorem part557 : Route 3 3 9 0 4 14 3 :=
  (Route.split 3 3 4 5 0 0 2 2 6 8 3 part122 part551)
private theorem part558 : Route 3 4 9 2 18 2 2 :=
  (Route.split 3 4 4 5 1 1 9 9 0 2 2 part36 part485)
private theorem part559 : Route 3 7 9 2 32 2 5 :=
  (Route.bc (Route.split 3 9 3 4 0 2 14 18 3 2 2 (Route.bc (Route.ab part557)) (Route.bc part558)))
private theorem part560 : Route 3 9 14 4 63 11 0 :=
  (Route.split 3 9 7 7 2 2 31 32 6 5 0 (Route.bc part556) (Route.bc part559))
private theorem part561 : Route 3 14 17 8 115 0 7 :=
  (Route.split 3 14 8 9 4 4 52 63 0 0 7 (Route.bc part549) (Route.bc part560))
private theorem part562 : Route 3 14 33 15 224 0 0 :=
  (Route.split 3 14 16 17 7 8 109 115 0 0 0 part550 part561)
private theorem part563 : Route 6 14 33 30 209 0 0 :=
  (Route.ab (Route.bc (Route.split 14 33 3 3 15 15 0 0 0 0 209 (Route.bc (Route.ab part562)) (Route.bc (Route.ab part562)))))
private theorem part564 : Route 12 14 33 60 179 0 0 :=
  (Route.ab (Route.bc (Route.split 14 33 6 6 30 30 0 0 0 0 179 (Route.bc (Route.ab part563)) (Route.bc (Route.ab part563)))))
private theorem part565 : Route 14 24 33 120 0 119 0 :=
  (Route.bc (Route.split 14 33 12 12 60 60 0 0 0 0 119 (Route.bc (Route.ab part564)) (Route.bc (Route.ab part564))))
private theorem part566 : Route 4 5 7 1 11 15 1 :=
  (Route.split 4 5 3 4 0 1 6 5 6 9 1 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part37)))
private theorem part567 : Route 5 7 8 3 28 2 9 :=
  (Route.split 5 7 4 4 2 1 13 15 1 1 9 (Route.bc (Route.ab part138)) (Route.bc (Route.ab part566)))
private theorem part568 : Route 6 7 8 2 29 4 12 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 1 1 2 2 6 6 29 (Route.bc (Route.ab part543)) (Route.bc (Route.ab part543)))))
private theorem part569 : Route 7 8 11 5 6 21 26 :=
  (Route.split 7 8 5 6 3 2 2 4 9 12 26 (Route.bc (Route.ab part567)) (Route.bc (Route.ab part568)))
private theorem part570 : Route 7 11 16 13 13 47 13 :=
  (Route.split 7 11 8 8 5 8 6 7 26 21 13 (Route.bc part569) (Route.bc part331))
private theorem part571 : Route 3 6 8 2 6 12 3 :=
  (Route.split 3 6 4 4 1 1 3 3 6 6 3 (Route.bc part327) (Route.bc part327))
private theorem part572 : Route 3 3 8 0 2 14 3 :=
  (Route.split 3 3 4 4 0 0 1 1 7 7 3 part326 part326)
private theorem part573 : Route 2 3 8 0 14 4 1 :=
  (Route.split 2 3 4 4 0 0 7 7 2 2 1 part84 part84)
private theorem part574 : Route 2 3 8 1 13 1 1 :=
  (Route.split 2 3 4 4 0 1 8 5 0 1 1 part333 part80)
private theorem part575 : Route 3 4 8 1 5 13 2 :=
  (Route.bc (Route.split 3 8 2 2 0 1 4 1 1 1 13 (Route.bc (Route.ab part573)) (Route.bc (Route.ab part574))))
private theorem part576 : Route 3 7 8 1 7 13 5 :=
  (Route.bc (Route.split 3 8 3 4 0 1 2 5 3 2 13 (Route.bc part572) (Route.bc part575)))
private theorem part577 : Route 3 8 13 3 13 8 11 :=
  (Route.split 3 8 6 7 2 1 6 7 3 5 11 (Route.bc part571) (Route.bc part576))
private theorem part578 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part55 part176)
private theorem part579 : Route 2 2 13 1 3 9 1 :=
  (Route.split 2 2 6 7 1 0 1 2 4 5 1 part194 part578)
private theorem part580 : Route 2 2 13 0 4 9 2 :=
  (Route.split 2 2 6 7 0 0 2 2 4 5 2 part128 part578)
private theorem part581 : Route 2 4 13 1 18 3 3 :=
  (Route.bc (Route.split 2 13 2 2 1 0 9 9 1 2 3 (Route.bc (Route.ab part579)) (Route.bc (Route.ab part580))))
private theorem part582 : Route 4 4 13 2 6 17 6 :=
  (Route.bc (Route.split 4 13 2 2 1 1 3 3 3 3 17 (Route.bc (Route.ab part581)) (Route.bc (Route.ab part581))))
private theorem part583 : Route 4 8 13 4 12 15 12 :=
  (Route.bc (Route.split 4 13 4 4 2 2 6 6 6 6 15 (Route.bc part582) (Route.bc part582)))
private theorem part584 : Route 7 8 13 7 9 23 23 :=
  (Route.ab (Route.bc (Route.split 8 13 3 4 3 4 8 15 11 12 9 (Route.bc (Route.ab part577)) (Route.bc (Route.ab part583)))))
private theorem part585 : Route 7 13 16 14 18 46 16 :=
  (Route.split 7 13 8 8 7 7 9 9 23 23 16 (Route.bc part584) (Route.bc part584))
private theorem part586 : Route 7 16 24 27 31 29 33 :=
  (Route.split 7 16 11 13 13 14 13 18 13 16 33 (Route.bc part570) (Route.bc part585))
private theorem part587 : Route 3 4 6 1 2 5 6 :=
  (Route.split 3 4 3 3 1 0 1 1 2 3 6 (Route.bc part99) (Route.bc part326))
private theorem part588 : Route 4 6 7 2 12 14 1 :=
  (Route.split 4 6 3 4 1 1 5 7 6 8 1 (Route.bc (Route.ab part587)) (Route.bc (Route.ab part179)))
private theorem part589 : Route 4 7 11 3 23 2 13 :=
  (Route.split 4 7 5 6 1 2 11 12 1 1 13 (Route.bc part566) (Route.bc part588))
private theorem part590 : Route 7 8 11 6 7 20 24 :=
  (Route.bc (Route.split 7 11 4 4 3 3 2 5 13 11 20 (Route.bc (Route.ab part589)) (Route.bc (Route.ab part134))))
private theorem part591 : Route 7 8 24 13 16 43 17 :=
  (Route.split 7 8 11 13 6 7 7 9 20 23 17 part590 part584)
private theorem part592 : Route 6 7 9 4 30 4 10 :=
  (Route.ab (Route.bc (Route.split 7 9 3 3 2 2 2 2 5 5 30 (Route.bc (Route.ab part559)) (Route.bc (Route.ab part559)))))
private theorem part593 : Route 7 9 12 8 8 20 26 :=
  (Route.split 7 9 6 6 4 4 4 4 10 10 26 (Route.bc (Route.ab part592)) (Route.bc (Route.ab part592)))
private theorem part594 : Route 7 9 24 16 16 40 18 :=
  (Route.split 7 9 12 12 8 8 8 8 20 20 18 part593 part593)
private theorem part595 : Route 7 17 24 29 32 27 35 :=
  (Route.bc (Route.split 7 24 8 9 13 16 16 16 17 18 27 (Route.bc part591) (Route.bc part594)))
private theorem part596 : Route 7 24 33 56 63 68 0 :=
  (Route.split 7 24 16 17 27 29 31 32 33 35 0 (Route.bc part586) (Route.bc part595))
private theorem part597 : Route 3 4 6 1 3 7 4 :=
  (Route.split 3 4 2 4 0 1 2 1 2 5 4 (Route.bc (Route.ab part150)) (Route.bc part265))
private theorem part598 : Route 3 6 8 2 6 8 6 :=
  (Route.split 3 6 4 4 1 1 3 3 4 4 6 (Route.bc part597) (Route.bc part597))
private theorem part599 : Route 4 4 6 2 3 6 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 3 3 3 3 3 (Route.bc (Route.ab part415)) (Route.bc (Route.ab part415)))))
private theorem part600 : Route 4 6 8 3 5 14 5 :=
  (Route.split 4 6 4 4 1 2 2 3 8 6 5 (Route.bc part179) (Route.bc part599))
private theorem part601 : Route 6 7 8 5 22 3 11 :=
  (Route.bc (Route.split 6 8 3 4 2 3 8 14 6 5 3 (Route.bc (Route.ab part598)) (Route.bc (Route.ab part600))))
private theorem part602 : Route 6 7 8 4 25 2 12 :=
  (Route.ab (Route.bc (Route.split 7 8 3 3 2 2 1 1 6 6 25 (Route.bc (Route.ab part463)) (Route.bc (Route.ab part463)))))
private theorem part603 : Route 6 7 16 9 47 5 7 :=
  (Route.split 6 7 8 8 5 4 22 25 3 2 7 part601 part602)
private theorem part604 : Route 6 7 16 8 48 8 7 :=
  (Route.split 6 7 8 8 4 4 24 24 4 4 7 part520 part520)
private theorem part605 : Route 7 12 16 17 13 39 14 :=
  (Route.bc (Route.split 7 16 6 6 9 8 5 8 7 7 39 (Route.bc (Route.ab part603)) (Route.bc (Route.ab part604))))
private theorem part606 : Route 3 3 7 0 2 12 3 :=
  (Route.split 3 3 3 4 0 0 1 1 5 7 3 (Route.bc part93) part326)
private theorem part607 : Route 3 4 7 1 11 1 5 :=
  (Route.split 3 4 3 4 0 1 6 5 0 1 5 (Route.bc part388) part312)
private theorem part608 : Route 3 7 7 1 23 1 8 :=
  (Route.bc (Route.split 3 7 3 4 0 1 12 11 3 5 1 (Route.bc (Route.ab part606)) (Route.bc part607)))
private theorem part609 : Route 3 7 7 1 23 2 7 :=
  (Route.bc (Route.split 3 7 3 4 0 1 11 12 3 4 2 (Route.bc (Route.ab part152)) (Route.bc part110)))
private theorem part610 : Route 6 7 7 2 22 3 15 :=
  (Route.ab (Route.bc (Route.split 7 7 3 3 1 1 1 2 8 7 22 (Route.bc (Route.ab part608)) (Route.bc (Route.ab part609)))))
private theorem part611 : Route 1 3 3 0 4 1 1 :=
  (Route.split 1 3 1 2 0 0 2 2 0 1 1 (Route.bc (Route.ab part8)) (Route.bc part112))
private theorem part612 : Route 3 3 3 1 1 3 3 :=
  (Route.split 3 3 1 2 0 1 1 0 1 2 3 (Route.bc (Route.ab part611)) (Route.bc (Route.ab part7)))
private theorem part613 : Route 3 3 6 1 3 6 3 :=
  (Route.split 3 3 3 3 0 1 2 1 3 3 3 part12 part612)
private theorem part614 : Route 3 6 7 3 5 7 4 :=
  (Route.split 3 6 3 4 1 2 3 2 3 4 4 (Route.bc part613) (Route.bc part159))
private theorem part615 : Route 2 6 7 1 7 6 3 :=
  (Route.split 2 6 3 4 0 1 3 4 3 3 3 (Route.bc part170) (Route.bc part415))
private theorem part616 : Route 4 6 7 2 6 12 6 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 6 6 3 3 6 (Route.bc (Route.ab part615)) (Route.bc (Route.ab part615)))))
private theorem part617 : Route 6 7 7 5 19 3 10 :=
  (Route.bc (Route.split 6 7 3 4 3 2 7 12 4 6 3 (Route.bc (Route.ab part614)) (Route.bc (Route.ab part616))))
private theorem part618 : Route 7 7 12 7 6 25 17 :=
  (Route.split 7 7 6 6 2 5 3 3 15 10 17 (Route.bc (Route.ab part610)) (Route.bc (Route.ab part617)))
private theorem part619 : Route 3 4 6 1 1 7 5 :=
  (Route.split 3 4 2 4 0 1 0 1 3 4 5 (Route.bc (Route.ab part264)) part265)
private theorem part620 : Route 3 4 12 2 2 14 4 :=
  (Route.split 3 4 6 6 1 1 1 1 7 7 4 part619 part619)
private theorem part621 : Route 3 5 6 0 3 9 6 :=
  (Route.split 3 5 2 4 0 0 1 2 3 6 6 (Route.bc (Route.ab part17)) (Route.bc part18))
private theorem part622 : Route 3 3 5 0 4 6 3 :=
  (Route.split 3 3 2 3 0 0 2 2 2 4 3 (Route.bc (Route.ab part11)) (Route.bc part12))
private theorem part623 : Route 3 5 6 1 6 6 5 :=
  (Route.split 3 5 3 3 0 1 4 2 3 3 5 (Route.bc part622) (Route.bc part13))
private theorem part624 : Route 3 5 12 1 9 15 5 :=
  (Route.split 3 5 6 6 0 1 3 6 9 6 5 part621 part623)
private theorem part625 : Route 3 9 12 3 11 13 9 :=
  (Route.bc (Route.split 3 12 4 5 2 1 2 9 4 5 13 (Route.bc part620) (Route.bc part624)))
private theorem part626 : Route 2 4 5 0 11 2 2 :=
  (Route.split 2 4 2 3 0 0 4 7 1 1 2 (Route.bc (Route.ab part24)) (Route.bc part84))
private theorem part627 : Route 4 4 5 1 1 10 5 :=
  (Route.split 4 4 2 3 0 1 0 1 5 5 5 (Route.bc (Route.ab part174)) (Route.bc (Route.ab part312)))
private theorem part628 : Route 4 5 6 1 3 7 10 :=
  (Route.split 4 5 2 4 0 1 2 1 2 5 10 (Route.bc (Route.ab part626)) (Route.bc part627))
private theorem part629 : Route 4 6 9 2 5 18 6 :=
  (Route.split 4 6 4 5 1 1 2 3 8 10 6 (Route.bc part179) (Route.bc part628))
private theorem part630 : Route 4 9 12 4 10 12 16 :=
  (Route.split 4 9 6 6 2 2 5 5 6 6 16 (Route.bc part629) (Route.bc part629))
private theorem part631 : Route 7 9 12 7 7 25 25 :=
  (Route.ab (Route.bc (Route.split 9 12 3 4 3 4 13 12 9 16 7 (Route.bc (Route.ab part625)) (Route.bc (Route.ab part630)))))
private theorem part632 : Route 7 12 16 14 13 42 18 :=
  (Route.split 7 12 7 9 7 7 6 7 17 25 18 (Route.bc part618) (Route.bc part631))
private theorem part633 : Route 7 16 24 31 26 32 25 :=
  (Route.split 7 16 12 12 17 14 13 13 14 18 25 (Route.bc part605) (Route.bc part632))
private theorem part634 : Route 3 5 5 0 5 5 7 :=
  (Route.split 3 5 2 3 0 0 2 3 2 3 7 (Route.bc (Route.ab part43)) (Route.bc part484))
private theorem part635 : Route 3 5 9 1 8 12 4 :=
  (Route.split 3 5 4 5 1 0 3 5 5 7 4 (Route.bc part123) (Route.bc part634))
private theorem part636 : Route 3 5 7 1 5 7 6 :=
  (Route.split 3 5 3 4 0 1 3 2 3 4 6 (Route.bc part484) (Route.bc part45))
private theorem part637 : Route 3 7 9 2 8 11 6 :=
  (Route.split 3 7 4 5 1 1 3 5 5 6 6 (Route.bc part437) (Route.bc part636))
private theorem part638 : Route 3 9 12 3 16 10 10 :=
  (Route.split 3 9 5 7 1 2 8 8 4 6 10 (Route.bc part635) (Route.bc part637))
private theorem part639 : Route 2 5 6 0 5 4 5 :=
  (Route.bc (Route.split 2 6 2 3 0 0 2 3 2 3 4 (Route.bc part128) (Route.bc part170)))
private theorem part640 : Route 2 5 6 2 3 4 2 :=
  (Route.split 2 5 2 4 1 1 1 2 1 3 2 (Route.bc part127) (Route.bc part246))
private theorem part641 : Route 4 5 6 2 3 8 7 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 0 2 4 4 5 2 3 (Route.bc (Route.ab part639)) (Route.bc (Route.ab part640)))))
private theorem part642 : Route 2 4 6 0 8 2 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 4 4 2 2 2 (Route.bc (Route.ab part128)) (Route.bc (Route.ab part128))))
private theorem part643 : Route 3 4 6 1 7 4 4 :=
  (Route.split 3 4 2 4 0 1 2 5 2 2 4 (Route.bc (Route.ab part150)) part89)
private theorem part644 : Route 4 5 6 1 6 7 8 :=
  (Route.bc (Route.split 4 6 2 3 0 1 2 4 4 4 7 (Route.bc (Route.ab part642)) (Route.bc (Route.ab part643))))
private theorem part645 : Route 4 5 12 3 9 15 6 :=
  (Route.split 4 5 6 6 2 1 3 6 8 7 6 part641 part644)
private theorem part646 : Route 4 9 12 5 14 13 12 :=
  (Route.bc (Route.split 4 12 4 5 2 3 5 9 6 6 13 (Route.bc part501) (Route.bc part645)))
private theorem part647 : Route 7 9 12 8 11 23 22 :=
  (Route.ab (Route.bc (Route.split 9 12 3 4 3 5 10 13 10 12 11 (Route.bc (Route.ab part638)) (Route.bc (Route.ab part646)))))
private theorem part648 : Route 7 12 17 15 17 44 16 :=
  (Route.split 7 12 8 9 7 8 6 11 22 22 16 (Route.bc part479) (Route.bc part647))
private theorem part649 : Route 7 8 12 10 6 22 17 :=
  (Route.split 7 8 6 6 5 5 3 3 11 11 17 (Route.bc (Route.ab part601)) (Route.bc (Route.ab part601)))
private theorem part650 : Route 7 12 17 17 13 42 15 :=
  (Route.split 7 12 8 9 10 7 6 7 17 25 15 (Route.bc part649) (Route.bc part631))
private theorem part651 : Route 7 17 24 32 30 31 27 :=
  (Route.split 7 17 12 12 15 17 17 13 16 15 27 (Route.bc part648) (Route.bc part650))
private theorem part652 : Route 7 24 33 63 56 52 0 :=
  (Route.split 7 24 16 17 31 32 26 30 25 27 0 (Route.bc part633) (Route.bc part651))
private theorem part653 : Route 14 24 33 119 0 120 0 :=
  (Route.ab (Route.bc (Route.split 24 33 7 7 56 63 68 52 0 0 0 (Route.bc (Route.ab part596)) (Route.bc (Route.ab part652)))))
private theorem part654 : Route 14 33 48 239 0 0 0 :=
  (Route.split 14 33 24 24 120 119 0 0 0 0 0 (Route.bc part565) (Route.bc part653))
theorem route_14_33_48 : Route 14 33 48 239 0 0 0 := part654
private theorem part655 : Route 3 3 4 0 4 4 3 :=
  (Route.split 3 3 2 2 0 0 2 2 2 2 3 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part11)))
private theorem part656 : Route 3 4 5 1 5 5 3 :=
  (Route.split 3 4 2 3 1 0 1 4 2 3 3 (Route.bc (Route.ab part107)) (Route.bc part655))
private theorem part657 : Route 3 5 5 1 3 5 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 1 2 3 3 5 (Route.bc (Route.ab part17)) (Route.bc part13)))
private theorem part658 : Route 3 5 9 2 8 9 4 :=
  (Route.split 3 5 4 5 1 1 5 3 3 6 4 (Route.bc part656) (Route.bc part657))
private theorem part659 : Route 4 4 5 0 4 11 4 :=
  (Route.bc (Route.split 4 5 2 2 0 0 2 2 2 2 11 (Route.bc (Route.ab part626)) (Route.bc (Route.ab part626))))
private theorem part660 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part23 part60)
private theorem part661 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part130) (Route.bc part660)))
private theorem part662 : Route 4 5 5 2 4 3 9 :=
  (Route.bc (Route.split 4 5 2 3 1 1 2 2 3 6 3 (Route.bc (Route.ab part661)) (Route.bc (Route.ab part85))))
private theorem part663 : Route 4 5 9 2 8 7 9 :=
  (Route.split 4 5 4 5 0 2 4 4 4 3 9 (Route.bc part659) part662)
private theorem part664 : Route 5 7 9 4 16 6 13 :=
  (Route.bc (Route.split 5 9 3 4 2 2 9 7 4 9 6 (Route.bc (Route.ab part658)) (Route.bc (Route.ab part663))))
private theorem part665 : Route 3 4 6 2 2 8 2 :=
  (Route.split 3 4 3 3 1 1 1 1 4 4 2 (Route.bc part108) (Route.bc part108))
private theorem part666 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 2 4 0 1 4 5 0 1 1 (Route.bc (Route.ab part42)) part80)
private theorem part667 : Route 3 3 6 0 4 10 2 :=
  (Route.split 3 3 3 3 0 0 1 3 6 4 2 (Route.bc part76) (Route.bc (Route.ab part12)))
private theorem part668 : Route 3 5 6 1 5 9 3 :=
  (Route.bc (Route.split 3 6 2 3 1 0 1 4 1 2 9 (Route.bc (Route.ab part666)) (Route.bc part667)))
private theorem part669 : Route 3 6 9 3 7 5 7 :=
  (Route.split 3 6 4 5 2 1 2 5 2 3 7 (Route.bc part665) (Route.bc part668))
private theorem part670 : Route 2 3 6 0 3 6 2 :=
  (Route.split 2 3 2 4 0 0 1 2 2 4 2 (Route.bc part55) part427)
private theorem part671 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part55) part61)
private theorem part672 : Route 2 6 6 1 6 3 5 :=
  (Route.split 2 6 3 3 0 1 3 3 2 1 5 (Route.bc part670) (Route.bc part671))
private theorem part673 : Route 2 6 9 1 9 5 5 :=
  (Route.split 2 6 3 6 0 1 3 6 2 3 5 (Route.bc part670) part672)
private theorem part674 : Route 4 6 9 2 8 10 10 :=
  (Route.ab (Route.bc (Route.split 6 9 2 2 1 1 5 5 5 5 8 (Route.bc (Route.ab part673)) (Route.bc (Route.ab part673)))))
private theorem part675 : Route 6 7 9 5 15 5 17 :=
  (Route.bc (Route.split 6 9 3 4 3 2 5 10 7 10 5 (Route.bc (Route.ab part669)) (Route.bc (Route.ab part674))))
private theorem part676 : Route 7 9 11 9 11 30 11 :=
  (Route.split 7 9 5 6 4 5 6 5 13 17 11 (Route.bc (Route.ab part664)) (Route.bc (Route.ab part675)))
private theorem part677 : Route 2 4 6 1 12 2 1 :=
  (Route.split 2 4 3 3 0 1 7 5 1 1 1 (Route.bc part84) (Route.bc part80))
private theorem part678 : Route 2 4 11 1 23 4 1 :=
  (Route.split 2 4 5 6 0 1 11 12 2 2 1 part626 part677)
private theorem part679 : Route 4 4 11 2 8 22 2 :=
  (Route.bc (Route.split 4 11 2 2 1 1 4 4 1 1 22 (Route.bc (Route.ab part678)) (Route.bc (Route.ab part678))))
private theorem part680 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part130) (Route.bc part163)))
private theorem part681 : Route 4 5 5 2 4 4 8 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 1 1 2 2 4 4 4 (Route.bc (Route.ab part680)) (Route.bc (Route.ab part680)))))
private theorem part682 : Route 2 4 6 0 14 2 2 :=
  (Route.split 2 4 3 3 0 0 7 7 1 1 2 (Route.bc part84) (Route.bc part84))
private theorem part683 : Route 3 4 6 1 13 1 3 :=
  (Route.split 3 4 2 4 0 1 4 9 1 0 3 (Route.bc (Route.ab part56)) part36)
private theorem part684 : Route 4 5 6 1 3 13 5 :=
  (Route.bc (Route.split 4 6 2 3 0 1 2 1 2 3 13 (Route.bc (Route.ab part682)) (Route.bc (Route.ab part683))))
private theorem part685 : Route 4 5 11 3 7 21 3 :=
  (Route.split 4 5 5 6 2 1 4 3 8 13 3 (Route.bc part681) part684)
private theorem part686 : Route 4 9 11 5 15 19 5 :=
  (Route.bc (Route.split 4 11 4 5 2 3 8 7 2 3 19 (Route.bc part679) (Route.bc part685)))
private theorem part687 : Route 4 5 9 3 5 8 8 :=
  (Route.split 4 5 4 5 1 2 1 4 5 3 8 (Route.bc part627) part662)
private theorem part688 : Route 2 2 6 0 3 6 1 :=
  (Route.split 2 2 2 4 0 0 1 2 2 4 1 (Route.bc part23) part24)
private theorem part689 : Route 2 4 6 0 12 3 2 :=
  (Route.bc (Route.split 2 6 2 2 0 0 6 6 1 1 3 (Route.bc (Route.ab part688)) (Route.bc (Route.ab part688))))
private theorem part690 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part24)) (Route.bc (Route.ab part172))))
private theorem part691 : Route 2 4 6 1 11 1 2 :=
  (Route.split 2 4 2 4 0 1 5 6 0 1 2 (Route.bc (Route.ab part34)) part690)
private theorem part692 : Route 4 4 6 1 4 11 4 :=
  (Route.bc (Route.split 4 6 2 2 0 1 3 1 2 2 11 (Route.bc (Route.ab part689)) (Route.bc (Route.ab part691))))
private theorem part693 : Route 2 5 6 1 6 5 2 :=
  (Route.split 2 5 3 3 0 1 3 3 3 2 2 (Route.bc part21) (Route.bc part163))
private theorem part694 : Route 4 5 6 2 5 10 4 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 5 5 2 2 5 (Route.bc (Route.ab part693)) (Route.bc (Route.ab part693)))))
private theorem part695 : Route 4 6 9 3 9 8 9 :=
  (Route.split 4 6 4 5 1 2 4 5 4 4 9 (Route.bc part692) (Route.bc part694))
private theorem part696 : Route 4 9 11 6 14 17 5 :=
  (Route.split 4 9 5 6 3 3 5 9 8 9 5 (Route.bc part687) (Route.bc part695))
private theorem part697 : Route 8 9 11 11 9 36 10 :=
  (Route.ab (Route.bc (Route.split 9 11 4 4 5 6 19 17 5 5 9 (Route.bc (Route.ab part686)) (Route.bc (Route.ab part696)))))
private theorem part698 : Route 9 11 15 20 66 21 0 :=
  (Route.split 9 11 7 8 9 11 30 36 11 10 0 (Route.bc (Route.ab part676)) (Route.bc (Route.ab part697)))
private theorem part699 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part55)) part75)
private theorem part700 : Route 3 5 5 0 5 4 8 :=
  (Route.split 3 5 2 3 0 0 3 2 1 3 8 (Route.bc (Route.ab part699)) (Route.bc part551))
private theorem part701 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part25 part8)
private theorem part702 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part701) (Route.bc part701)))
private theorem part703 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part701) (Route.bc part702)))
private theorem part704 : Route 1 5 5 0 5 0 4 :=
  (Route.split 1 5 2 3 0 0 2 3 0 0 4 (Route.bc part702) (Route.bc part703))
private theorem part705 : Route 2 5 5 0 5 0 8 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 0 4 4 5 (Route.bc (Route.ab part704)) (Route.bc (Route.ab part704)))))
private theorem part706 : Route 2 5 5 0 5 4 4 :=
  (Route.ab (Route.bc (Route.split 5 5 1 1 0 0 0 4 4 0 5 (Route.bc (Route.ab part704)) (Route.bc (Route.ab (Route.bc part704))))))
private theorem part707 : Route 4 5 5 0 5 4 12 :=
  (Route.ab (Route.bc (Route.split 5 5 2 2 0 0 0 4 8 4 5 (Route.bc (Route.ab part705)) (Route.bc (Route.ab part706)))))
private theorem part708 : Route 5 5 7 0 8 20 5 :=
  (Route.split 5 5 3 4 0 0 4 4 8 12 5 (Route.bc (Route.ab part700)) (Route.bc (Route.ab part707)))
private theorem part709 : Route 2 5 8 2 12 6 0 :=
  (Route.split 2 5 4 4 1 1 6 6 3 3 0 (Route.bc part192) (Route.bc part192))
private theorem part710 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part8)) (Route.bc part5))
private theorem part711 : Route 3 3 5 2 1 3 3 :=
  (Route.split 3 3 1 4 1 1 0 1 0 3 3 (Route.bc (Route.ab part710)) part108)
private theorem part712 : Route 3 5 5 2 6 1 6 :=
  (Route.bc (Route.split 3 5 2 3 0 2 3 3 3 3 1 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part711))))
private theorem part713 : Route 3 5 8 3 11 9 0 :=
  (Route.split 3 5 3 5 1 2 5 6 3 6 0 (Route.bc (Route.ab part13)) (Route.bc part712))
private theorem part714 : Route 5 5 8 5 9 15 0 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 2 3 6 9 0 0 9 (Route.bc (Route.ab part709)) (Route.bc (Route.ab part713)))))
private theorem part715 : Route 5 5 15 5 17 35 0 :=
  (Route.split 5 5 7 8 0 5 8 9 20 15 0 part708 part714)
private theorem part716 : Route 3 5 8 1 10 12 2 :=
  (Route.split 3 5 4 4 0 1 6 4 6 6 2 (Route.bc part22) (Route.bc part85))
private theorem part717 : Route 3 5 15 3 19 21 0 :=
  (Route.split 3 5 7 8 2 1 9 10 9 12 0 part295 part716)
private theorem part718 : Route 2 3 7 1 10 2 1 :=
  (Route.split 2 3 3 4 0 1 5 5 1 1 1 part234 part80)
private theorem part719 : Route 3 3 7 1 5 10 1 :=
  (Route.split 3 3 3 4 0 1 3 2 4 6 1 (Route.bc (Route.ab part12)) part62)
private theorem part720 : Route 3 5 7 2 7 9 2 :=
  (Route.bc (Route.split 3 7 2 3 1 1 2 5 1 1 9 (Route.bc (Route.ab part718)) (Route.bc part719)))
private theorem part721 : Route 2 3 5 0 4 3 3 :=
  (Route.split 2 3 2 3 0 0 2 2 1 2 3 (Route.bc part190) part407)
private theorem part722 : Route 3 4 5 1 5 3 5 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 2 3 2 3 (Route.bc (Route.ab part721)) (Route.bc (Route.ab part163))))
private theorem part723 : Route 3 5 8 2 11 9 2 :=
  (Route.split 3 5 4 4 1 1 6 5 4 5 2 (Route.bc part164) (Route.bc part722))
private theorem part724 : Route 3 5 15 4 18 18 0 :=
  (Route.split 3 5 7 8 2 2 7 11 9 9 0 part720 part723)
private theorem part725 : Route 5 6 15 7 39 15 0 :=
  (Route.bc (Route.split 5 15 3 3 3 4 21 18 0 0 15 (Route.bc (Route.ab part717)) (Route.bc (Route.ab part724))))
private theorem part726 : Route 5 11 15 12 74 10 0 :=
  (Route.bc (Route.split 5 15 5 6 5 7 35 39 0 0 10 (Route.bc (Route.ab part715)) (Route.bc part725)))
private theorem part727 : Route 2 5 7 1 7 6 2 :=
  (Route.split 2 5 3 4 0 1 3 4 3 3 2 (Route.bc part21) (Route.bc part661))
private theorem part728 : Route 2 4 5 1 9 2 1 :=
  (Route.split 2 4 2 3 0 1 4 5 1 1 1 (Route.bc (Route.ab part24)) (Route.bc part80))
private theorem part729 : Route 2 5 8 2 13 4 1 :=
  (Route.split 2 5 4 4 1 1 4 9 3 1 1 (Route.bc part661) (Route.bc part728))
private theorem part730 : Route 2 5 15 3 20 10 0 :=
  (Route.split 2 5 7 8 1 2 7 13 6 4 0 part727 part729)
private theorem part731 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part377) (Route.bc part377)))
private theorem part732 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part377) (Route.bc part731)))
private theorem part733 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part55)) (Route.bc part7))
private theorem part734 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part732)) (Route.bc (Route.ab part733)))))
private theorem part735 : Route 3 5 5 1 8 1 7 :=
  (Route.split 3 5 2 3 0 1 3 5 1 0 7 (Route.bc (Route.ab part699)) (Route.bc part734))
private theorem part736 : Route 3 5 8 1 11 13 1 :=
  (Route.split 3 5 3 5 0 1 3 8 6 7 1 (Route.bc (Route.ab part77)) (Route.bc part735))
private theorem part737 : Route 3 5 15 2 21 24 0 :=
  (Route.split 3 5 7 8 1 1 10 11 11 13 0 part83 part736)
private theorem part738 : Route 5 5 15 5 18 34 0 :=
  (Route.ab (Route.bc (Route.split 5 15 2 3 3 2 10 24 0 0 18 (Route.bc (Route.ab part730)) (Route.bc (Route.ab part737)))))
private theorem part739 : Route 3 4 5 2 4 2 4 :=
  (Route.bc (Route.split 3 5 2 2 1 1 2 2 2 2 2 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part163))))
private theorem part740 : Route 3 4 5 0 6 2 7 :=
  (Route.split 3 4 2 3 0 0 2 4 1 1 7 (Route.bc (Route.ab part84)) (Route.bc part57))
private theorem part741 : Route 4 5 6 2 4 11 4 :=
  (Route.split 4 5 3 3 2 0 2 2 4 7 4 (Route.bc (Route.ab part739)) (Route.bc (Route.ab part740)))
private theorem part742 : Route 5 6 7 3 20 7 3 :=
  (Route.split 5 6 3 4 1 2 9 11 3 4 3 (Route.bc (Route.ab part668)) (Route.bc (Route.ab part741)))
private theorem part743 : Route 3 5 5 1 8 2 6 :=
  (Route.bc (Route.split 3 5 2 3 0 1 3 5 3 3 2 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part13))))
private theorem part744 : Route 5 5 6 2 4 12 7 :=
  (Route.split 5 5 3 3 1 1 2 2 6 6 7 (Route.bc (Route.ab part743)) (Route.bc (Route.ab part743)))
private theorem part745 : Route 5 6 8 3 21 10 3 :=
  (Route.split 5 6 3 5 1 2 9 12 3 7 3 (Route.bc (Route.ab part668)) (Route.bc (Route.ab part744)))
private theorem part746 : Route 5 6 15 6 41 17 0 :=
  (Route.split 5 6 7 8 3 3 20 21 7 10 0 part742 part745)
private theorem part747 : Route 5 11 15 11 75 12 0 :=
  (Route.bc (Route.split 5 15 5 6 5 6 34 41 0 0 12 (Route.bc (Route.ab part738)) (Route.bc part746)))
private theorem part748 : Route 10 11 15 23 63 22 0 :=
  (Route.ab (Route.bc (Route.split 11 15 5 5 12 11 10 12 0 0 63 (Route.bc (Route.ab part726)) (Route.bc (Route.ab part747)))))
private theorem part749 : Route 11 15 19 43 43 0 43 :=
  (Route.split 11 15 9 10 20 23 21 22 0 0 43 (Route.bc (Route.ab part698)) (Route.bc (Route.ab part748)))
private theorem part750 : Route 15 19 22 86 0 86 0 :=
  (Route.split 15 19 11 11 43 43 0 0 43 43 0 (Route.bc (Route.ab part749)) (Route.bc (Route.ab part749)))
private theorem part751 : Route 15 22 38 172 0 0 0 :=
  (Route.split 15 22 19 19 86 86 0 0 0 0 0 (Route.bc part750) (Route.bc part750))
theorem route_15_22_38 : Route 15 22 38 172 0 0 0 := part751
private theorem part752 : Route 5 6 7 3 20 8 2 :=
  (Route.bc (Route.split 5 7 3 3 2 1 9 11 1 1 8 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part83))))
private theorem part753 : Route 3 4 6 0 12 3 4 :=
  (Route.bc (Route.split 3 6 2 2 0 0 6 6 2 2 3 (Route.bc (Route.ab part670)) (Route.bc (Route.ab part670))))
private theorem part754 : Route 4 5 6 1 4 11 6 :=
  (Route.bc (Route.split 4 6 2 3 1 0 1 3 2 4 11 (Route.bc (Route.ab part691)) (Route.bc (Route.ab part753))))
private theorem part755 : Route 5 6 8 2 22 12 3 :=
  (Route.split 5 6 4 4 1 1 11 11 6 6 3 (Route.bc (Route.ab part754)) (Route.bc (Route.ab part754)))
private theorem part756 : Route 5 6 15 5 42 20 0 :=
  (Route.split 5 6 7 8 3 2 20 22 8 12 0 part752 part755)
private theorem part757 : Route 6 10 15 11 37 36 0 :=
  (Route.bc (Route.split 6 15 5 5 6 5 17 20 0 0 36 (Route.bc (Route.ab part746)) (Route.bc (Route.ab part756))))
private theorem part758 : Route 6 10 15 12 34 35 0 :=
  (Route.bc (Route.split 6 15 5 5 6 6 17 17 0 0 35 (Route.bc (Route.ab part746)) (Route.bc (Route.ab part746))))
private theorem part759 : Route 6 15 20 23 71 0 24 :=
  (Route.split 6 15 10 10 11 12 37 34 0 0 24 (Route.bc part757) (Route.bc part758))
private theorem part760 : Route 3 3 5 0 3 4 5 :=
  (Route.split 3 3 2 3 0 0 2 1 1 3 5 (Route.bc (Route.ab (Route.bc part234))) part93)
private theorem part761 : Route 3 5 7 1 10 10 2 :=
  (Route.split 3 5 3 4 0 1 4 6 5 5 2 (Route.bc (Route.ab part760)) (Route.bc part239))
private theorem part762 : Route 1 2 3 1 1 0 1 :=
  (Route.bc (Route.split 1 3 1 1 1 0 1 0 0 1 0 (Route.bc (Route.ab part95)) (Route.bc part52)))
private theorem part763 : Route 2 3 3 1 1 1 3 :=
  (Route.bc (Route.split 2 3 1 2 1 0 0 1 1 2 1 (Route.bc (Route.ab part762)) (Route.bc part55)))
private theorem part764 : Route 2 3 5 1 2 2 3 :=
  (Route.split 2 3 2 3 0 1 1 1 1 1 3 (Route.bc part200) part763)
private theorem part765 : Route 3 4 5 1 5 2 6 :=
  (Route.bc (Route.split 3 5 2 2 1 0 2 3 3 3 2 (Route.bc (Route.ab part764)) (Route.bc (Route.ab part21))))
private theorem part766 : Route 3 5 8 2 11 11 1 :=
  (Route.split 3 5 4 4 1 1 5 6 6 5 1 (Route.bc part765) (Route.bc part239))
private theorem part767 : Route 3 5 15 3 21 21 0 :=
  (Route.split 3 5 7 8 1 2 10 11 10 11 0 part761 part766)
private theorem part768 : Route 3 5 8 2 10 11 1 :=
  (Route.split 3 5 4 4 1 1 6 4 5 6 1 (Route.bc part239) (Route.bc part85))
private theorem part769 : Route 3 5 15 3 21 20 0 :=
  (Route.split 3 5 7 8 1 2 11 10 9 11 0 part185 part768)
private theorem part770 : Route 5 6 15 6 41 18 0 :=
  (Route.bc (Route.split 5 15 3 3 3 3 21 20 0 0 18 (Route.bc (Route.ab part767)) (Route.bc (Route.ab part769))))
private theorem part771 : Route 6 10 15 12 35 35 0 :=
  (Route.bc (Route.split 6 15 5 5 6 6 18 17 0 0 35 (Route.bc (Route.ab part770)) (Route.bc (Route.ab part746))))
private theorem part772 : Route 6 15 20 24 70 0 23 :=
  (Route.split 6 15 10 10 12 12 35 35 0 0 23 (Route.bc part771) (Route.bc part771))
private theorem part773 : Route 6 15 40 47 141 0 0 :=
  (Route.split 6 15 20 20 23 24 71 70 0 0 0 part759 part772)
private theorem part774 : Route 12 15 40 94 94 0 0 :=
  (Route.ab (Route.bc (Route.split 15 40 6 6 47 47 0 0 0 0 94 (Route.bc (Route.ab part773)) (Route.bc (Route.ab part773)))))
private theorem part775 : Route 15 24 40 188 0 0 0 :=
  (Route.bc (Route.split 15 40 12 12 94 94 0 0 0 0 0 (Route.bc (Route.ab part774)) (Route.bc (Route.ab part774))))
theorem route_15_24_40 : Route 15 24 40 188 0 0 0 := part775
private theorem part776 : Route 3 6 7 2 20 4 2 :=
  (Route.bc (Route.split 3 7 3 3 1 1 10 10 1 1 4 (Route.bc (Route.ab part719)) (Route.bc (Route.ab part719))))
private theorem part777 : Route 3 3 7 0 7 12 1 :=
  (Route.split 3 3 3 4 0 0 3 4 5 7 1 (Route.bc (Route.ab part93)) part57)
private theorem part778 : Route 3 6 7 1 21 6 2 :=
  (Route.bc (Route.split 3 7 3 3 1 0 9 12 1 1 6 (Route.bc (Route.ab part184)) (Route.bc (Route.ab part777))))
private theorem part779 : Route 6 6 7 3 10 19 4 :=
  (Route.bc (Route.split 6 7 3 3 2 1 4 6 2 2 19 (Route.bc (Route.ab part776)) (Route.bc (Route.ab part778))))
private theorem part780 : Route 4 6 6 2 5 6 10 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 1 1 3 3 5 5 5 (Route.bc (Route.ab part672)) (Route.bc (Route.ab part672)))))
private theorem part781 : Route 2 2 6 0 3 3 2 :=
  (Route.split 2 2 3 3 0 0 1 2 2 1 2 part55 (Route.ab part55))
private theorem part782 : Route 2 4 6 1 6 2 3 :=
  (Route.bc (Route.split 2 6 2 2 1 0 3 3 1 2 2 (Route.bc (Route.ab part414)) (Route.bc part781)))
private theorem part783 : Route 4 6 6 2 5 5 11 :=
  (Route.bc (Route.split 4 6 2 4 1 1 2 3 3 8 5 (Route.bc (Route.ab part782)) (Route.bc part70)))
private theorem part784 : Route 6 6 8 4 11 21 3 :=
  (Route.split 6 6 4 4 2 2 6 5 10 11 3 (Route.bc (Route.ab part780)) (Route.bc (Route.ab part783)))
private theorem part785 : Route 6 6 15 7 21 40 0 :=
  (Route.split 6 6 7 8 3 4 10 11 19 21 0 part779 part784)
private theorem part786 : Route 6 11 15 12 41 35 0 :=
  (Route.bc (Route.split 6 15 5 6 5 7 20 21 0 0 35 (Route.bc (Route.ab part756)) (Route.bc part785)))
private theorem part787 : Route 6 15 21 23 78 0 24 :=
  (Route.split 6 15 10 11 11 12 37 41 0 0 24 (Route.bc part757) (Route.bc part786))
private theorem part788 : Route 3 6 7 3 5 8 3 :=
  (Route.split 3 6 3 4 0 3 2 3 5 3 3 (Route.bc part250) (Route.bc part398))
private theorem part789 : Route 6 7 7 5 20 3 9 :=
  (Route.bc (Route.split 6 7 3 4 3 2 8 12 3 6 3 (Route.bc (Route.ab part788)) (Route.bc (Route.ab part616))))
private theorem part790 : Route 7 7 11 8 6 18 17 :=
  (Route.split 7 7 5 6 3 5 3 3 9 9 17 (Route.bc (Route.ab part186)) (Route.bc (Route.ab part789)))
private theorem part791 : Route 7 7 21 14 14 34 11 :=
  (Route.split 7 7 10 11 6 8 8 6 16 18 11 part305 part790)
private theorem part792 : Route 4 7 9 3 9 9 11 :=
  (Route.split 4 7 3 6 1 2 3 6 3 6 11 (Route.bc (Route.ab part117)) (Route.bc part616))
private theorem part793 : Route 4 7 12 4 12 12 10 :=
  (Route.split 4 7 6 6 2 2 6 6 6 6 10 (Route.bc part616) (Route.bc part616))
private theorem part794 : Route 4 7 21 7 21 21 7 :=
  (Route.split 4 7 9 12 3 4 9 12 9 12 7 part792 part793)
private theorem part795 : Route 4 7 10 3 10 9 12 :=
  (Route.split 4 7 5 5 1 2 7 3 4 5 12 (Route.bc part318) (Route.bc part166))
private theorem part796 : Route 4 6 7 2 8 13 4 :=
  (Route.bc (Route.split 4 7 3 3 1 1 4 4 2 2 13 (Route.bc (Route.ab part317)) (Route.bc (Route.ab part317))))
private theorem part797 : Route 4 7 11 4 11 9 11 :=
  (Route.split 4 7 5 6 2 2 3 8 5 4 11 (Route.bc part166) (Route.bc part796))
private theorem part798 : Route 4 7 21 7 21 18 8 :=
  (Route.split 4 7 10 11 3 4 10 11 9 9 8 part795 part797)
private theorem part799 : Route 7 8 21 14 39 14 15 :=
  (Route.bc (Route.split 7 21 4 4 7 7 21 18 7 8 14 (Route.bc (Route.ab part794)) (Route.bc (Route.ab part798))))
private theorem part800 : Route 7 15 21 28 73 0 26 :=
  (Route.bc (Route.split 7 21 7 8 14 14 34 39 11 15 0 (Route.bc (Route.ab part791)) (Route.bc part799)))
private theorem part801 : Route 13 15 21 51 50 0 50 :=
  (Route.ab (Route.bc (Route.split 15 21 6 7 23 28 0 0 24 26 50 (Route.bc (Route.ab part787)) (Route.bc (Route.ab part800)))))
private theorem part802 : Route 1 1 4 0 2 2 0 :=
  (Route.split 1 1 2 2 0 0 1 1 1 1 0 part1 part1)
private theorem part803 : Route 1 1 7 0 3 4 0 :=
  (Route.split 1 1 3 4 0 0 1 2 2 2 0 part8 part802)
private theorem part804 : Route 1 2 7 0 6 4 0 :=
  (Route.bc (Route.split 1 7 1 1 0 0 3 3 0 0 4 (Route.bc part803) (Route.bc part803)))
private theorem part805 : Route 1 3 7 0 9 4 0 :=
  (Route.split 1 3 3 4 0 0 3 6 2 2 0 (Route.bc part10) part79)
private theorem part806 : Route 1 5 7 0 15 4 0 :=
  (Route.bc (Route.split 1 7 2 3 0 0 6 9 0 0 4 (Route.bc part804) (Route.bc part805)))
private theorem part807 : Route 2 2 5 1 0 4 1 :=
  (Route.split 2 2 2 3 0 1 0 0 2 2 1 part175 part106)
private theorem part808 : Route 2 4 5 1 8 0 3 :=
  (Route.bc (Route.split 2 5 2 2 1 0 4 4 1 2 0 (Route.bc (Route.ab part807)) (Route.bc (Route.ab part245))))
private theorem part809 : Route 2 5 7 1 14 6 0 :=
  (Route.split 2 5 3 4 0 1 6 8 3 3 0 (Route.bc part17) (Route.bc part808))
private theorem part810 : Route 3 5 7 1 14 10 0 :=
  (Route.ab (Route.bc (Route.split 5 7 1 2 0 1 4 6 0 0 14 (Route.bc (Route.ab part806)) (Route.bc (Route.ab part809)))))
private theorem part811 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part9)) (Route.bc part60))
private theorem part812 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part811)) part12)
private theorem part813 : Route 3 4 5 0 3 4 7 :=
  (Route.split 3 4 2 3 0 0 2 1 1 3 7 (Route.bc (Route.ab part84)) (Route.bc part326))
private theorem part814 : Route 3 5 7 1 7 10 3 :=
  (Route.split 3 5 3 4 1 0 4 3 3 7 3 (Route.bc (Route.ab part812)) (Route.bc part813))
private theorem part815 : Route 3 7 10 2 21 3 9 :=
  (Route.split 3 7 5 5 1 1 14 7 0 3 9 (Route.bc part810) (Route.bc part814))
private theorem part816 : Route 3 5 7 1 12 10 1 :=
  (Route.split 3 5 3 4 0 1 5 7 5 5 1 (Route.bc (Route.ab part235)) (Route.bc part82))
private theorem part817 : Route 3 6 7 2 10 9 2 :=
  (Route.bc (Route.split 3 7 3 3 1 1 5 5 1 1 9 (Route.bc part719) (Route.bc part719)))
private theorem part818 : Route 3 7 11 3 22 3 8 :=
  (Route.split 3 7 5 6 1 2 12 10 1 2 8 (Route.bc part816) (Route.bc part817))
private theorem part819 : Route 3 7 21 5 43 6 6 :=
  (Route.split 3 7 10 11 2 3 21 22 3 3 6 part815 part818)
private theorem part820 : Route 6 7 21 10 38 12 12 :=
  (Route.ab (Route.bc (Route.split 7 21 3 3 5 5 6 6 6 6 38 (Route.bc (Route.ab part819)) (Route.bc (Route.ab part819)))))
private theorem part821 : Route 7 13 21 24 26 24 23 :=
  (Route.bc (Route.split 7 21 6 7 10 14 12 14 12 11 24 (Route.bc (Route.ab part820)) (Route.bc part791)))
private theorem part822 : Route 4 9 13 5 18 22 6 :=
  (Route.split 4 9 6 7 3 2 9 9 9 13 6 (Route.bc part695) (Route.bc part319))
private theorem part823 : Route 2 4 6 0 13 1 3 :=
  (Route.split 2 4 2 4 0 0 5 8 0 1 3 (Route.bc (Route.ab part34)) part292)
private theorem part824 : Route 2 4 6 2 11 0 1 :=
  (Route.split 2 4 2 4 1 1 3 8 0 0 1 (Route.bc (Route.ab part64)) part65)
private theorem part825 : Route 4 4 6 2 1 11 4 :=
  (Route.bc (Route.split 4 6 2 2 2 0 0 1 1 3 11 (Route.bc (Route.ab part824)) (Route.bc (Route.ab part823))))
private theorem part826 : Route 4 6 6 2 2 7 11 :=
  (Route.split 4 6 2 4 0 2 1 1 3 4 11 (Route.bc (Route.ab part823)) (Route.bc part825))
private theorem part827 : Route 4 6 12 4 7 12 9 :=
  (Route.split 4 6 6 6 2 2 5 2 5 7 9 part783 part826)
private theorem part828 : Route 4 12 13 8 19 19 8 :=
  (Route.split 4 12 6 7 4 4 7 12 9 10 8 (Route.bc part827) (Route.bc part793))
private theorem part829 : Route 4 13 21 13 37 14 14 :=
  (Route.split 4 13 9 12 5 8 18 19 6 8 14 (Route.bc part822) (Route.bc part828))
private theorem part830 : Route 8 13 21 26 24 28 28 :=
  (Route.ab (Route.bc (Route.split 13 21 4 4 13 13 14 14 14 14 24 (Route.bc (Route.ab part829)) (Route.bc (Route.ab part829)))))
private theorem part831 : Route 13 15 21 50 52 0 51 :=
  (Route.bc (Route.split 13 21 7 8 24 26 24 28 23 28 0 (Route.bc (Route.ab part821)) (Route.bc (Route.ab part830))))
private theorem part832 : Route 13 15 42 101 102 0 0 :=
  (Route.split 13 15 21 21 51 50 50 52 0 0 0 part801 part831)
private theorem part833 : Route 5 7 13 6 42 6 5 :=
  (Route.split 5 7 6 7 3 3 20 22 2 4 5 (Route.bc part752) part92)
private theorem part834 : Route 2 4 7 0 17 2 2 :=
  (Route.split 2 4 3 4 0 0 7 10 1 1 2 (Route.bc part84) part29)
private theorem part835 : Route 3 3 4 0 3 7 2 :=
  (Route.split 3 3 2 2 0 0 2 1 3 4 2 (Route.bc (Route.ab part407)) (Route.bc (Route.ab part201)))
private theorem part836 : Route 3 4 7 1 16 3 2 :=
  (Route.split 3 4 3 4 0 1 7 9 2 1 2 (Route.bc (Route.ab part835)) part136)
private theorem part837 : Route 4 5 7 1 5 16 4 :=
  (Route.bc (Route.split 4 7 2 3 0 1 2 3 2 2 16 (Route.bc (Route.ab part834)) (Route.bc (Route.ab part836))))
private theorem part838 : Route 2 4 5 0 4 3 4 :=
  (Route.bc (Route.split 2 5 2 2 0 0 2 2 2 2 3 (Route.bc part130) (Route.bc part130)))
private theorem part839 : Route 2 3 4 1 2 2 2 :=
  (Route.split 2 3 2 2 1 0 0 2 1 1 2 (Route.bc part106) (Route.bc part190))
private theorem part840 : Route 2 4 5 1 3 4 2 :=
  (Route.split 2 4 2 3 0 1 1 2 2 2 2 (Route.bc part176) (Route.bc part839))
private theorem part841 : Route 4 4 5 1 3 7 6 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 3 4 4 2 3 (Route.bc (Route.ab part838)) (Route.bc (Route.ab part840)))))
private theorem part842 : Route 4 5 7 2 4 11 6 :=
  (Route.split 4 5 3 4 1 1 1 3 5 6 6 (Route.bc (Route.ab part82)) (Route.bc part841))
private theorem part843 : Route 5 7 8 3 27 10 3 :=
  (Route.split 5 7 4 4 1 2 16 11 4 6 3 (Route.bc (Route.ab part837)) (Route.bc (Route.ab part842)))
private theorem part844 : Route 5 8 13 6 48 6 7 :=
  (Route.split 5 8 6 7 3 3 21 27 3 3 7 (Route.bc part745) (Route.bc part843))
private theorem part845 : Route 5 13 15 12 90 12 0 :=
  (Route.split 5 13 7 8 6 6 42 48 5 7 0 (Route.bc part833) (Route.bc part844))
private theorem part846 : Route 10 13 15 24 78 24 0 :=
  (Route.ab (Route.bc (Route.split 13 15 5 5 12 12 12 12 0 0 78 (Route.bc (Route.ab part845)) (Route.bc (Route.ab part845)))))
private theorem part847 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 2 1 4 5 3 (Route.bc part12) (Route.bc part93))
private theorem part848 : Route 3 3 4 0 3 9 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 0 3 6 0 0 3 (Route.bc (Route.ab part58)) (Route.bc (Route.ab part135)))))
private theorem part849 : Route 3 4 6 0 14 3 3 :=
  (Route.split 3 4 3 3 0 0 9 5 0 3 3 (Route.bc (Route.ab part848)) (Route.bc (Route.ab part263)))
private theorem part850 : Route 3 6 7 0 23 6 3 :=
  (Route.split 3 6 3 4 0 0 9 14 3 3 3 (Route.bc (Route.ab part847)) (Route.bc part849))
private theorem part851 : Route 3 3 8 1 8 12 0 :=
  (Route.split 3 3 3 5 0 1 3 5 5 7 0 (Route.bc (Route.ab part93)) part734)
private theorem part852 : Route 3 3 8 2 7 9 0 :=
  (Route.split 3 3 4 4 1 1 2 5 6 3 0 part62 (Route.ab part81))
private theorem part853 : Route 3 6 8 3 21 6 0 :=
  (Route.bc (Route.split 3 8 3 3 1 2 12 9 0 0 6 (Route.bc (Route.ab part851)) (Route.bc (Route.ab part852))))
private theorem part854 : Route 3 6 15 3 44 12 0 :=
  (Route.split 3 6 7 8 0 3 23 21 6 6 0 part850 part853)
private theorem part855 : Route 2 3 7 1 3 7 1 :=
  (Route.split 2 3 3 4 1 0 1 2 3 4 1 (Route.bc part763) part427)
private theorem part856 : Route 2 3 7 0 4 7 2 :=
  (Route.split 2 3 3 4 0 0 2 2 3 4 2 (Route.bc part407) part427)
private theorem part857 : Route 3 4 7 1 14 3 3 :=
  (Route.bc (Route.split 3 7 2 2 1 0 7 7 1 2 3 (Route.bc (Route.ab part855)) (Route.bc (Route.ab part856))))
private theorem part858 : Route 3 7 8 2 28 6 2 :=
  (Route.split 3 7 4 4 1 1 14 14 3 3 2 (Route.bc part857) (Route.bc part857))
private theorem part859 : Route 3 7 15 4 51 11 0 :=
  (Route.split 3 7 7 8 2 2 23 28 5 6 0 (Route.bc part118) part858)
private theorem part860 : Route 3 13 15 7 95 8 0 :=
  (Route.bc (Route.split 3 15 6 7 3 4 44 51 0 0 8 (Route.bc part854) (Route.bc part859)))
private theorem part861 : Route 1 3 3 1 1 1 1 :=
  (Route.split 1 3 1 2 0 1 0 1 1 0 1 (Route.bc part205) (Route.bc part96))
private theorem part862 : Route 1 3 3 0 2 1 2 :=
  (Route.split 1 3 1 2 0 0 1 1 0 1 2 (Route.bc part8) (Route.bc part206))
private theorem part863 : Route 2 3 3 1 1 2 3 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 1 1 1 2 1 (Route.bc (Route.ab part861)) (Route.bc (Route.ab part862)))))
private theorem part864 : Route 3 3 4 1 4 6 1 :=
  (Route.split 3 3 2 2 0 1 2 2 3 3 1 (Route.bc (Route.ab part407)) (Route.bc (Route.ab part863)))
private theorem part865 : Route 3 3 8 1 7 13 1 :=
  (Route.split 3 3 4 4 1 0 4 3 6 7 1 part864 part835)
private theorem part866 : Route 3 3 15 2 13 22 0 :=
  (Route.split 3 3 7 8 1 1 6 7 9 13 0 part184 part865)
private theorem part867 : Route 2 3 3 1 1 2 2 :=
  (Route.split 2 3 1 2 0 1 0 1 1 1 2 (Route.bc (Route.ab part15)) (Route.bc part451))
private theorem part868 : Route 3 3 4 1 4 5 1 :=
  (Route.split 3 3 2 2 1 0 2 2 2 3 1 (Route.bc (Route.ab part867)) (Route.bc (Route.ab part407)))
private theorem part869 : Route 3 3 8 1 7 12 1 :=
  (Route.split 3 3 4 4 1 0 4 3 5 7 1 part868 part835)
private theorem part870 : Route 3 3 15 2 13 21 0 :=
  (Route.split 3 3 7 8 1 1 6 7 9 12 0 part184 part869)
private theorem part871 : Route 3 6 15 4 43 11 0 :=
  (Route.bc (Route.split 3 15 3 3 2 2 22 21 0 0 11 (Route.bc (Route.ab part866)) (Route.bc (Route.ab part870))))
private theorem part872 : Route 3 13 15 8 94 7 0 :=
  (Route.bc (Route.split 3 15 6 7 4 4 43 51 0 0 7 (Route.bc part871) (Route.bc part859)))
private theorem part873 : Route 6 13 15 15 87 15 0 :=
  (Route.ab (Route.bc (Route.split 13 15 3 3 7 8 8 7 0 0 87 (Route.bc (Route.ab part860)) (Route.bc (Route.ab part872)))))
private theorem part874 : Route 11 13 15 27 75 27 0 :=
  (Route.ab (Route.bc (Route.split 13 15 5 6 12 15 12 15 0 0 75 (Route.bc (Route.ab part845)) (Route.bc (Route.ab part873)))))
private theorem part875 : Route 13 15 21 51 51 0 51 :=
  (Route.split 13 15 10 11 24 27 24 27 0 0 51 (Route.bc (Route.ab part846)) (Route.bc (Route.ab part874)))
private theorem part876 : Route 2 6 7 1 14 7 1 :=
  (Route.split 2 6 3 4 0 1 6 8 3 4 1 (Route.bc part124) (Route.bc part226))
private theorem part877 : Route 2 7 11 2 23 2 6 :=
  (Route.split 2 7 5 6 1 1 9 14 1 1 6 (Route.bc part204) (Route.bc part876))
private theorem part878 : Route 2 3 4 1 3 3 1 :=
  (Route.split 2 3 2 2 0 1 1 2 2 1 1 (Route.bc part55) (Route.bc (Route.ab part451)))
private theorem part879 : Route 2 3 7 1 5 6 1 :=
  (Route.split 2 3 3 4 0 1 2 3 3 3 1 (Route.bc part407) part878)
private theorem part880 : Route 2 6 7 1 12 6 2 :=
  (Route.bc (Route.split 2 7 3 3 1 0 5 7 1 1 6 (Route.bc part879) (Route.bc part546)))
private theorem part881 : Route 2 7 11 2 23 3 5 :=
  (Route.split 2 7 5 6 1 1 11 12 1 2 5 (Route.bc part193) (Route.bc part880))
private theorem part882 : Route 4 7 11 4 21 5 11 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 2 2 2 3 6 5 21 (Route.bc (Route.ab part877)) (Route.bc (Route.ab part881)))))
private theorem part883 : Route 7 7 11 7 8 18 19 :=
  (Route.bc (Route.split 7 11 3 4 3 4 3 5 8 11 18 (Route.bc (Route.ab part818)) (Route.bc (Route.ab part882))))
private theorem part884 : Route 2 5 7 1 6 5 3 :=
  (Route.split 2 5 3 4 0 1 4 2 2 3 3 (Route.bc part162) (Route.bc part246))
private theorem part885 : Route 2 5 7 1 6 7 2 :=
  (Route.split 2 5 3 4 1 0 2 4 3 4 2 (Route.bc part764) (Route.bc part838))
private theorem part886 : Route 4 5 7 2 5 12 5 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 5 7 3 2 5 (Route.bc (Route.ab part884)) (Route.bc (Route.ab part885)))))
private theorem part887 : Route 4 7 11 4 11 11 10 :=
  (Route.split 4 7 5 6 2 2 5 6 5 6 10 (Route.bc part886) (Route.bc part616))
private theorem part888 : Route 7 8 11 8 20 7 21 :=
  (Route.bc (Route.split 7 11 4 4 4 4 11 9 10 11 7 (Route.bc (Route.ab part887)) (Route.bc (Route.ab part797))))
private theorem part889 : Route 7 11 15 15 38 40 0 :=
  (Route.split 7 11 7 8 7 8 18 20 19 21 0 (Route.bc (Route.ab part883)) (Route.bc part888))
private theorem part890 : Route 11 13 15 27 75 26 0 :=
  (Route.bc (Route.split 11 15 6 7 12 15 35 40 0 0 26 (Route.bc (Route.ab part786)) (Route.bc (Route.ab part889))))
private theorem part891 : Route 13 15 21 51 50 0 51 :=
  (Route.split 13 15 10 11 24 27 24 26 0 0 51 (Route.bc (Route.ab part846)) (Route.bc (Route.ab part890)))
private theorem part892 : Route 13 15 42 102 101 0 0 :=
  (Route.split 13 15 21 21 51 51 51 50 0 0 0 part875 part891)
private theorem part893 : Route 15 26 42 203 0 0 0 :=
  (Route.bc (Route.split 15 42 13 13 101 102 0 0 0 0 0 (Route.bc (Route.ab part832)) (Route.bc (Route.ab part892))))
theorem route_15_26_42 : Route 15 26 42 203 0 0 0 := part893
private theorem part894 : Route 7 7 11 8 7 17 17 :=
  (Route.split 7 7 5 6 3 5 4 3 8 9 17 (Route.bc (Route.ab part92)) (Route.bc (Route.ab part789)))
private theorem part895 : Route 2 5 7 0 7 7 3 :=
  (Route.split 2 5 3 4 0 0 3 4 3 4 3 (Route.bc part21) (Route.bc part838))
private theorem part896 : Route 4 5 7 1 6 12 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 0 1 7 5 3 3 6 (Route.bc (Route.ab part895)) (Route.bc (Route.ab part884)))))
private theorem part897 : Route 2 3 7 0 5 6 2 :=
  (Route.split 2 3 3 4 0 0 3 2 2 4 2 part11 part427)
private theorem part898 : Route 2 6 7 1 7 5 4 :=
  (Route.bc (Route.split 2 7 3 3 1 0 2 5 2 2 5 (Route.bc part431) (Route.bc part897)))
private theorem part899 : Route 4 6 7 2 6 11 7 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 1 5 6 4 3 6 (Route.bc (Route.ab part898)) (Route.bc (Route.ab part615)))))
private theorem part900 : Route 4 7 11 3 12 13 10 :=
  (Route.split 4 7 5 6 1 2 6 6 6 7 10 (Route.bc part896) (Route.bc part899))
private theorem part901 : Route 7 8 11 7 22 8 21 :=
  (Route.bc (Route.split 7 11 4 4 4 3 9 13 11 10 8 (Route.bc (Route.ab part797)) (Route.bc (Route.ab part900))))
private theorem part902 : Route 7 11 15 15 39 38 0 :=
  (Route.split 7 11 7 8 8 7 17 22 17 21 0 (Route.bc (Route.ab part894)) (Route.bc part901))
private theorem part903 : Route 7 7 11 6 7 19 20 :=
  (Route.bc (Route.split 7 11 3 4 3 3 3 4 8 12 19 (Route.bc (Route.ab part818)) (Route.bc (Route.ab part516))))
private theorem part904 : Route 2 3 6 0 4 4 3 :=
  (Route.split 2 3 3 3 0 0 2 2 2 2 3 part407 part407)
private theorem part905 : Route 3 4 6 1 7 3 5 :=
  (Route.bc (Route.split 3 6 2 2 0 1 4 3 3 2 3 (Route.bc (Route.ab part904)) (Route.bc (Route.ab part277))))
private theorem part906 : Route 4 6 7 2 5 13 6 :=
  (Route.split 4 6 3 4 1 1 3 2 5 8 6 (Route.bc (Route.ab part905)) (Route.bc part179))
private theorem part907 : Route 6 7 8 4 26 12 3 :=
  (Route.split 6 7 4 4 2 2 13 13 6 6 3 (Route.bc (Route.ab part906)) (Route.bc (Route.ab part906)))
private theorem part908 : Route 7 8 11 7 22 6 23 :=
  (Route.split 7 8 5 6 3 4 10 12 3 3 23 (Route.bc (Route.ab part843)) (Route.bc (Route.ab part907)))
private theorem part909 : Route 7 11 15 13 41 43 0 :=
  (Route.split 7 11 7 8 6 7 19 22 20 23 0 (Route.bc (Route.ab part903)) (Route.bc part908))
private theorem part910 : Route 11 14 15 28 81 26 0 :=
  (Route.bc (Route.split 11 15 7 7 15 13 38 43 0 0 26 (Route.bc (Route.ab part902)) (Route.bc (Route.ab part909))))
private theorem part911 : Route 2 3 4 1 6 2 0 :=
  (Route.split 2 3 2 2 0 1 4 2 1 1 0 (Route.bc (Route.ab part200)) (Route.bc (Route.ab part106)))
private theorem part912 : Route 2 4 7 1 14 1 2 :=
  (Route.split 2 4 3 4 1 0 6 8 0 1 2 (Route.bc part911) part292)
private theorem part913 : Route 4 5 7 2 5 13 4 :=
  (Route.bc (Route.split 4 7 2 3 1 1 1 4 2 2 13 (Route.bc (Route.ab part912)) (Route.bc (Route.ab part317))))
private theorem part914 : Route 4 7 11 4 10 10 11 :=
  (Route.split 4 7 5 6 2 2 5 5 4 6 11 (Route.bc part913) (Route.bc part906))
private theorem part915 : Route 4 4 5 0 3 7 8 :=
  (Route.split 4 4 2 3 0 0 1 2 3 4 8 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part116)))
private theorem part916 : Route 4 5 7 1 5 13 6 :=
  (Route.split 4 5 3 4 1 0 2 3 5 8 6 (Route.bc (Route.ab part239)) (Route.bc part915))
private theorem part917 : Route 4 7 11 3 11 12 11 :=
  (Route.split 4 7 5 6 1 2 5 6 6 6 11 (Route.bc part916) (Route.bc part616))
private theorem part918 : Route 7 8 11 7 22 7 22 :=
  (Route.bc (Route.split 7 11 4 4 4 3 10 12 11 11 7 (Route.bc (Route.ab part914)) (Route.bc (Route.ab part917))))
private theorem part919 : Route 7 11 15 14 41 40 0 :=
  (Route.split 7 11 7 8 7 7 19 22 18 22 0 (Route.bc (Route.ab part120)) (Route.bc part918))
private theorem part920 : Route 2 3 11 1 5 7 2 :=
  (Route.split 2 3 5 6 1 0 2 3 3 4 2 part238 part170)
private theorem part921 : Route 2 7 11 2 11 6 5 :=
  (Route.bc (Route.split 2 11 3 4 1 1 5 6 2 3 6 (Route.bc part920) (Route.bc part441)))
private theorem part922 : Route 4 7 11 4 9 12 10 :=
  (Route.ab (Route.bc (Route.split 7 11 2 2 2 2 6 6 5 5 9 (Route.bc (Route.ab part921)) (Route.bc (Route.ab part921)))))
private theorem part923 : Route 4 7 11 3 10 11 12 :=
  (Route.split 4 7 5 6 2 1 5 5 4 7 12 (Route.bc part913) (Route.bc part180))
private theorem part924 : Route 7 8 11 7 23 6 22 :=
  (Route.bc (Route.split 7 11 4 4 4 3 12 11 10 12 6 (Route.bc (Route.ab part922)) (Route.bc (Route.ab part923))))
private theorem part925 : Route 7 11 15 13 42 42 0 :=
  (Route.split 7 11 7 8 6 7 19 23 20 22 0 (Route.bc (Route.ab part903)) (Route.bc part924))
private theorem part926 : Route 11 14 15 27 82 28 0 :=
  (Route.bc (Route.split 11 15 7 7 14 13 40 42 0 0 28 (Route.bc (Route.ab part919)) (Route.bc (Route.ab part925))))
private theorem part927 : Route 14 15 22 55 54 0 54 :=
  (Route.split 14 15 11 11 28 27 26 28 0 0 54 (Route.bc (Route.ab part910)) (Route.bc (Route.ab part926)))
private theorem part928 : Route 7 7 11 7 8 18 18 :=
  (Route.bc (Route.split 7 11 3 4 3 4 3 5 8 10 18 (Route.bc (Route.ab part818)) (Route.bc (Route.ab part514))))
private theorem part929 : Route 7 11 15 15 38 39 0 :=
  (Route.split 7 11 7 8 7 8 18 20 18 21 0 (Route.bc (Route.ab part928)) (Route.bc part888))
private theorem part930 : Route 3 3 11 2 3 9 3 :=
  (Route.split 3 3 4 7 1 1 1 2 3 6 3 part108 part109)
private theorem part931 : Route 3 7 11 3 10 8 8 :=
  (Route.bc (Route.split 3 11 3 4 2 1 3 7 3 5 8 (Route.bc part930) (Route.bc part126)))
private theorem part932 : Route 2 3 11 0 7 10 2 :=
  (Route.split 2 3 5 6 0 0 4 3 4 6 2 part162 part670)
private theorem part933 : Route 2 3 11 1 6 6 2 :=
  (Route.split 2 3 5 6 0 1 3 3 3 3 2 part21 part277)
private theorem part934 : Route 3 4 11 1 16 6 4 :=
  (Route.bc (Route.split 3 11 2 2 0 1 10 6 2 2 6 (Route.bc (Route.ab part932)) (Route.bc (Route.ab part933))))
private theorem part935 : Route 2 2 11 1 2 8 1 :=
  (Route.split 2 2 5 6 0 1 1 1 4 4 1 part245 part194)
private theorem part936 : Route 2 4 11 1 16 2 3 :=
  (Route.bc (Route.split 2 11 2 2 1 0 8 8 1 2 2 (Route.bc (Route.ab part935)) (Route.bc (Route.ab part440))))
private theorem part937 : Route 4 4 11 2 4 15 6 :=
  (Route.bc (Route.split 4 11 2 2 1 1 2 2 3 3 15 (Route.bc (Route.ab part936)) (Route.bc (Route.ab part936))))
private theorem part938 : Route 4 7 11 3 10 14 10 :=
  (Route.bc (Route.split 4 11 3 4 1 2 6 4 4 6 14 (Route.bc (Route.ab part934)) (Route.bc part937)))
private theorem part939 : Route 7 7 11 6 7 22 18 :=
  (Route.ab (Route.bc (Route.split 7 11 3 4 3 3 8 14 8 10 7 (Route.bc (Route.ab part931)) (Route.bc (Route.ab part938)))))
private theorem part940 : Route 4 5 7 2 4 15 3 :=
  (Route.split 4 5 3 4 1 1 2 2 6 9 3 (Route.bc (Route.ab part85)) (Route.bc part137))
private theorem part941 : Route 3 4 7 2 15 2 1 :=
  (Route.split 3 4 3 4 1 1 6 9 1 1 1 (Route.bc (Route.ab part62)) part136)
private theorem part942 : Route 3 4 7 0 17 3 3 :=
  (Route.split 3 4 3 4 0 0 9 8 0 3 3 (Route.bc (Route.ab part848)) part316)
private theorem part943 : Route 4 6 7 2 5 15 4 :=
  (Route.bc (Route.split 4 7 3 3 2 0 2 3 1 3 15 (Route.bc (Route.ab part941)) (Route.bc (Route.ab part942))))
private theorem part944 : Route 4 7 11 4 9 7 13 :=
  (Route.split 4 7 5 6 2 2 4 5 3 4 13 (Route.bc part940) (Route.bc part943))
private theorem part945 : Route 7 8 11 7 21 6 23 :=
  (Route.bc (Route.split 7 11 4 4 3 4 14 7 10 13 6 (Route.bc (Route.ab part938)) (Route.bc (Route.ab part944))))
private theorem part946 : Route 7 11 15 13 43 41 0 :=
  (Route.split 7 11 7 8 6 7 22 21 18 23 0 (Route.bc (Route.ab part939)) (Route.bc part945))
private theorem part947 : Route 7 15 22 28 81 0 26 :=
  (Route.split 7 15 11 11 15 13 38 43 0 0 26 (Route.bc part929) (Route.bc part946))
private theorem part948 : Route 3 7 7 1 9 6 9 :=
  (Route.split 3 7 3 4 0 1 4 5 3 3 9 (Route.bc part274) (Route.bc part310))
private theorem part949 : Route 3 7 12 2 13 11 8 :=
  (Route.split 3 7 5 7 1 1 4 9 5 6 8 (Route.bc part19) part948)
private theorem part950 : Route 4 7 7 2 6 7 13 :=
  (Route.split 4 7 3 4 1 1 4 2 2 5 13 (Route.bc (Route.ab part317)) (Route.bc part313))
private theorem part951 : Route 4 7 12 4 11 11 11 :=
  (Route.split 4 7 5 7 2 2 5 6 4 7 11 (Route.bc part913) part950)
private theorem part952 : Route 7 7 12 6 9 22 19 :=
  (Route.ab (Route.bc (Route.split 7 12 3 4 2 4 11 11 8 11 9 (Route.bc (Route.ab part949)) (Route.bc (Route.ab part951)))))
private theorem part953 : Route 7 7 22 12 14 41 13 :=
  (Route.split 7 7 10 12 6 6 5 9 19 22 13 part307 part952)
private theorem part954 : Route 7 8 22 14 42 12 16 :=
  (Route.split 7 8 11 11 7 7 21 21 6 6 16 part945 part945)
private theorem part955 : Route 7 15 22 26 83 0 29 :=
  (Route.bc (Route.split 7 22 7 8 12 14 41 42 13 16 0 (Route.bc (Route.ab part953)) (Route.bc part954)))
private theorem part956 : Route 14 15 22 54 55 0 55 :=
  (Route.ab (Route.bc (Route.split 15 22 7 7 28 26 0 0 26 29 55 (Route.bc (Route.ab part947)) (Route.bc (Route.ab part955)))))
private theorem part957 : Route 14 15 44 109 109 0 0 :=
  (Route.split 14 15 22 22 55 54 54 55 0 0 0 part927 part956)
private theorem part958 : Route 15 28 44 218 0 0 0 :=
  (Route.bc (Route.split 15 44 14 14 109 109 0 0 0 0 0 (Route.bc (Route.ab part957)) (Route.bc (Route.ab part957))))
theorem route_15_28_44 : Route 15 28 44 218 0 0 0 := part958
private theorem part959 : Route 3 4 4 1 4 2 5 :=
  (Route.bc (Route.split 3 4 2 2 1 0 2 2 2 3 2 (Route.bc (Route.ab part839)) (Route.bc (Route.ab part88))))
private theorem part960 : Route 4 4 9 2 6 16 3 :=
  (Route.split 4 4 3 6 1 1 2 4 5 11 3 (Route.bc (Route.ab part959)) part692)
private theorem part961 : Route 2 4 9 1 19 3 1 :=
  (Route.split 2 4 4 5 0 1 10 9 1 2 1 part29 part728)
private theorem part962 : Route 4 4 9 2 6 18 2 :=
  (Route.bc (Route.split 4 9 2 2 1 1 3 3 1 1 18 (Route.bc (Route.ab part961)) (Route.bc (Route.ab part961))))
private theorem part963 : Route 4 8 9 4 34 4 5 :=
  (Route.bc (Route.split 4 9 4 4 2 2 16 18 3 2 4 (Route.bc (Route.ab part960)) (Route.bc (Route.ab part962))))
private theorem part964 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part23 part23)
private theorem part965 : Route 2 4 5 1 5 4 1 :=
  (Route.split 2 4 2 3 0 1 2 3 2 2 1 (Route.bc part964) (Route.bc part107))
private theorem part966 : Route 4 4 5 2 4 8 2 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 1 1 4 4 1 1 4 (Route.bc (Route.ab part965)) (Route.bc (Route.ab part965)))))
private theorem part967 : Route 4 4 9 2 7 17 2 :=
  (Route.split 4 4 4 5 0 2 3 4 9 8 2 (Route.bc part69) part966)
private theorem part968 : Route 4 8 9 4 34 5 4 :=
  (Route.bc (Route.split 4 9 4 4 2 2 17 17 2 2 5 (Route.bc (Route.ab part967)) (Route.bc (Route.ab part967))))
private theorem part969 : Route 8 8 9 8 9 30 9 :=
  (Route.bc (Route.split 8 9 4 4 4 4 4 5 5 4 30 (Route.bc (Route.ab part963)) (Route.bc (Route.ab part968))))
private theorem part970 : Route 4 5 9 3 6 18 2 :=
  (Route.split 4 5 4 5 1 2 2 4 9 9 2 (Route.bc part137) (Route.bc part662))
private theorem part971 : Route 4 5 9 2 7 15 5 :=
  (Route.split 4 5 3 6 1 1 3 4 4 11 5 (Route.bc (Route.ab part164)) part754)
private theorem part972 : Route 5 8 9 5 33 4 7 :=
  (Route.bc (Route.split 5 9 4 4 3 2 18 15 2 5 4 (Route.bc (Route.ab part970)) (Route.bc (Route.ab part971))))
private theorem part973 : Route 8 9 9 9 9 11 29 :=
  (Route.split 8 9 4 5 4 5 5 4 4 7 29 (Route.bc (Route.ab part968)) (Route.bc (Route.ab part972)))
private theorem part974 : Route 8 9 17 17 18 20 21 :=
  (Route.split 8 9 8 9 8 9 9 9 9 11 21 (Route.bc part969) part973)
private theorem part975 : Route 2 4 4 0 4 2 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 2 2 2 2 2 (Route.bc part964) (Route.bc part964)))
private theorem part976 : Route 4 4 5 2 3 9 2 :=
  (Route.split 4 4 2 3 0 2 2 1 4 5 2 (Route.bc (Route.ab part975)) (Route.bc (Route.ab part269)))
private theorem part977 : Route 2 4 5 0 5 5 2 :=
  (Route.split 2 4 2 3 0 0 2 3 2 3 2 (Route.bc part964) (Route.bc part88))
private theorem part978 : Route 2 3 4 1 2 1 3 :=
  (Route.split 2 3 2 2 1 0 1 1 0 1 3 (Route.bc part198) (Route.bc part200))
private theorem part979 : Route 2 4 5 1 4 5 1 :=
  (Route.split 2 4 2 3 0 1 2 2 2 3 1 (Route.bc part964) (Route.bc part978))
private theorem part980 : Route 4 4 5 1 4 10 3 :=
  (Route.ab (Route.bc (Route.split 4 5 2 2 0 1 5 5 2 1 4 (Route.bc (Route.ab part977)) (Route.bc (Route.ab part979)))))
private theorem part981 : Route 4 5 8 3 7 5 8 :=
  (Route.split 4 5 4 4 2 1 3 4 2 3 8 (Route.bc part976) (Route.bc part980))
private theorem part982 : Route 4 5 17 5 15 12 6 :=
  (Route.split 4 5 8 9 3 2 7 8 5 7 6 part981 part663)
private theorem part983 : Route 2 2 8 1 3 4 1 :=
  (Route.split 2 2 4 4 0 1 2 1 2 2 1 part964 part172)
private theorem part984 : Route 2 2 9 0 4 5 2 :=
  (Route.split 2 2 4 5 0 0 2 2 2 3 2 part964 part130)
private theorem part985 : Route 2 2 17 1 7 9 1 :=
  (Route.split 2 2 8 9 1 0 3 4 4 5 1 part983 part984)
private theorem part986 : Route 2 4 17 2 18 6 2 :=
  (Route.bc (Route.split 2 17 2 2 1 1 9 9 1 1 6 (Route.bc (Route.ab part985)) (Route.bc (Route.ab part985))))
private theorem part987 : Route 3 4 4 0 4 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 0 2 2 3 3 3 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part88))))
private theorem part988 : Route 3 4 7 1 7 4 5 :=
  (Route.split 3 4 3 4 1 0 3 4 1 3 5 (Route.bc part81) part987)
private theorem part989 : Route 2 3 10 1 6 5 2 :=
  (Route.split 2 3 5 5 0 1 3 3 3 2 2 part21 part163)
private theorem part990 : Route 3 4 10 2 10 5 4 :=
  (Route.bc (Route.split 3 10 2 2 1 1 5 5 2 2 5 (Route.bc (Route.ab part989)) (Route.bc (Route.ab part989))))
private theorem part991 : Route 3 4 17 3 17 9 3 :=
  (Route.split 3 4 7 10 1 2 7 10 4 5 3 part988 part990)
private theorem part992 : Route 4 5 17 5 15 15 5 :=
  (Route.bc (Route.split 4 17 2 3 2 3 6 9 2 3 15 (Route.bc (Route.ab part986)) (Route.bc (Route.ab part991))))
private theorem part993 : Route 5 8 17 10 27 10 11 :=
  (Route.bc (Route.split 5 17 4 4 5 5 12 15 6 5 10 (Route.bc (Route.ab part982)) (Route.bc (Route.ab part992))))
private theorem part994 : Route 8 10 17 20 20 17 22 :=
  (Route.bc (Route.split 8 17 5 5 10 10 10 10 11 11 17 (Route.bc (Route.ab part993)) (Route.bc (Route.ab part993))))
private theorem part995 : Route 8 17 19 37 38 43 0 :=
  (Route.split 8 17 9 10 17 20 18 20 21 22 0 (Route.bc part974) (Route.bc part994))
private theorem part996 : Route 2 4 4 1 4 1 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 2 2 2 1 1 (Route.bc part964) (Route.bc (Route.ab part172))))
private theorem part997 : Route 2 4 8 1 8 7 1 :=
  (Route.split 2 4 4 4 1 0 4 4 3 4 1 (Route.bc part996) (Route.bc part975))
private theorem part998 : Route 2 8 8 2 16 2 6 :=
  (Route.split 2 8 4 4 1 1 8 8 1 1 6 (Route.bc part997) (Route.bc part997))
private theorem part999 : Route 4 8 8 4 14 4 12 :=
  (Route.ab (Route.bc (Route.split 8 8 2 2 2 2 2 2 6 6 14 (Route.bc (Route.ab part998)) (Route.bc (Route.ab part998)))))
private theorem part1000 : Route 4 5 8 2 7 6 9 :=
  (Route.split 4 5 4 4 0 2 4 3 4 2 9 (Route.bc part659) (Route.bc part976))
private theorem part1001 : Route 4 5 8 3 6 7 7 :=
  (Route.split 4 5 3 5 1 2 2 4 3 4 7 (Route.bc (Route.ab part485)) part681)
private theorem part1002 : Route 5 8 8 5 13 4 16 :=
  (Route.bc (Route.split 5 8 4 4 2 3 6 7 9 7 4 (Route.bc (Route.ab part1000)) (Route.bc (Route.ab part1001))))
private theorem part1003 : Route 8 8 9 9 8 28 9 :=
  (Route.split 8 8 4 5 4 5 4 4 12 16 9 (Route.bc (Route.ab part999)) (Route.bc (Route.ab part1002)))
private theorem part1004 : Route 2 5 8 1 8 4 4 :=
  (Route.split 2 5 4 4 1 0 3 5 2 2 4 (Route.bc part840) (Route.bc part977))
private theorem part1005 : Route 4 5 8 2 7 8 8 :=
  (Route.ab (Route.bc (Route.split 5 8 2 2 1 1 4 4 4 4 7 (Route.bc (Route.ab part1004)) (Route.bc (Route.ab part1004)))))
private theorem part1006 : Route 5 8 8 4 14 5 17 :=
  (Route.bc (Route.split 5 8 4 4 2 2 8 6 8 9 5 (Route.bc (Route.ab part1005)) (Route.bc (Route.ab part1000))))
private theorem part1007 : Route 8 8 10 9 9 33 9 :=
  (Route.split 8 8 5 5 5 4 4 5 16 17 9 (Route.bc (Route.ab part1002)) (Route.bc (Route.ab part1006)))
private theorem part1008 : Route 8 8 19 18 17 61 0 :=
  (Route.split 8 8 9 10 9 9 8 9 28 33 0 part1003 part1007)
private theorem part1009 : Route 2 2 9 1 3 5 1 :=
  (Route.split 2 2 4 5 1 0 1 2 2 3 1 part172 part130)
private theorem part1010 : Route 2 4 9 1 10 3 3 :=
  (Route.bc (Route.split 2 9 2 2 1 0 5 5 1 2 3 (Route.bc (Route.ab part1009)) (Route.bc (Route.ab part984))))
private theorem part1011 : Route 2 3 9 1 5 5 2 :=
  (Route.split 2 3 4 5 1 0 2 3 2 3 2 part839 part21)
private theorem part1012 : Route 2 3 9 0 6 5 3 :=
  (Route.split 2 3 4 5 0 0 3 3 2 3 3 part88 part21)
private theorem part1013 : Route 3 4 9 1 10 5 5 :=
  (Route.bc (Route.split 3 9 2 2 1 0 5 5 2 3 5 (Route.bc (Route.ab part1011)) (Route.bc (Route.ab part1012))))
private theorem part1014 : Route 4 5 9 2 8 9 8 :=
  (Route.bc (Route.split 4 9 2 3 1 1 3 5 3 5 9 (Route.bc (Route.ab part1010)) (Route.bc (Route.ab part1013))))
private theorem part1015 : Route 5 8 9 4 16 6 17 :=
  (Route.bc (Route.split 5 9 4 4 2 2 7 9 9 8 6 (Route.bc (Route.ab part663)) (Route.bc (Route.ab part1014))))
private theorem part1016 : Route 2 5 9 2 10 3 3 :=
  (Route.split 2 5 4 5 1 1 5 5 1 2 3 (Route.bc part965) part680)
private theorem part1017 : Route 4 5 9 4 8 6 6 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 2 3 3 3 3 8 (Route.bc (Route.ab part1016)) (Route.bc (Route.ab part1016)))))
private theorem part1018 : Route 2 2 5 0 3 5 1 :=
  (Route.split 2 2 2 3 0 0 1 2 2 3 1 (Route.bc part23) part190)
private theorem part1019 : Route 2 3 5 1 3 4 1 :=
  (Route.split 2 3 2 3 0 1 1 2 2 2 1 (Route.bc part55) (Route.bc part113))
private theorem part1020 : Route 2 5 5 1 6 2 4 :=
  (Route.split 2 5 2 3 0 1 3 3 1 1 4 (Route.bc part1018) (Route.bc part1019))
private theorem part1021 : Route 2 5 9 1 11 4 4 :=
  (Route.split 2 5 4 5 0 1 5 6 2 2 4 (Route.bc part977) part1020)
private theorem part1022 : Route 4 5 9 3 9 7 7 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 1 3 4 3 4 9 (Route.bc (Route.ab part1016)) (Route.bc (Route.ab part1021)))))
private theorem part1023 : Route 5 8 9 7 13 5 13 :=
  (Route.bc (Route.split 5 9 4 4 4 3 6 7 6 7 5 (Route.bc (Route.ab part1017)) (Route.bc (Route.ab part1022))))
private theorem part1024 : Route 8 9 10 11 11 30 9 :=
  (Route.split 8 9 5 5 4 7 6 5 17 13 9 (Route.bc (Route.ab part1015)) (Route.bc (Route.ab part1023)))
private theorem part1025 : Route 8 9 19 20 20 59 0 :=
  (Route.split 8 9 9 10 9 11 9 11 29 30 0 (Route.bc part973) part1024)
private theorem part1026 : Route 8 17 19 38 37 41 0 :=
  (Route.bc (Route.split 8 19 8 9 18 20 17 20 0 0 41 (Route.bc part1008) (Route.bc part1025)))
private theorem part1027 : Route 16 17 19 75 0 84 0 :=
  (Route.ab (Route.bc (Route.split 17 19 8 8 37 38 43 41 0 0 0 (Route.bc (Route.ab part995)) (Route.bc (Route.ab part1026)))))
private theorem part1028 : Route 2 2 11 0 5 6 2 :=
  (Route.split 2 2 5 6 0 0 2 3 3 3 2 part130 part781)
private theorem part1029 : Route 2 2 11 1 5 5 1 :=
  (Route.split 2 2 5 6 1 0 2 3 2 3 1 part660 part781)
private theorem part1030 : Route 2 4 11 1 10 5 3 :=
  (Route.bc (Route.split 2 11 2 2 0 1 5 5 2 1 5 (Route.bc part1028) (Route.bc part1029)))
private theorem part1031 : Route 4 4 11 2 9 10 6 :=
  (Route.ab (Route.bc (Route.split 4 11 2 2 1 1 5 5 3 3 9 (Route.bc (Route.ab part1030)) (Route.bc (Route.ab part1030)))))
private theorem part1032 : Route 2 4 6 0 6 3 4 :=
  (Route.bc (Route.split 2 6 2 2 0 0 3 3 2 2 3 (Route.bc part781) (Route.bc part781)))
private theorem part1033 : Route 3 4 6 1 5 4 5 :=
  (Route.split 3 4 3 3 0 1 2 3 3 1 5 (Route.bc part122) (Route.bc part81))
private theorem part1034 : Route 4 5 6 1 7 5 9 :=
  (Route.bc (Route.split 4 6 2 3 0 1 3 4 4 5 5 (Route.bc (Route.ab part1032)) (Route.bc (Route.ab part1033))))
private theorem part1035 : Route 4 5 11 3 11 9 7 :=
  (Route.split 4 5 5 6 2 1 4 7 4 5 7 part681 part1034)
private theorem part1036 : Route 4 9 11 5 20 7 13 :=
  (Route.bc (Route.split 4 11 4 5 2 3 9 11 6 7 7 (Route.bc part1031) (Route.bc part1035)))
private theorem part1037 : Route 2 3 5 0 3 8 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part703)) (Route.bc (Route.ab part703)))))
private theorem part1038 : Route 3 4 5 0 11 3 3 :=
  (Route.bc (Route.split 3 5 2 2 0 0 8 3 0 3 3 (Route.bc (Route.ab part1037)) (Route.bc (Route.ab part21))))
private theorem part1039 : Route 3 4 5 2 9 2 1 :=
  (Route.split 3 4 2 3 1 1 3 6 1 1 1 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part62)))
private theorem part1040 : Route 4 5 6 2 5 4 9 :=
  (Route.split 4 5 3 3 0 2 3 2 3 1 9 (Route.bc (Route.ab part1038)) (Route.bc (Route.ab part1039)))
private theorem part1041 : Route 4 5 11 4 9 7 7 :=
  (Route.split 4 5 5 6 2 2 4 5 3 4 7 part662 part1040)
private theorem part1042 : Route 4 9 11 6 19 5 13 :=
  (Route.bc (Route.split 4 11 4 5 2 4 10 9 6 7 5 (Route.bc (Route.ab part1031)) (Route.bc part1041)))
private theorem part1043 : Route 8 9 11 11 14 12 26 :=
  (Route.ab (Route.bc (Route.split 9 11 4 4 5 6 7 5 13 13 14 (Route.bc (Route.ab part1036)) (Route.bc (Route.ab part1042)))))
private theorem part1044 : Route 8 9 19 20 22 21 17 :=
  (Route.split 8 9 8 11 9 11 8 14 9 12 17 (Route.bc part1003) part1043)
private theorem part1045 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part42)) part811)
private theorem part1046 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 3 1 1 1 7 (Route.bc (Route.ab part699)) (Route.bc (Route.ab part1045))))
private theorem part1047 : Route 3 5 5 1 3 4 7 :=
  (Route.split 3 5 2 3 1 0 1 2 1 3 7 (Route.bc (Route.ab part1045)) (Route.bc part551))
private theorem part1048 : Route 3 5 9 2 7 6 6 :=
  (Route.split 3 5 4 5 1 1 4 3 2 4 6 (Route.bc part1046) part1047)
private theorem part1049 : Route 3 5 5 1 13 2 3 :=
  (Route.bc (Route.split 3 5 2 3 0 1 8 5 0 3 2 (Route.bc (Route.ab part1037)) (Route.bc (Route.ab part13))))
private theorem part1050 : Route 5 5 6 2 4 6 12 :=
  (Route.split 5 5 3 3 1 1 2 2 3 3 12 (Route.bc (Route.ab part1049)) (Route.bc (Route.ab part1049)))
private theorem part1051 : Route 5 5 9 3 6 9 11 :=
  (Route.split 5 5 3 6 1 2 2 4 3 6 11 (Route.bc (Route.ab part1049)) part1050)
private theorem part1052 : Route 5 8 9 5 15 4 17 :=
  (Route.bc (Route.split 5 9 3 5 2 3 6 9 6 11 4 (Route.bc (Route.ab part1048)) (Route.bc (Route.ab part1051))))
private theorem part1053 : Route 4 5 5 2 3 4 9 :=
  (Route.bc (Route.split 4 5 2 3 0 2 1 2 5 4 4 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part739))))
private theorem part1054 : Route 4 5 10 4 7 7 7 :=
  (Route.split 4 5 5 5 2 2 4 3 3 4 7 part662 part1053)
private theorem part1055 : Route 4 5 5 0 5 5 11 :=
  (Route.split 4 5 2 3 0 0 2 3 2 3 11 (Route.bc (Route.ab part626)) (Route.bc (Route.ab part1038)))
private theorem part1056 : Route 4 5 10 2 9 8 9 :=
  (Route.split 4 5 5 5 0 2 5 4 5 3 9 part1055 part662)
private theorem part1057 : Route 5 8 10 6 15 5 16 :=
  (Route.bc (Route.split 5 10 4 4 4 2 7 8 7 9 5 (Route.bc (Route.ab part1054)) (Route.bc (Route.ab part1056))))
private theorem part1058 : Route 5 8 19 11 30 9 11 :=
  (Route.split 5 8 9 10 5 6 15 15 4 5 11 part1052 part1057)
private theorem part1059 : Route 2 5 9 1 10 4 4 :=
  (Route.split 2 5 4 5 0 1 5 5 2 2 4 (Route.bc part977) part680)
private theorem part1060 : Route 2 5 5 0 5 3 5 :=
  (Route.bc (Route.split 2 5 2 3 0 0 2 3 2 3 3 (Route.bc part130) (Route.bc part21)))
private theorem part1061 : Route 2 5 10 1 10 5 4 :=
  (Route.split 2 5 5 5 1 0 5 5 2 3 4 part680 part1060)
private theorem part1062 : Route 2 5 19 2 20 9 3 :=
  (Route.split 2 5 9 10 1 1 10 10 4 5 3 part1059 part1061)
private theorem part1063 : Route 4 5 19 4 18 18 6 :=
  (Route.ab (Route.bc (Route.split 5 19 2 2 2 2 9 9 3 3 18 (Route.bc (Route.ab part1062)) (Route.bc (Route.ab part1062)))))
private theorem part1064 : Route 4 5 19 6 16 13 5 :=
  (Route.split 4 5 8 11 2 4 7 9 6 7 5 part1000 part1041)
private theorem part1065 : Route 5 8 19 10 31 12 11 :=
  (Route.bc (Route.split 5 19 4 4 4 6 18 13 6 5 12 (Route.bc (Route.ab part1063)) (Route.bc (Route.ab part1064))))
private theorem part1066 : Route 8 10 19 21 21 20 22 :=
  (Route.bc (Route.split 8 19 5 5 11 10 9 12 11 11 20 (Route.bc (Route.ab part1058)) (Route.bc (Route.ab part1065))))
private theorem part1067 : Route 8 19 19 41 43 0 39 :=
  (Route.bc (Route.split 8 19 9 10 20 21 22 21 17 22 0 (Route.bc part1044) (Route.bc part1066)))
private theorem part1068 : Route 2 5 9 1 9 8 2 :=
  (Route.split 2 5 4 5 0 1 4 5 4 4 2 (Route.bc part838) (Route.bc part680))
private theorem part1069 : Route 2 5 10 2 10 8 1 :=
  (Route.split 2 5 5 5 1 1 5 5 4 4 1 (Route.bc part680) (Route.bc part680))
private theorem part1070 : Route 2 5 19 3 19 16 0 :=
  (Route.split 2 5 9 10 1 2 9 10 8 8 0 part1068 part1069)
private theorem part1071 : Route 2 2 3 1 1 1 2 :=
  (Route.bc (Route.split 2 3 1 1 0 1 1 0 1 1 1 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part762))))
private theorem part1072 : Route 2 2 5 1 2 2 2 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 2 part442 part1071)
private theorem part1073 : Route 2 5 5 1 5 2 5 :=
  (Route.bc (Route.split 2 5 2 3 1 0 2 3 2 3 2 (Route.bc part1072) (Route.bc part21)))
private theorem part1074 : Route 2 5 10 2 10 9 1 :=
  (Route.split 2 5 5 5 1 1 5 5 4 5 1 (Route.bc part680) (Route.bc part1073))
private theorem part1075 : Route 2 5 19 3 19 17 0 :=
  (Route.split 2 5 9 10 1 2 9 10 8 9 0 part1068 part1074)
private theorem part1076 : Route 4 5 19 6 16 33 0 :=
  (Route.ab (Route.bc (Route.split 5 19 2 2 3 3 16 17 0 0 16 (Route.bc (Route.ab part1070)) (Route.bc (Route.ab part1075)))))
private theorem part1077 : Route 4 10 19 12 32 27 0 :=
  (Route.bc (Route.split 4 19 5 5 6 6 16 16 0 0 27 (Route.bc part1076) (Route.bc part1076)))
private theorem part1078 : Route 1 2 2 1 1 0 1 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 1 (Route.bc part240) (Route.bc part94))
private theorem part1079 : Route 2 2 2 1 0 1 2 :=
  (Route.bc (Route.split 2 2 1 1 1 0 0 0 1 1 1 (Route.bc (Route.ab part1078)) (Route.bc (Route.ab part14))))
private theorem part1080 : Route 2 2 4 1 0 4 1 :=
  (Route.split 2 2 2 2 1 0 0 0 2 2 1 (Route.bc part1079) part175)
private theorem part1081 : Route 2 4 5 1 3 2 4 :=
  (Route.split 2 4 2 3 1 0 0 3 1 1 4 (Route.bc part1080) (Route.bc part218))
private theorem part1082 : Route 2 5 9 2 8 8 1 :=
  (Route.split 2 5 4 5 1 1 3 5 4 4 1 (Route.bc part1081) (Route.bc part680))
private theorem part1083 : Route 4 5 9 3 7 16 3 :=
  (Route.ab (Route.bc (Route.split 5 9 2 2 2 1 8 8 1 2 7 (Route.bc (Route.ab part1082)) (Route.bc (Route.ab part1068)))))
private theorem part1084 : Route 2 4 5 0 9 3 2 :=
  (Route.split 2 4 2 3 0 0 4 5 1 2 2 (Route.bc (Route.ab part24)) (Route.bc part150))
private theorem part1085 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part55)) (Route.bc part16))
private theorem part1086 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part60) part11)
private theorem part1087 : Route 3 4 5 1 8 4 2 :=
  (Route.bc (Route.split 3 5 2 2 0 1 5 3 1 1 4 (Route.bc (Route.ab part1085)) (Route.bc (Route.ab part1086))))
private theorem part1088 : Route 4 5 5 1 7 4 8 :=
  (Route.split 4 5 2 3 0 1 3 4 2 2 8 (Route.bc (Route.ab part1084)) (Route.bc (Route.ab part1087)))
private theorem part1089 : Route 4 5 9 2 9 17 3 :=
  (Route.split 4 5 4 5 1 1 2 7 9 8 3 (Route.bc part137) (Route.bc part1088))
private theorem part1090 : Route 4 9 10 5 16 6 14 :=
  (Route.split 4 9 5 5 3 2 7 9 3 3 14 (Route.bc part1083) (Route.bc part1089))
private theorem part1091 : Route 2 4 10 1 20 4 1 :=
  (Route.split 2 4 5 5 1 0 9 11 2 2 1 part728 part626)
private theorem part1092 : Route 4 4 10 2 8 19 2 :=
  (Route.bc (Route.split 4 10 2 2 1 1 4 4 1 1 19 (Route.bc (Route.ab part1091)) (Route.bc (Route.ab part1091))))
private theorem part1093 : Route 4 4 6 2 4 5 6 :=
  (Route.bc (Route.split 4 6 2 2 1 1 2 2 3 3 5 (Route.bc (Route.ab part782)) (Route.bc (Route.ab part782))))
private theorem part1094 : Route 4 6 10 4 9 17 3 :=
  (Route.split 4 6 4 6 2 2 4 5 6 11 3 (Route.bc part1093) (Route.bc part783))
private theorem part1095 : Route 4 10 10 6 17 5 15 :=
  (Route.split 4 10 4 6 2 4 8 9 2 3 15 (Route.bc part1092) (Route.bc part1094))
private theorem part1096 : Route 4 10 19 11 33 29 0 :=
  (Route.split 4 10 9 10 5 6 16 17 14 15 0 (Route.bc part1090) (Route.bc part1095))
private theorem part1097 : Route 8 10 19 23 21 56 0 :=
  (Route.ab (Route.bc (Route.split 10 19 4 4 12 11 27 29 0 0 21 (Route.bc (Route.ab part1077)) (Route.bc (Route.ab part1096)))))
private theorem part1098 : Route 8 19 19 43 41 0 36 :=
  (Route.split 8 19 9 10 20 23 20 21 0 0 36 (Route.bc part1025) (Route.bc part1097))
private theorem part1099 : Route 16 19 19 84 0 0 75 :=
  (Route.ab (Route.bc (Route.split 19 19 8 8 41 43 0 0 39 36 0 (Route.bc (Route.ab part1067)) (Route.bc (Route.ab part1098)))))
private theorem part1100 : Route 16 19 36 159 0 0 0 :=
  (Route.split 16 19 17 19 75 84 0 0 0 0 0 (Route.bc part1027) part1099)
theorem route_16_19_36 : Route 16 19 36 159 0 0 0 := part1100

end RectangularH3.SplitRoute26
