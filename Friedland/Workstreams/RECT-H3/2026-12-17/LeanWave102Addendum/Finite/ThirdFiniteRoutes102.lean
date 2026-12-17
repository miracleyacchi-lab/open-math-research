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
private theorem part4 : Route 2 2 4 0 2 2 2 :=
  (Route.split 2 2 2 2 0 0 1 1 1 1 2 part3 part3)
private theorem part5 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part6 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part7 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part8 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part6) (Route.bc part7))
private theorem part9 : Route 2 4 5 0 5 5 2 :=
  (Route.split 2 4 2 3 0 0 2 3 2 3 2 (Route.bc part4) (Route.bc part8))
private theorem part10 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part11 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part10))))
private theorem part12 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part13 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part12)
private theorem part14 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part13) (Route.bc part1))
private theorem part15 : Route 1 2 3 1 2 0 0 :=
  (Route.split 1 2 1 2 0 1 1 1 0 0 0 (Route.bc part1) part14)
private theorem part16 : Route 1 3 3 1 4 0 0 :=
  (Route.split 1 3 1 2 0 1 2 2 0 0 0 (Route.bc (Route.ab part10)) (Route.bc part15))
private theorem part17 : Route 1 3 5 1 8 0 0 :=
  (Route.split 1 3 2 3 0 1 4 4 0 0 0 (Route.bc part11) part16)
private theorem part18 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part10)
private theorem part19 : Route 1 2 5 0 6 2 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 3 3 0 0 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab part18))))
private theorem part20 : Route 1 3 5 0 9 2 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 3 6 0 0 2 (Route.bc (Route.ab part18)) (Route.bc part19)))
private theorem part21 : Route 2 3 5 1 8 2 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 0 0 2 0 0 8 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part20)))))
private theorem part22 : Route 2 3 5 2 7 0 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 1 1 0 0 0 0 7 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17)))))
private theorem part23 : Route 3 4 5 3 2 6 0 :=
  (Route.bc (Route.split 3 5 2 2 1 2 2 0 0 0 6 (Route.bc (Route.ab part21)) (Route.bc (Route.ab part22))))
private theorem part24 : Route 4 5 5 3 11 2 2 :=
  (Route.split 4 5 2 3 0 3 5 6 2 0 2 (Route.bc (Route.ab part9)) (Route.bc (Route.ab part23)))
private theorem part25 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part26 : Route 1 1 2 0 1 2 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 1 0 (Route.bc part0) (Route.bc (Route.ab part25)))
private theorem part27 : Route 1 2 2 0 3 0 1 :=
  (Route.split 1 2 1 1 0 0 1 2 0 0 1 (Route.bc part1) (Route.bc (Route.ab part26)))
private theorem part28 : Route 1 2 3 0 4 0 1 :=
  (Route.split 1 2 1 2 0 0 1 3 0 0 1 (Route.bc part1) part27)
private theorem part29 : Route 2 2 3 0 1 4 1 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 0 0 1 4 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part28))))
private theorem part30 : Route 2 2 5 0 2 6 1 :=
  (Route.split 2 2 2 3 0 0 1 1 2 4 1 (Route.bc part3) part29)
private theorem part31 : Route 2 2 3 0 2 4 0 :=
  (Route.bc (Route.split 2 3 1 1 0 0 1 1 0 0 4 (Route.bc (Route.ab part11)) (Route.bc (Route.ab part11))))
private theorem part32 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part10) (Route.bc part10)))
private theorem part33 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part2)))
private theorem part34 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part33))
private theorem part35 : Route 2 3 3 1 3 1 1 :=
  (Route.split 2 3 1 2 0 1 2 1 0 1 1 (Route.bc (Route.ab part32)) (Route.bc part34))
private theorem part36 : Route 2 3 5 1 7 1 1 :=
  (Route.split 2 3 2 3 0 1 4 3 0 1 1 (Route.bc (Route.ab part31)) part35)
private theorem part37 : Route 2 5 5 1 13 1 2 :=
  (Route.bc (Route.split 2 5 2 3 0 1 6 7 1 1 1 (Route.bc (Route.ab part30)) (Route.bc part36)))
private theorem part38 : Route 5 5 6 4 3 4 10 :=
  (Route.split 5 5 2 4 1 3 1 2 2 2 10 (Route.bc (Route.ab part37)) (Route.bc (Route.ab part24)))
private theorem part39 : Route 5 5 10 7 5 6 7 :=
  (Route.split 5 5 4 6 3 4 2 3 2 4 7 (Route.bc (Route.ab part24)) part38)
private theorem part40 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part41 : Route 1 1 5 0 1 4 0 :=
  (Route.split 1 1 2 3 0 0 0 1 2 2 0 part40 part10)
private theorem part42 : Route 1 2 5 0 2 4 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 1 1 0 0 4 (Route.bc part41) (Route.bc part41)))
private theorem part43 : Route 1 3 5 0 3 4 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 1 2 0 0 4 (Route.bc part41) (Route.bc part42)))
private theorem part44 : Route 2 3 5 0 3 8 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 1 0 0 4 4 0 0 3 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))))
private theorem part45 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part15)) (Route.bc part7))
private theorem part46 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part10) (Route.bc part32))
private theorem part47 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part46)) (Route.bc (Route.ab (Route.bc part46))))))
private theorem part48 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part47))))
private theorem part49 : Route 3 3 5 1 2 5 3 :=
  (Route.split 3 3 2 3 1 0 0 2 2 3 3 (Route.bc (Route.ab part45)) part48)
private theorem part50 : Route 3 5 5 1 13 2 3 :=
  (Route.bc (Route.split 3 5 2 3 0 1 8 5 0 3 2 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part49))))
private theorem part51 : Route 5 5 7 4 4 5 10 :=
  (Route.split 5 5 3 4 1 3 2 2 3 2 10 (Route.bc (Route.ab part50)) (Route.bc (Route.ab part24)))
private theorem part52 : Route 5 5 11 7 6 7 7 :=
  (Route.split 5 5 4 7 3 4 2 4 2 5 7 (Route.bc (Route.ab part24)) part51)
private theorem part53 : Route 5 5 21 14 11 13 0 :=
  (Route.split 5 5 10 11 7 7 5 6 6 7 0 part39 part52)
private theorem part54 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part15))))
private theorem part55 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part7) (Route.bc part54))
private theorem part56 : Route 2 4 5 1 5 4 1 :=
  (Route.split 2 4 2 3 0 1 2 3 2 2 1 (Route.bc part4) (Route.bc part55))
private theorem part57 : Route 2 3 5 1 7 3 0 :=
  (Route.split 2 3 2 3 0 1 4 3 1 2 0 (Route.bc (Route.ab part29)) (Route.bc part45))
private theorem part58 : Route 3 4 5 2 4 6 1 :=
  (Route.bc (Route.split 3 5 2 2 1 1 1 3 1 0 6 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part57))))
private theorem part59 : Route 4 5 5 3 10 2 3 :=
  (Route.split 4 5 2 3 1 2 4 6 1 1 3 (Route.bc (Route.ab part56)) (Route.bc (Route.ab part58)))
private theorem part60 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part3)
private theorem part61 : Route 2 3 5 0 4 4 2 :=
  (Route.split 2 3 2 3 0 0 1 3 2 2 2 (Route.bc part60) part47)
private theorem part62 : Route 3 3 5 2 2 7 0 :=
  (Route.bc (Route.split 3 5 1 2 1 1 0 2 0 0 7 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part21))))
private theorem part63 : Route 3 5 5 2 11 2 2 :=
  (Route.split 3 5 2 3 0 2 4 7 2 0 2 (Route.bc (Route.ab part61)) (Route.bc (Route.ab part62)))
private theorem part64 : Route 5 5 6 4 4 4 9 :=
  (Route.split 5 5 3 3 2 2 2 2 2 2 9 (Route.bc (Route.ab part63)) (Route.bc (Route.ab part63)))
private theorem part65 : Route 5 5 10 7 6 7 6 :=
  (Route.split 5 5 4 6 3 4 2 4 3 4 6 (Route.bc (Route.ab part59)) part64)
private theorem part66 : Route 2 2 5 0 2 3 2 :=
  (Route.split 2 2 2 3 0 0 1 1 1 2 2 part3 part60)
private theorem part67 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part5)) (Route.bc part7))
private theorem part68 : Route 2 3 5 1 3 2 2 :=
  (Route.split 2 3 2 3 1 0 0 3 1 1 2 (Route.bc part54) part67)
private theorem part69 : Route 2 5 5 1 5 2 4 :=
  (Route.bc (Route.split 2 5 2 3 0 1 2 3 2 2 2 (Route.bc part66) (Route.bc part68)))
private theorem part70 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part25)
private theorem part71 : Route 1 2 2 0 1 1 1 :=
  (Route.split 1 2 1 1 0 0 1 0 0 1 1 (Route.bc part1) (Route.bc part70))
private theorem part72 : Route 2 2 3 0 2 3 1 :=
  (Route.split 2 2 1 2 0 0 1 1 1 2 1 (Route.bc (Route.ab part71)) (Route.bc part3))
private theorem part73 : Route 2 3 3 0 5 1 2 :=
  (Route.split 2 3 1 2 0 0 2 3 0 1 2 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part72)))
private theorem part74 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part67))))
private theorem part75 : Route 3 3 5 0 3 4 5 :=
  (Route.split 3 3 2 3 0 0 2 1 1 3 5 (Route.bc (Route.ab (Route.bc part73))) part74)
private theorem part76 : Route 3 5 5 1 5 3 7 :=
  (Route.bc (Route.split 3 5 2 3 1 0 2 3 2 5 3 (Route.bc (Route.ab part68)) (Route.bc part75)))
private theorem part77 : Route 5 5 5 2 4 5 11 :=
  (Route.ab (Route.bc (Route.split 5 5 2 3 1 1 2 3 4 7 4 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part76)))))
private theorem part78 : Route 5 5 11 6 8 9 7 :=
  (Route.split 5 5 5 6 2 4 4 4 5 4 7 part77 part64)
private theorem part79 : Route 5 5 21 13 14 16 0 :=
  (Route.split 5 5 10 11 7 6 6 8 7 9 0 part65 part78)
private theorem part80 : Route 5 10 21 27 27 0 0 :=
  (Route.bc (Route.split 5 21 5 5 14 13 11 16 0 0 0 (Route.bc part53) (Route.bc (Route.ab part79))))
private theorem part81 : Route 10 10 21 54 0 0 0 :=
  (Route.bc (Route.split 10 21 5 5 27 27 0 0 0 0 0 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part80))))
theorem route_10_10_21 : Route 10 10 21 54 0 0 0 := part81
private theorem part82 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part60) (Route.bc part34))
private theorem part83 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part60) (Route.bc part60))
private theorem part84 : Route 2 3 8 1 4 7 1 :=
  (Route.split 2 3 4 4 1 0 2 2 3 4 1 part82 part83)
private theorem part85 : Route 2 3 16 2 8 14 0 :=
  (Route.split 2 3 8 8 1 1 4 4 7 7 0 part84 part84)
private theorem part86 : Route 2 3 3 2 3 0 0 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 1 0 0 0 0 3 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part16)))))
private theorem part87 : Route 3 3 3 3 0 0 2 :=
  (Route.split 3 3 1 2 1 2 0 0 0 0 2 (Route.bc (Route.ab part16)) (Route.bc (Route.ab part86)))
private theorem part88 : Route 3 3 5 3 2 4 0 :=
  (Route.split 3 3 2 3 0 3 2 0 2 2 0 (Route.bc (Route.ab part47)) (Route.bc part87))
private theorem part89 : Route 3 3 8 3 3 9 0 :=
  (Route.split 3 3 3 5 0 3 1 2 5 4 0 (Route.bc part74) part88)
private theorem part90 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part67)))
private theorem part91 : Route 3 3 8 0 4 12 3 :=
  (Route.split 3 3 4 4 0 0 2 2 6 6 3 part90 part90)
private theorem part92 : Route 3 3 16 3 7 21 0 :=
  (Route.split 3 3 8 8 3 0 3 4 9 12 0 part89 part91)
private theorem part93 : Route 3 5 16 5 35 5 0 :=
  (Route.bc (Route.split 3 16 2 3 2 3 14 21 0 0 5 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part92))))
private theorem part94 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part10)) (Route.bc part11))
private theorem part95 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part94)) (Route.bc (Route.ab (Route.bc part94))))))
private theorem part96 : Route 3 3 3 0 1 2 6 :=
  (Route.split 3 3 1 2 0 0 0 1 1 1 6 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part95)))
private theorem part97 : Route 1 1 4 0 1 3 0 :=
  (Route.split 1 1 2 2 0 0 0 1 2 1 0 part40 part1)
private theorem part98 : Route 1 2 4 0 2 3 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 1 1 0 0 3 (Route.bc part97) (Route.bc part97)))
private theorem part99 : Route 1 3 4 0 3 3 0 :=
  (Route.bc (Route.split 1 4 1 2 0 0 1 2 0 0 3 (Route.bc part97) (Route.bc part98)))
private theorem part100 : Route 3 3 4 1 2 6 1 :=
  (Route.ab (Route.bc (Route.split 3 4 1 2 0 1 3 3 0 1 2 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part82)))))
private theorem part101 : Route 3 3 7 1 3 12 1 :=
  (Route.split 3 3 3 4 0 1 1 2 6 6 1 (Route.bc part96) part100)
private theorem part102 : Route 1 2 3 0 2 1 1 :=
  (Route.split 1 2 1 2 0 0 1 1 0 1 1 (Route.bc part1) part71)
private theorem part103 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part102)) (Route.bc part60)))
private theorem part104 : Route 3 3 5 0 3 9 2 :=
  (Route.split 3 3 2 3 0 0 2 1 3 6 2 (Route.bc (Route.ab part103)) (Route.bc part96))
private theorem part105 : Route 3 3 9 1 5 15 1 :=
  (Route.split 3 3 4 5 1 0 2 3 6 9 1 part100 part104)
private theorem part106 : Route 3 3 16 2 8 27 0 :=
  (Route.split 3 3 7 9 1 1 3 5 12 15 0 part101 part105)
private theorem part107 : Route 3 6 16 5 48 5 0 :=
  (Route.bc (Route.split 3 16 3 3 2 3 27 21 0 0 5 (Route.bc (Route.ab part106)) (Route.bc (Route.ab part92))))
private theorem part108 : Route 3 11 16 10 83 0 0 :=
  (Route.bc (Route.split 3 16 5 6 5 5 35 48 0 0 0 (Route.bc part93) (Route.bc part107)))
private theorem part109 : Route 2 2 6 0 2 4 2 :=
  (Route.split 2 2 3 3 0 0 1 1 2 2 2 part60 part60)
private theorem part110 : Route 2 2 6 1 2 3 1 :=
  (Route.split 2 2 3 3 0 1 1 1 2 1 1 part60 part34)
private theorem part111 : Route 2 4 6 1 4 3 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 2 2 2 1 3 (Route.bc part109) (Route.bc part110)))
private theorem part112 : Route 2 4 12 2 8 6 2 :=
  (Route.split 2 4 6 6 1 1 4 4 3 3 2 part111 part111)
private theorem part113 : Route 3 4 6 2 4 2 5 :=
  (Route.split 3 4 3 3 1 1 2 2 1 1 5 (Route.bc part100) (Route.bc part100))
private theorem part114 : Route 2 3 3 0 3 0 4 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 2 2 3 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46)))))
private theorem part115 : Route 3 3 4 0 1 7 3 :=
  (Route.split 3 3 2 2 0 0 0 1 4 3 3 (Route.bc (Route.ab part114)) (Route.bc (Route.ab part67)))
private theorem part116 : Route 3 4 6 1 3 4 6 :=
  (Route.split 3 4 3 3 0 1 1 2 3 1 6 (Route.bc part115) (Route.bc part100))
private theorem part117 : Route 3 4 12 3 7 6 4 :=
  (Route.split 3 4 6 6 2 1 4 3 2 4 4 part113 part116)
private theorem part118 : Route 4 5 12 5 12 5 6 :=
  (Route.bc (Route.split 4 12 2 3 2 3 6 6 2 4 5 (Route.bc (Route.ab part112)) (Route.bc (Route.ab part117))))
private theorem part119 : Route 2 3 5 0 5 5 1 :=
  (Route.split 2 3 2 3 0 0 2 3 2 3 1 (Route.bc (Route.ab part60)) (Route.bc part67))
private theorem part120 : Route 2 5 7 1 10 2 4 :=
  (Route.split 2 5 3 4 0 1 5 5 1 1 4 (Route.bc part119) (Route.bc part56))
private theorem part121 : Route 2 5 12 2 15 4 3 :=
  (Route.split 2 5 5 7 1 1 5 10 2 2 3 part69 part120)
private theorem part122 : Route 4 5 12 4 13 8 6 :=
  (Route.ab (Route.bc (Route.split 5 12 2 2 2 2 4 4 3 3 13 (Route.bc (Route.ab part121)) (Route.bc (Route.ab part121)))))
private theorem part123 : Route 5 8 12 9 13 8 12 :=
  (Route.bc (Route.split 5 12 4 4 5 4 5 8 6 6 8 (Route.bc (Route.ab part118)) (Route.bc (Route.ab part122))))
private theorem part124 : Route 5 8 12 8 16 9 12 :=
  (Route.bc (Route.split 5 12 4 4 4 4 8 8 6 6 9 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122))))
private theorem part125 : Route 5 12 16 17 29 24 0 :=
  (Route.split 5 12 8 8 9 8 13 16 12 12 0 (Route.bc part123) (Route.bc part124))
private theorem part126 : Route 2 3 6 1 6 1 2 :=
  (Route.split 2 3 3 3 1 0 3 3 0 1 2 part45 part67)
private theorem part127 : Route 2 5 6 1 10 1 4 :=
  (Route.bc (Route.split 2 6 2 3 0 1 4 6 2 2 1 (Route.bc (Route.ab part109)) (Route.bc part126)))
private theorem part128 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part3 part33)
private theorem part129 : Route 2 2 7 1 2 4 1 :=
  (Route.split 2 2 3 4 0 1 1 1 2 2 1 part60 part128)
private theorem part130 : Route 2 3 7 1 6 2 2 :=
  (Route.split 2 3 3 4 0 1 3 3 1 1 2 part67 part55)
private theorem part131 : Route 2 5 7 2 10 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 1 4 6 1 2 1 (Route.bc (Route.ab part129)) (Route.bc part130)))
private theorem part132 : Route 2 5 13 3 20 2 2 :=
  (Route.split 2 5 6 7 1 2 10 10 1 1 2 part127 part131)
private theorem part133 : Route 4 5 13 6 17 4 4 :=
  (Route.ab (Route.bc (Route.split 5 13 2 2 3 3 2 2 2 2 17 (Route.bc (Route.ab part132)) (Route.bc (Route.ab part132)))))
private theorem part134 : Route 5 8 13 12 8 11 8 :=
  (Route.bc (Route.split 5 13 4 4 6 6 4 4 4 4 11 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part133))))
private theorem part135 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part60 part54)
private theorem part136 : Route 2 4 6 2 2 3 2 :=
  (Route.bc (Route.split 2 6 2 2 1 1 1 1 1 1 3 (Route.bc part135) (Route.bc part135)))
private theorem part137 : Route 4 5 6 3 7 1 8 :=
  (Route.bc (Route.split 4 6 2 3 2 1 3 4 2 6 1 (Route.bc (Route.ab part136)) (Route.bc (Route.ab part116))))
private theorem part138 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part139 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part138 part3)
private theorem part140 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part6 part139)
private theorem part141 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 1 0 0 1 2 3 1 part54 part139)
private theorem part142 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part140) (Route.bc part141)))
private theorem part143 : Route 2 3 4 0 4 0 4 :=
  (Route.split 2 3 2 2 0 0 2 2 0 0 4 (Route.bc part31) (Route.bc part31))
private theorem part144 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 1 0 1 0 2 4 3 (Route.bc (Route.ab part55)) (Route.bc (Route.ab part143))))
private theorem part145 : Route 3 4 7 1 2 6 6 :=
  (Route.split 3 4 3 4 0 1 1 1 3 3 6 (Route.bc part115) part144)
private theorem part146 : Route 4 5 7 2 11 1 9 :=
  (Route.bc (Route.split 4 7 2 3 1 1 5 6 3 6 1 (Route.bc (Route.ab part142)) (Route.bc (Route.ab part145))))
private theorem part147 : Route 4 5 13 5 18 2 6 :=
  (Route.split 4 5 6 7 3 2 7 11 1 1 6 part137 part146)
private theorem part148 : Route 5 8 13 11 6 12 10 :=
  (Route.bc (Route.split 5 13 4 4 6 5 4 2 4 6 12 (Route.bc (Route.ab part133)) (Route.bc (Route.ab part147))))
private theorem part149 : Route 5 13 16 23 14 18 0 :=
  (Route.split 5 13 8 8 12 11 8 6 8 10 0 (Route.bc part134) (Route.bc part148))
private theorem part150 : Route 5 16 25 40 43 0 1 :=
  (Route.split 5 16 12 13 17 23 29 14 0 0 1 (Route.bc part125) (Route.bc part149))
private theorem part151 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part31)) (Route.bc part34))
private theorem part152 : Route 3 4 5 1 3 4 5 :=
  (Route.split 3 4 2 3 1 0 1 2 1 3 5 (Route.bc (Route.ab part151)) (Route.bc part90))
private theorem part153 : Route 3 4 7 2 4 5 4 :=
  (Route.bc (Route.split 3 7 2 2 1 1 2 2 2 2 5 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part130))))
private theorem part154 : Route 3 4 12 3 7 9 3 :=
  (Route.split 3 4 5 7 1 2 3 4 4 5 3 part152 part153)
private theorem part155 : Route 4 6 12 6 15 4 7 :=
  (Route.bc (Route.split 4 12 3 3 3 3 9 6 3 4 4 (Route.bc (Route.ab part154)) (Route.bc (Route.ab part117))))
private theorem part156 : Route 6 8 12 12 8 9 14 :=
  (Route.bc (Route.split 6 12 4 4 6 6 4 4 7 7 9 (Route.bc (Route.ab part155)) (Route.bc (Route.ab part155))))
private theorem part157 : Route 3 3 4 0 3 5 3 :=
  (Route.split 3 3 2 2 0 0 2 1 2 3 3 (Route.bc (Route.ab part47)) (Route.bc (Route.ab part67)))
private theorem part158 : Route 3 4 6 1 11 4 2 :=
  (Route.split 3 4 3 3 1 0 6 5 1 3 2 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part157)))
private theorem part159 : Route 2 3 4 0 3 6 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 3 3 0 0 3 (Route.bc (Route.ab part99)) (Route.bc (Route.ab part99)))))
private theorem part160 : Route 3 4 4 1 9 1 2 :=
  (Route.split 3 4 2 2 0 1 6 3 0 1 2 (Route.bc (Route.ab part159)) (Route.bc (Route.ab part82)))
private theorem part161 : Route 3 4 6 1 13 4 1 :=
  (Route.split 3 4 2 4 0 1 4 9 2 2 1 (Route.bc (Route.ab part83)) (Route.bc part160))
private theorem part162 : Route 3 6 8 2 24 3 3 :=
  (Route.split 3 6 4 4 1 1 11 13 2 1 3 (Route.bc part158) (Route.bc part161))
private theorem part163 : Route 1 3 4 1 6 0 0 :=
  (Route.split 1 3 2 2 0 1 4 2 0 0 0 (Route.bc part11) (Route.bc part15))
private theorem part164 : Route 2 3 4 2 5 0 0 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 1 1 0 0 0 0 5 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part163)))))
private theorem part165 : Route 3 3 4 3 0 4 0 :=
  (Route.bc (Route.split 3 4 1 2 1 2 0 0 0 0 4 (Route.bc (Route.ab part163)) (Route.bc (Route.ab part164))))
private theorem part166 : Route 3 3 8 3 1 11 0 :=
  (Route.split 3 3 4 4 0 3 1 0 7 4 0 part115 part165)
private theorem part167 : Route 3 6 8 3 23 1 3 :=
  (Route.bc (Route.split 3 8 3 3 0 3 12 11 3 0 1 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part166))))
private theorem part168 : Route 6 6 8 5 4 21 6 :=
  (Route.bc (Route.split 6 8 3 3 2 3 3 1 3 3 21 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part167))))
private theorem part169 : Route 6 6 8 4 6 22 6 :=
  (Route.bc (Route.split 6 8 3 3 2 2 3 3 3 3 22 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part162))))
private theorem part170 : Route 6 8 12 9 10 12 17 :=
  (Route.split 6 8 6 6 5 4 4 6 6 6 17 (Route.bc part168) (Route.bc part169))
private theorem part171 : Route 6 12 16 21 18 31 0 :=
  (Route.split 6 12 8 8 12 9 8 10 14 17 0 (Route.bc part156) (Route.bc part170))
private theorem part172 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part5) (Route.bc part5))
private theorem part173 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part172)) (Route.bc (Route.ab part151))))
private theorem part174 : Route 3 4 6 1 5 4 5 :=
  (Route.split 3 4 3 3 0 1 2 3 3 1 5 (Route.bc part90) (Route.bc part173))
private theorem part175 : Route 3 6 8 2 10 10 3 :=
  (Route.split 3 6 4 4 1 1 5 5 5 5 3 (Route.bc part174) (Route.bc part174))
private theorem part176 : Route 3 4 4 1 5 2 4 :=
  (Route.bc (Route.split 3 4 2 2 0 1 2 3 3 1 2 (Route.bc (Route.ab part8)) (Route.bc (Route.ab part82))))
private theorem part177 : Route 3 4 7 1 8 5 4 :=
  (Route.split 3 4 3 4 0 1 3 5 3 2 4 (Route.bc part157) part176)
private theorem part178 : Route 3 4 7 2 3 4 5 :=
  (Route.split 3 4 3 4 1 1 2 1 1 3 5 (Route.bc part100) part144)
private theorem part179 : Route 3 7 8 3 11 9 3 :=
  (Route.split 3 7 4 4 1 2 8 3 4 5 3 (Route.bc part177) (Route.bc part178))
private theorem part180 : Route 3 8 13 5 21 6 7 :=
  (Route.split 3 8 6 7 2 3 10 11 3 3 7 (Route.bc part175) (Route.bc part179))
private theorem part181 : Route 3 4 13 3 6 8 4 :=
  (Route.split 3 4 6 7 1 2 3 3 4 4 4 part116 part178)
private theorem part182 : Route 3 8 13 6 12 5 8 :=
  (Route.bc (Route.split 3 13 4 4 3 3 6 6 4 4 5 (Route.bc part181) (Route.bc part181)))
private theorem part183 : Route 3 13 16 11 33 15 0 :=
  (Route.split 3 13 8 8 5 6 21 12 7 8 0 (Route.bc part180) (Route.bc part182))
private theorem part184 : Route 6 13 16 22 22 30 0 :=
  (Route.ab (Route.bc (Route.split 13 16 3 3 11 11 15 15 0 0 22 (Route.bc (Route.ab part183)) (Route.bc (Route.ab part183)))))
private theorem part185 : Route 6 16 25 43 40 0 9 :=
  (Route.split 6 16 12 13 21 22 18 22 0 0 9 (Route.bc part171) (Route.bc part184))
private theorem part186 : Route 11 16 25 83 0 0 10 :=
  (Route.ab (Route.bc (Route.split 16 25 5 6 40 43 0 0 1 9 0 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part185)))))
private theorem part187 : Route 11 16 28 93 0 0 0 :=
  (Route.split 11 16 3 25 10 83 0 0 0 0 0 (Route.bc (Route.ab part108)) part186)
theorem route_11_16_28 : Route 11 16 28 93 0 0 0 := part187
private theorem part188 : Route 2 3 3 2 0 1 1 :=
  (Route.split 2 3 1 2 1 1 0 0 0 1 1 (Route.bc (Route.ab part15)) (Route.bc part54))
private theorem part189 : Route 2 3 6 2 3 2 1 :=
  (Route.split 2 3 3 3 2 0 0 3 1 1 1 part188 part67)
private theorem part190 : Route 3 6 6 3 7 2 6 :=
  (Route.bc (Route.split 3 6 2 4 2 1 2 5 1 5 2 (Route.bc (Route.ab part189)) (Route.bc part174)))
private theorem part191 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part102)) (Route.bc part34)))
private theorem part192 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part191))))
private theorem part193 : Route 3 3 6 1 3 4 4 :=
  (Route.split 3 3 3 3 0 1 1 2 3 1 4 part74 (Route.ab part192))
private theorem part194 : Route 3 6 6 2 8 2 8 :=
  (Route.bc (Route.split 3 6 3 3 1 1 4 4 4 4 2 (Route.bc (Route.ab part193)) (Route.bc (Route.ab part193))))
private theorem part195 : Route 6 6 6 5 4 5 14 :=
  (Route.bc (Route.split 6 6 3 3 3 2 2 2 6 8 5 (Route.bc (Route.ab part190)) (Route.bc (Route.ab part194))))
private theorem part196 : Route 6 6 12 10 9 9 9 :=
  (Route.split 6 6 6 6 5 5 5 4 4 5 9 (Route.ab part195) part195)
private theorem part197 : Route 2 3 5 0 3 3 3 :=
  (Route.split 2 3 2 3 0 0 0 3 2 1 3 (Route.bc part6) part67)
private theorem part198 : Route 2 2 4 0 2 4 1 :=
  (Route.split 2 2 2 2 0 0 1 1 2 2 1 (Route.bc part3) (Route.bc part3))
private theorem part199 : Route 2 3 4 0 7 2 1 :=
  (Route.bc (Route.split 2 4 1 2 0 0 3 4 0 1 2 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part198))))
private theorem part200 : Route 3 4 5 1 4 2 6 :=
  (Route.split 3 4 2 3 0 1 2 2 1 1 6 (Route.bc (Route.ab part199)) (Route.bc part100))
private theorem part201 : Route 3 5 6 1 7 9 2 :=
  (Route.split 3 5 2 4 0 1 3 4 3 6 2 (Route.bc (Route.ab part197)) (Route.bc part200))
private theorem part202 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part32) (Route.bc part32))
private theorem part203 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part202)) (Route.bc (Route.ab part55))))
private theorem part204 : Route 3 3 7 1 4 4 4 :=
  (Route.split 3 3 3 4 0 1 1 3 3 1 4 part74 (Route.ab part203))
private theorem part205 : Route 3 6 7 2 8 3 8 :=
  (Route.bc (Route.split 3 7 3 3 1 1 4 4 4 4 3 (Route.bc part204) (Route.bc part204)))
private theorem part206 : Route 3 6 12 3 15 5 7 :=
  (Route.split 3 6 5 7 1 2 7 8 2 3 7 (Route.bc part201) part205)
private theorem part207 : Route 3 3 4 2 2 2 2 :=
  (Route.split 3 3 2 2 1 1 1 1 1 1 2 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35)))
private theorem part208 : Route 3 3 6 3 3 3 1 :=
  (Route.split 3 3 2 4 1 2 1 2 1 2 1 (Route.bc (Route.ab part35)) part207)
private theorem part209 : Route 3 3 6 0 2 6 5 :=
  (Route.split 3 3 3 3 0 0 1 1 3 3 5 part74 part74)
private theorem part210 : Route 3 6 6 3 5 3 6 :=
  (Route.bc (Route.split 3 6 3 3 3 0 3 2 1 5 3 (Route.bc part208) (Route.bc part209)))
private theorem part211 : Route 3 6 12 6 12 5 3 :=
  (Route.split 3 6 6 6 3 3 5 7 3 2 3 part210 part190)
private theorem part212 : Route 6 6 12 9 9 10 10 :=
  (Route.ab (Route.bc (Route.split 6 12 3 3 3 6 5 5 7 3 9 (Route.bc (Route.ab part206)) (Route.bc (Route.ab part211)))))
private theorem part213 : Route 6 12 12 19 18 0 19 :=
  (Route.bc (Route.split 6 12 6 6 10 9 9 9 9 10 0 (Route.bc part196) (Route.bc part212)))
private theorem part214 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part94)) (Route.bc (Route.ab part94)))))
private theorem part215 : Route 2 3 6 1 9 1 1 :=
  (Route.split 2 3 3 3 0 1 6 3 0 1 1 part214 part35)
private theorem part216 : Route 2 3 6 1 9 3 0 :=
  (Route.split 2 3 3 3 0 1 6 3 1 2 0 part95 (Route.bc part45))
private theorem part217 : Route 3 4 6 2 4 8 1 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 1 0 1 8 (Route.bc (Route.ab part216)) (Route.bc (Route.ab part215))))
private theorem part218 : Route 3 6 6 3 5 2 7 :=
  (Route.split 3 6 2 4 1 2 1 4 1 1 7 (Route.bc (Route.ab part215)) (Route.bc part217))
private theorem part219 : Route 3 6 12 5 13 4 5 :=
  (Route.split 3 6 6 6 2 3 8 5 2 2 5 part194 part218)
private theorem part220 : Route 3 3 12 2 7 7 3 :=
  (Route.split 3 3 6 6 1 1 4 3 3 4 3 (Route.ab part193) part193)
private theorem part221 : Route 3 6 12 4 14 5 6 :=
  (Route.bc (Route.split 3 12 3 3 2 2 7 7 3 3 5 (Route.bc part220) (Route.bc part220)))
private theorem part222 : Route 6 6 12 9 9 9 11 :=
  (Route.bc (Route.split 6 12 3 3 5 4 4 5 5 6 9 (Route.bc (Route.ab part219)) (Route.bc (Route.ab part221))))
private theorem part223 : Route 6 12 12 18 19 0 21 :=
  (Route.bc (Route.split 6 12 6 6 9 9 9 10 11 10 0 (Route.bc part222) (Route.bc (Route.ab part212))))
private theorem part224 : Route 12 12 12 37 0 0 40 :=
  (Route.bc (Route.split 12 12 6 6 19 18 0 0 19 21 0 (Route.bc (Route.ab part213)) (Route.bc (Route.ab part223))))
private theorem part225 : Route 3 3 7 2 3 4 3 :=
  (Route.split 3 3 3 4 1 1 2 1 1 3 3 (Route.ab part192) part203)
private theorem part226 : Route 3 6 7 3 8 2 7 :=
  (Route.bc (Route.split 3 7 3 3 1 2 4 4 4 3 2 (Route.bc part204) (Route.bc (Route.ab part225))))
private theorem part227 : Route 2 3 7 1 5 5 1 :=
  (Route.split 2 3 3 4 0 1 3 2 2 3 1 part47 part82)
private theorem part228 : Route 3 6 7 3 8 3 6 :=
  (Route.bc (Route.split 3 7 2 4 1 2 5 3 1 5 3 (Route.bc (Route.ab part227)) (Route.bc part178)))
private theorem part229 : Route 6 6 7 6 5 5 13 :=
  (Route.bc (Route.split 6 7 3 3 3 3 2 3 7 6 5 (Route.bc (Route.ab part226)) (Route.bc (Route.ab part228))))
private theorem part230 : Route 6 6 13 11 9 10 8 :=
  (Route.split 6 6 6 7 5 6 4 5 5 5 8 part195 part229)
private theorem part231 : Route 3 3 4 0 3 3 5 :=
  (Route.split 3 3 2 2 0 0 1 2 2 1 5 (Route.bc (Route.ab part73)) (Route.bc (Route.ab (Route.bc part73))))
private theorem part232 : Route 3 3 7 1 4 5 4 :=
  (Route.split 3 3 3 4 1 0 1 3 2 3 4 part192 part231)
private theorem part233 : Route 3 6 7 2 9 3 8 :=
  (Route.bc (Route.split 3 7 3 3 1 1 4 5 4 4 3 (Route.bc part204) (Route.bc (Route.ab part232))))
private theorem part234 : Route 6 6 7 5 6 6 14 :=
  (Route.bc (Route.split 6 7 3 3 3 2 3 3 6 8 6 (Route.bc (Route.ab part228)) (Route.bc (Route.ab part233))))
private theorem part235 : Route 6 6 13 10 10 11 9 :=
  (Route.split 6 6 6 7 5 5 4 6 5 6 9 part195 part234)
private theorem part236 : Route 6 12 13 21 19 0 17 :=
  (Route.bc (Route.split 6 13 6 6 11 10 9 10 8 9 0 (Route.bc part230) (Route.bc part235)))
private theorem part237 : Route 3 6 13 6 13 6 3 :=
  (Route.split 3 6 6 7 3 3 5 8 3 3 3 part210 part228)
private theorem part238 : Route 1 3 5 0 5 0 2 :=
  (Route.split 1 3 2 3 0 0 2 3 0 0 2 (Route.bc part32) part46)
private theorem part239 : Route 2 3 5 2 3 1 1 :=
  (Route.split 2 3 2 3 1 1 0 3 1 0 1 (Route.bc part54) part45)
private theorem part240 : Route 3 3 5 2 1 3 3 :=
  (Route.bc (Route.split 3 5 1 2 0 2 0 1 2 1 3 (Route.bc (Route.ab part238)) (Route.bc (Route.ab part239))))
private theorem part241 : Route 3 3 5 0 2 3 6 :=
  (Route.split 3 3 2 3 0 0 1 1 1 2 6 (Route.bc (Route.ab part95)) part96)
private theorem part242 : Route 3 5 6 2 5 9 1 :=
  (Route.split 3 5 3 3 2 0 3 2 3 6 1 (Route.bc (Route.ab part240)) (Route.bc part241))
private theorem part243 : Route 3 3 4 0 2 2 6 :=
  (Route.split 3 3 2 2 0 0 1 1 1 1 6 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part95)))
private theorem part244 : Route 3 4 6 1 5 10 1 :=
  (Route.split 3 4 3 3 1 0 3 2 4 6 1 (Route.bc (Route.ab part203)) (Route.bc part243))
private theorem part245 : Route 3 6 8 2 10 2 9 :=
  (Route.split 3 6 4 4 1 1 5 5 1 1 9 (Route.bc part244) (Route.bc part244))
private theorem part246 : Route 3 6 13 4 15 3 7 :=
  (Route.split 3 6 5 8 2 2 5 10 1 2 7 (Route.bc part242) part245)
private theorem part247 : Route 6 6 13 10 9 9 10 :=
  (Route.bc (Route.split 6 13 3 3 6 4 6 3 3 7 9 (Route.bc (Route.ab part237)) (Route.bc (Route.ab part246))))
private theorem part248 : Route 3 3 6 0 4 4 5 :=
  (Route.split 3 3 3 3 0 0 1 3 3 1 5 part74 (Route.ab part74))
private theorem part249 : Route 3 6 6 1 8 3 9 :=
  (Route.bc (Route.split 3 6 3 3 1 0 4 4 4 5 3 (Route.bc (Route.ab part193)) (Route.bc part248)))
private theorem part250 : Route 3 6 13 3 16 6 7 :=
  (Route.split 3 6 6 7 1 2 8 8 3 3 7 part249 part205)
private theorem part251 : Route 6 6 13 9 10 12 10 :=
  (Route.ab (Route.bc (Route.split 6 13 3 3 3 6 6 6 7 3 10 (Route.bc (Route.ab part250)) (Route.bc (Route.ab part237)))))
private theorem part252 : Route 6 12 13 19 21 0 20 :=
  (Route.bc (Route.split 6 13 6 6 10 9 9 12 10 10 0 (Route.bc part247) (Route.bc (Route.ab part251))))
private theorem part253 : Route 12 12 13 40 0 0 37 :=
  (Route.bc (Route.split 12 13 6 6 21 19 0 0 17 20 0 (Route.bc (Route.ab part236)) (Route.bc (Route.ab part252))))
private theorem part254 : Route 12 12 25 77 0 0 0 :=
  (Route.split 12 12 12 13 37 40 0 0 0 0 0 part224 part253)
theorem route_12_12_25 : Route 12 12 25 77 0 0 0 := part254
private theorem part255 : Route 3 3 5 1 3 4 3 :=
  (Route.split 3 3 2 3 1 0 1 2 1 3 3 (Route.bc (Route.ab part35)) part48)
private theorem part256 : Route 3 5 7 2 6 8 3 :=
  (Route.split 3 5 3 4 1 1 3 3 3 5 3 (Route.bc part255) (Route.bc part152))
private theorem part257 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part12 part25)
private theorem part258 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part257)
private theorem part259 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part258) (Route.bc part10)))
private theorem part260 : Route 2 2 3 1 1 3 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 1 2 1 0 0 1 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part259)))))
private theorem part261 : Route 2 3 3 1 5 0 1 :=
  (Route.split 2 3 1 2 0 1 2 3 0 0 1 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part260)))
private theorem part262 : Route 3 3 3 1 1 1 5 :=
  (Route.split 3 3 1 2 0 1 0 1 1 0 5 (Route.bc (Route.ab part94)) (Route.bc (Route.ab (Route.bc part261))))
private theorem part263 : Route 3 3 5 1 2 2 5 :=
  (Route.split 3 3 2 3 0 1 1 1 1 1 5 (Route.bc (Route.ab part95)) part262)
private theorem part264 : Route 3 5 7 2 6 11 1 :=
  (Route.split 3 5 3 4 1 1 2 4 5 6 1 (Route.bc part263) (Route.bc part200))
private theorem part265 : Route 5 6 7 4 19 4 4 :=
  (Route.bc (Route.split 5 7 3 3 2 2 8 11 3 1 4 (Route.bc (Route.ab part256)) (Route.bc (Route.ab part264))))
private theorem part266 : Route 2 5 6 1 6 5 2 :=
  (Route.split 2 5 3 3 1 0 3 3 2 3 2 (Route.bc part68) (Route.bc part197))
private theorem part267 : Route 4 5 6 2 5 10 4 :=
  (Route.ab (Route.bc (Route.split 5 6 2 2 1 1 5 5 2 2 5 (Route.bc (Route.ab part266)) (Route.bc (Route.ab part266)))))
private theorem part268 : Route 5 6 7 4 19 5 3 :=
  (Route.split 5 6 3 4 2 2 9 10 1 4 3 (Route.bc (Route.ab part242)) (Route.bc (Route.ab part267)))
private theorem part269 : Route 6 7 10 8 9 7 15 :=
  (Route.split 6 7 5 5 4 4 4 5 4 3 15 (Route.bc (Route.ab part265)) (Route.bc (Route.ab part268)))
private theorem part270 : Route 2 2 5 1 2 2 1 :=
  (Route.split 2 2 2 3 0 1 1 1 1 1 1 part3 part34)
private theorem part271 : Route 2 4 5 1 4 2 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 2 2 2 1 2 (Route.bc part66) (Route.bc part270)))
private theorem part272 : Route 2 5 7 2 7 5 1 :=
  (Route.split 2 5 3 4 1 1 3 4 2 3 1 (Route.bc part68) (Route.bc part271))
private theorem part273 : Route 2 5 7 1 7 6 2 :=
  (Route.split 2 5 3 4 0 1 3 4 3 3 2 (Route.bc part197) (Route.bc part271))
private theorem part274 : Route 2 7 10 3 14 3 4 :=
  (Route.split 2 7 5 5 2 1 7 7 1 2 4 (Route.bc part272) (Route.bc part273))
private theorem part275 : Route 4 7 10 6 11 6 8 :=
  (Route.ab (Route.bc (Route.split 7 10 2 2 3 3 3 3 4 4 11 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part274)))))
private theorem part276 : Route 6 7 10 9 8 9 12 :=
  (Route.ab (Route.bc (Route.split 7 10 2 4 3 6 3 6 4 8 8 (Route.bc (Route.ab part274)) (Route.bc (Route.ab part275)))))
private theorem part277 : Route 7 10 12 17 16 27 0 :=
  (Route.split 7 10 6 6 8 9 7 9 15 12 0 (Route.bc (Route.ab part269)) (Route.bc (Route.ab part276)))
private theorem part278 : Route 3 7 10 4 12 6 6 :=
  (Route.split 3 7 5 5 2 2 6 6 3 3 6 (Route.bc part256) (Route.bc part256))
private theorem part279 : Route 2 3 7 1 11 1 1 :=
  (Route.split 2 3 3 4 0 1 6 5 0 1 1 part214 part151)
private theorem part280 : Route 3 3 7 1 4 11 1 :=
  (Route.split 3 3 3 4 0 1 1 3 6 5 1 (Route.bc part96) part173)
private theorem part281 : Route 3 5 7 2 5 10 2 :=
  (Route.bc (Route.split 3 7 2 3 1 1 1 4 1 1 10 (Route.bc (Route.ab part279)) (Route.bc part280)))
private theorem part282 : Route 3 5 7 1 8 11 2 :=
  (Route.split 3 5 3 4 0 1 4 4 5 6 2 (Route.bc (Route.ab part75)) (Route.bc part200))
private theorem part283 : Route 3 7 10 3 13 4 9 :=
  (Route.split 3 7 5 5 2 1 5 8 2 2 9 (Route.bc part281) (Route.bc part282))
private theorem part284 : Route 6 7 10 7 9 10 15 :=
  (Route.ab (Route.bc (Route.split 7 10 3 3 4 3 6 4 6 9 9 (Route.bc (Route.ab part278)) (Route.bc (Route.ab part283)))))
private theorem part285 : Route 3 5 7 3 4 8 2 :=
  (Route.split 3 5 3 4 2 1 1 3 3 5 2 (Route.bc part240) (Route.bc part152))
private theorem part286 : Route 5 6 7 5 18 2 4 :=
  (Route.bc (Route.split 5 7 3 3 2 3 10 8 2 2 2 (Route.bc (Route.ab part281)) (Route.bc (Route.ab part285))))
private theorem part287 : Route 6 7 10 9 7 7 14 :=
  (Route.split 6 7 5 5 4 5 5 2 3 4 14 (Route.bc (Route.ab part268)) (Route.bc (Route.ab part286)))
private theorem part288 : Route 7 10 12 16 17 29 0 :=
  (Route.split 7 10 6 6 7 9 10 7 15 14 0 (Route.bc (Route.ab part284)) (Route.bc (Route.ab part287)))
private theorem part289 : Route 10 12 14 33 56 0 0 :=
  (Route.split 10 12 7 7 17 16 27 29 0 0 0 (Route.bc (Route.ab part277)) (Route.bc (Route.ab part288)))
private theorem part290 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part60)) part95)
private theorem part291 : Route 3 4 5 1 4 7 2 :=
  (Route.bc (Route.split 3 5 2 2 1 0 1 3 1 1 7 (Route.bc (Route.ab part36)) (Route.bc (Route.ab part290))))
private theorem part292 : Route 2 4 4 0 4 2 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 2 2 2 2 2 (Route.bc part4) (Route.bc part4)))
private theorem part293 : Route 3 4 4 2 2 1 5 :=
  (Route.split 3 4 2 2 0 2 2 0 1 0 5 (Route.bc (Route.ab part199)) (Route.bc (Route.ab part164)))
private theorem part294 : Route 4 4 5 2 3 9 2 :=
  (Route.split 4 4 2 3 0 2 2 1 4 5 2 (Route.bc (Route.ab part292)) (Route.bc (Route.ab part293)))
private theorem part295 : Route 4 5 7 3 16 4 2 :=
  (Route.split 4 5 3 4 1 2 7 9 2 2 2 (Route.bc (Route.ab part291)) (Route.bc (Route.ab part294)))
private theorem part296 : Route 5 7 8 6 8 4 13 :=
  (Route.split 5 7 4 4 3 3 4 4 2 2 13 (Route.bc (Route.ab part295)) (Route.bc (Route.ab part295)))
private theorem part297 : Route 2 2 5 0 1 4 2 :=
  (Route.split 2 2 2 3 0 0 0 1 2 2 2 part138 part60)
private theorem part298 : Route 2 2 5 1 1 3 1 :=
  (Route.split 2 2 2 3 1 0 0 1 1 2 1 part33 part60)
private theorem part299 : Route 2 4 5 1 2 3 3 :=
  (Route.bc (Route.split 2 5 2 2 0 1 1 1 2 1 3 (Route.bc part297) (Route.bc part298)))
private theorem part300 : Route 2 5 7 1 6 5 3 :=
  (Route.split 2 5 3 4 0 1 4 2 2 3 3 (Route.bc part61) (Route.bc part299))
private theorem part301 : Route 3 5 7 1 6 12 2 :=
  (Route.split 3 5 3 4 0 1 2 4 6 6 2 (Route.bc part241) (Route.bc part200))
private theorem part302 : Route 5 5 7 2 5 17 5 :=
  (Route.ab (Route.bc (Route.split 5 7 2 3 1 1 5 12 3 2 5 (Route.bc (Route.ab part300)) (Route.bc (Route.ab part301)))))
private theorem part303 : Route 5 7 9 5 9 7 14 :=
  (Route.split 5 7 4 5 3 2 4 5 2 5 14 (Route.bc (Route.ab part295)) (Route.bc part302))
private theorem part304 : Route 5 7 17 11 17 11 8 :=
  (Route.split 5 7 8 9 6 5 8 9 4 7 8 part296 part303)
private theorem part305 : Route 5 14 17 22 34 0 16 :=
  (Route.bc (Route.split 5 17 7 7 11 11 17 17 8 8 0 (Route.bc part304) (Route.bc part304)))
private theorem part306 : Route 2 3 7 1 10 4 0 :=
  (Route.split 2 3 3 4 1 0 3 7 2 2 0 (Route.bc part45) part199)
private theorem part307 : Route 2 3 7 1 10 2 1 :=
  (Route.split 2 3 3 4 0 1 5 5 1 1 1 part73 part151)
private theorem part308 : Route 3 4 7 2 6 9 1 :=
  (Route.bc (Route.split 3 7 2 2 1 1 4 2 0 1 9 (Route.bc (Route.ab part306)) (Route.bc (Route.ab part307))))
private theorem part309 : Route 3 4 7 1 6 10 2 :=
  (Route.split 3 4 2 5 0 1 2 4 3 7 2 (Route.bc (Route.ab part8)) part291)
private theorem part310 : Route 3 7 8 3 12 3 8 :=
  (Route.split 3 7 4 4 2 1 6 6 1 2 8 (Route.bc part308) (Route.bc part309))
private theorem part311 : Route 3 7 9 4 10 4 7 :=
  (Route.split 3 7 4 5 1 3 6 4 2 2 7 (Route.bc part309) (Route.bc part285))
private theorem part312 : Route 3 7 17 7 22 7 4 :=
  (Route.split 3 7 8 9 3 4 12 10 3 4 4 part310 part311)
private theorem part313 : Route 2 4 4 1 6 1 2 :=
  (Route.bc (Route.split 2 4 2 2 0 1 4 2 1 1 1 (Route.bc (Route.ab part198)) (Route.bc (Route.ab part128))))
private theorem part314 : Route 2 4 7 1 13 3 1 :=
  (Route.split 2 4 3 4 0 1 7 6 1 2 1 (Route.bc part199) (Route.bc part313))
private theorem part315 : Route 4 4 7 2 6 12 2 :=
  (Route.bc (Route.split 4 7 2 2 1 1 3 3 1 1 12 (Route.bc (Route.ab part314)) (Route.bc (Route.ab part314))))
private theorem part316 : Route 2 3 4 0 6 4 0 :=
  (Route.split 2 3 2 2 0 0 3 3 2 2 0 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6)))
private theorem part317 : Route 3 4 4 1 5 1 5 :=
  (Route.split 3 4 2 2 0 1 4 1 0 1 5 (Route.bc (Route.ab part316)) (Route.bc (Route.ab part151)))
private theorem part318 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 1 0 1 1 1 2 2 (Route.bc part128) (Route.bc part139)))
private theorem part319 : Route 4 4 4 2 1 4 6 :=
  (Route.ab (Route.bc (Route.split 4 4 2 2 1 1 2 2 3 3 1 (Route.bc (Route.ab part318)) (Route.bc (Route.ab part318)))))
private theorem part320 : Route 4 4 7 3 2 11 3 :=
  (Route.split 4 4 3 4 1 2 1 1 5 6 3 (Route.bc (Route.ab part317)) (Route.bc part319))
private theorem part321 : Route 4 7 8 5 8 5 9 :=
  (Route.split 4 7 4 4 2 3 6 2 2 3 9 (Route.bc part315) (Route.bc part320))
private theorem part322 : Route 2 4 7 1 7 6 1 :=
  (Route.split 2 4 3 4 1 0 3 4 2 4 1 (Route.bc part55) (Route.bc part292))
private theorem part323 : Route 2 7 9 2 14 3 5 :=
  (Route.split 2 7 4 5 1 1 7 7 1 2 5 (Route.bc part322) (Route.bc part273))
private theorem part324 : Route 4 7 9 4 12 6 10 :=
  (Route.ab (Route.bc (Route.split 7 9 2 2 2 2 3 3 5 5 12 (Route.bc (Route.ab part323)) (Route.bc (Route.ab part323)))))
private theorem part325 : Route 4 7 17 9 20 11 5 :=
  (Route.split 4 7 8 9 5 4 8 12 5 6 5 part321 part324)
private theorem part326 : Route 7 7 17 16 13 18 9 :=
  (Route.ab (Route.bc (Route.split 7 17 3 4 7 9 7 11 4 5 13 (Route.bc (Route.ab part312)) (Route.bc (Route.ab part325)))))
private theorem part327 : Route 3 4 4 2 2 2 4 :=
  (Route.split 3 4 2 2 1 1 1 1 1 1 4 (Route.bc (Route.ab part151)) (Route.bc (Route.ab part151)))
private theorem part328 : Route 3 4 7 3 3 8 1 :=
  (Route.split 3 4 3 4 1 2 1 2 4 4 1 (Route.bc part203) (Route.bc part327))
private theorem part329 : Route 3 7 8 4 9 3 7 :=
  (Route.split 3 7 4 4 3 1 3 6 1 2 7 (Route.bc part328) (Route.bc part309))
private theorem part330 : Route 3 7 17 8 19 7 3 :=
  (Route.split 3 7 8 9 4 4 9 10 3 4 3 part329 part311)
private theorem part331 : Route 4 4 7 2 5 13 2 :=
  (Route.split 4 4 2 5 0 2 2 3 4 9 2 (Route.bc (Route.ab part292)) part294)
private theorem part332 : Route 4 7 8 4 10 4 11 :=
  (Route.split 4 7 4 4 2 2 5 5 2 2 11 (Route.bc part331) (Route.bc part331))
private theorem part333 : Route 2 3 5 1 4 3 1 :=
  (Route.split 2 3 2 3 1 0 1 3 1 2 1 (Route.bc part34) part47)
private theorem part334 : Route 3 4 5 3 4 2 2 :=
  (Route.bc (Route.split 3 5 2 2 2 1 1 3 1 1 2 (Route.bc (Route.ab part239)) (Route.bc (Route.ab part333))))
private theorem part335 : Route 1 2 2 0 0 0 2 :=
  (Route.split 1 2 1 1 0 0 0 0 0 0 2 (Route.bc part40) (Route.bc part40))
private theorem part336 : Route 2 2 4 0 3 5 0 :=
  (Route.split 2 2 1 3 0 0 0 3 2 3 0 (Route.bc (Route.ab part335)) part7)
private theorem part337 : Route 2 4 4 0 10 0 3 :=
  (Route.split 2 4 2 2 0 0 5 5 0 0 3 (Route.bc (Route.ab part336)) (Route.bc (Route.ab part336)))
private theorem part338 : Route 1 2 4 1 3 0 0 :=
  (Route.split 1 2 2 2 0 1 2 1 0 0 0 part2 part14)
private theorem part339 : Route 1 2 4 0 6 1 0 :=
  (Route.bc (Route.split 1 4 1 1 0 0 3 3 0 0 1 (Route.bc (Route.ab part97)) (Route.bc (Route.ab part97))))
private theorem part340 : Route 1 4 4 1 9 0 0 :=
  (Route.split 1 4 2 2 1 0 3 6 0 0 0 (Route.bc part338) (Route.bc part339))
private theorem part341 : Route 3 4 4 1 9 0 3 :=
  (Route.ab (Route.bc (Route.split 4 4 1 2 1 0 0 0 0 3 9 (Route.bc (Route.ab part340)) (Route.bc (Route.ab part337)))))
private theorem part342 : Route 4 4 5 1 0 6 9 :=
  (Route.split 4 4 2 3 0 1 0 0 3 3 9 (Route.bc (Route.ab part337)) (Route.bc (Route.ab part341)))
private theorem part343 : Route 4 5 7 4 2 11 3 :=
  (Route.split 4 5 3 4 3 1 2 0 2 9 3 (Route.bc (Route.ab part334)) (Route.bc part342))
private theorem part344 : Route 4 7 9 6 7 5 9 :=
  (Route.split 4 7 4 5 2 4 5 2 2 3 9 (Route.bc part331) (Route.bc part343))
private theorem part345 : Route 4 7 17 10 17 9 5 :=
  (Route.split 4 7 8 9 4 6 10 7 4 5 5 part332 part344)
private theorem part346 : Route 7 7 17 18 9 16 8 :=
  (Route.ab (Route.bc (Route.split 7 17 3 4 8 10 7 9 3 5 9 (Route.bc (Route.ab part330)) (Route.bc (Route.ab part345)))))
private theorem part347 : Route 7 14 17 34 22 0 17 :=
  (Route.bc (Route.split 7 17 7 7 16 18 13 9 9 8 0 (Route.bc part326) (Route.bc part346)))
private theorem part348 : Route 12 14 17 56 0 0 33 :=
  (Route.ab (Route.bc (Route.split 14 17 5 7 22 34 0 0 16 17 0 (Route.bc (Route.ab part305)) (Route.bc (Route.ab part347)))))
private theorem part349 : Route 12 14 27 89 0 0 0 :=
  (Route.split 12 14 10 17 33 56 0 0 0 0 0 (Route.bc (Route.ab part289)) part348)
theorem route_12_14_27 : Route 12 14 27 89 0 0 0 := part349

end RectangularH3.SplitRoute26
