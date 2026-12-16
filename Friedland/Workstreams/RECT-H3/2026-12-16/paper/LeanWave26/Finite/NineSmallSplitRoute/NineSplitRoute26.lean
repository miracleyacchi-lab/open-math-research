import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part2 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part3 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab (Route.bc part2))))
private theorem part4 : Route 2 2 3 0 1 2 2 :=
  (Route.split 2 2 1 2 0 0 0 1 1 1 2 (Route.bc (Route.ab part2)) part3)
private theorem part5 : Route 1 2 3 0 3 0 1 :=
  (Route.split 1 2 1 2 0 0 1 2 0 0 1 (Route.bc part1) part2)
private theorem part6 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part7 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part8 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part7)
private theorem part9 : Route 1 1 3 1 0 0 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 0 0 part0 part8)
private theorem part10 : Route 1 2 3 1 2 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 0 0 0 0 (Route.bc (Route.ab part6)) (Route.bc part9)))
private theorem part11 : Route 2 2 3 1 0 2 1 :=
  (Route.bc (Route.split 2 3 1 1 0 1 0 0 1 0 2 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part10))))
private theorem part12 : Route 2 3 4 1 4 3 0 :=
  (Route.split 2 3 2 2 0 1 2 2 2 1 0 (Route.bc (Route.ab part4)) (Route.bc (Route.ab part11)))
private theorem part13 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part6)) (Route.bc (Route.ab part6))))
private theorem part14 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part6)) (Route.bc part13))
private theorem part15 : Route 2 3 3 0 6 1 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 1 1 0 6 (Route.bc (Route.ab part14)) (Route.bc (Route.ab (Route.bc part14))))))
private theorem part16 : Route 2 3 5 0 8 3 1 :=
  (Route.split 2 3 2 3 0 0 2 6 2 1 1 (Route.bc (Route.ab part4)) part15)
private theorem part17 : Route 2 3 9 1 12 6 0 :=
  (Route.split 2 3 4 5 1 0 4 8 3 3 0 part12 part16)
private theorem part18 : Route 3 4 9 2 12 11 0 :=
  (Route.bc (Route.split 3 9 2 2 1 1 6 6 0 0 11 (Route.bc (Route.ab part17)) (Route.bc (Route.ab part17))))
private theorem part19 : Route 3 6 9 3 18 10 0 :=
  (Route.bc (Route.split 3 9 2 4 1 2 6 12 0 0 10 (Route.bc (Route.ab part17)) (Route.bc part18)))
private theorem part20 : Route 6 6 9 6 15 20 0 :=
  (Route.ab (Route.bc (Route.split 6 9 3 3 3 3 10 10 0 0 15 (Route.bc (Route.ab part19)) (Route.bc (Route.ab part19)))))
private theorem part21 : Route 2 2 3 0 0 3 2 :=
  (Route.bc (Route.split 2 3 1 1 0 0 0 0 1 1 3 (Route.bc (Route.ab part5)) (Route.bc (Route.ab part5))))
private theorem part22 : Route 2 3 3 0 0 3 3 :=
  (Route.split 2 3 1 2 0 0 0 0 1 2 3 (Route.bc (Route.ab part5)) (Route.bc part21))
private theorem part23 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part24 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part23)
private theorem part25 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part24)
private theorem part26 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part25) (Route.bc (Route.ab part6))))
private theorem part27 : Route 2 3 3 0 2 2 3 :=
  (Route.bc (Route.split 2 3 1 2 0 0 1 1 1 2 2 (Route.bc (Route.ab part26)) (Route.bc part4)))
private theorem part28 : Route 2 3 6 0 2 5 3 :=
  (Route.split 2 3 3 3 0 0 0 2 3 2 3 part22 part27)
private theorem part29 : Route 2 2 6 0 1 5 2 :=
  (Route.split 2 2 3 3 0 0 0 1 3 2 2 part21 part4)
private theorem part30 : Route 2 2 6 1 1 4 1 :=
  (Route.split 2 2 3 3 0 1 1 0 2 2 1 part4 part11)
private theorem part31 : Route 2 4 6 1 2 4 3 :=
  (Route.bc (Route.split 2 6 2 2 0 1 1 1 2 1 4 (Route.bc part29) (Route.bc part30)))
private theorem part32 : Route 2 6 7 1 4 6 4 :=
  (Route.split 2 6 3 4 0 1 2 2 3 3 4 (Route.bc part28) (Route.bc part31))
private theorem part33 : Route 2 2 2 0 0 2 2 :=
  (Route.split 2 2 1 1 0 0 0 0 1 1 2 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2)))
private theorem part34 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 0 1 1 0 0 0 0 (Route.bc part1) (Route.bc part8))
private theorem part35 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 0 1 0 0 1 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part34)))
private theorem part36 : Route 2 2 4 1 0 3 1 :=
  (Route.split 2 2 2 2 0 1 0 0 2 1 1 part33 part35)
private theorem part37 : Route 2 2 7 1 1 5 1 :=
  (Route.split 2 2 3 4 0 1 1 0 2 3 1 part4 part36)
private theorem part38 : Route 2 2 4 0 1 3 2 :=
  (Route.split 2 2 2 2 0 0 0 1 2 1 2 part33 part3)
private theorem part39 : Route 2 2 7 0 1 6 2 :=
  (Route.split 2 2 3 4 0 0 0 1 3 3 2 part21 part38)
private theorem part40 : Route 2 4 7 1 2 5 3 :=
  (Route.bc (Route.split 2 7 2 2 0 1 1 1 2 1 5 (Route.bc part39) (Route.bc part37)))
private theorem part41 : Route 2 6 7 2 3 4 4 :=
  (Route.bc (Route.split 2 7 2 4 1 1 1 2 1 3 4 (Route.bc part37) (Route.bc part40)))
private theorem part42 : Route 4 6 7 3 2 10 8 :=
  (Route.ab (Route.bc (Route.split 6 7 2 2 1 2 6 4 4 4 2 (Route.bc (Route.ab part32)) (Route.bc (Route.ab part41)))))
private theorem part43 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part6) (Route.bc part6)))
private theorem part44 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part6) (Route.bc part43))
private theorem part45 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part46 : Route 2 3 3 0 3 1 3 :=
  (Route.split 2 3 1 2 0 0 0 3 1 0 3 (Route.bc (Route.ab part5)) (Route.bc part45))
private theorem part47 : Route 3 3 3 0 1 3 5 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 1 2 3 3 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part46))))
private theorem part48 : Route 2 3 3 0 3 2 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 2 2 0 3 (Route.bc (Route.ab part44)) (Route.bc (Route.ab (Route.bc part44))))))
private theorem part49 : Route 3 3 3 0 2 3 4 :=
  (Route.bc (Route.split 3 3 1 2 0 0 0 2 2 2 3 (Route.bc (Route.ab part44)) (Route.bc (Route.ab part48))))
private theorem part50 : Route 3 3 6 0 3 9 3 :=
  (Route.split 3 3 3 3 0 0 1 2 5 4 3 (Route.bc part47) (Route.bc part49))
private theorem part51 : Route 2 3 4 0 6 0 3 :=
  (Route.split 2 3 2 2 0 0 3 3 0 0 3 (Route.bc part45) (Route.bc part45))
private theorem part52 : Route 2 3 6 0 9 0 3 :=
  (Route.split 2 3 2 4 0 0 3 6 0 0 3 (Route.bc part45) part51)
private theorem part53 : Route 2 3 3 0 6 0 2 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 0 0 0 0 1 1 6 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part14)))))
private theorem part54 : Route 2 3 6 0 9 2 2 :=
  (Route.split 2 3 3 3 0 0 3 6 2 0 2 part48 part53)
private theorem part55 : Route 3 4 6 0 2 9 5 :=
  (Route.bc (Route.split 3 6 2 2 0 0 0 2 3 2 9 (Route.bc (Route.ab part52)) (Route.bc (Route.ab part54))))
private theorem part56 : Route 3 6 7 0 5 8 9 :=
  (Route.split 3 6 3 4 0 0 3 2 3 5 9 (Route.bc part50) (Route.bc part55))
private theorem part57 : Route 5 6 7 2 3 12 13 :=
  (Route.ab (Route.bc (Route.split 6 7 2 3 2 0 4 8 4 9 3 (Route.bc (Route.ab part41)) (Route.bc (Route.ab part56)))))
private theorem part58 : Route 6 7 9 5 22 21 0 :=
  (Route.split 6 7 4 5 3 2 10 12 8 13 0 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part57)))
private theorem part59 : Route 6 9 13 11 37 0 15 :=
  (Route.split 6 9 6 7 6 5 15 22 0 0 15 (Route.bc part20) (Route.bc part58))
private theorem part60 : Route 9 12 13 22 0 26 30 :=
  (Route.bc (Route.split 9 13 6 6 11 11 0 0 15 15 26 (Route.bc (Route.ab part59)) (Route.bc (Route.ab part59))))
private theorem part61 : Route 3 3 4 0 6 6 0 :=
  (Route.split 3 3 2 2 0 0 3 3 3 3 0 (Route.bc (Route.ab part22)) (Route.bc (Route.ab part22)))
private theorem part62 : Route 1 3 4 0 6 2 0 :=
  (Route.split 1 3 2 2 0 0 3 3 1 1 0 (Route.bc part5) (Route.bc part5))
private theorem part63 : Route 2 2 3 0 2 4 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 2 2 0 0 2 (Route.bc (Route.ab part43)) (Route.bc (Route.ab part43)))))
private theorem part64 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part2)) (Route.ab part35))
private theorem part65 : Route 2 3 4 1 5 1 1 :=
  (Route.split 2 3 2 2 0 1 4 1 0 1 1 (Route.bc (Route.ab part63)) (Route.bc part64))
private theorem part66 : Route 3 3 4 1 3 5 1 :=
  (Route.bc (Route.split 3 4 1 2 0 1 2 1 0 1 5 (Route.bc (Route.ab part62)) (Route.bc (Route.ab part65))))
private theorem part67 : Route 3 4 6 1 9 1 5 :=
  (Route.split 3 4 3 3 0 1 6 3 0 1 5 (Route.bc part61) (Route.bc part66))
private theorem part68 : Route 2 3 3 1 0 2 2 :=
  (Route.split 2 3 1 2 0 1 0 0 1 1 2 (Route.bc (Route.ab part5)) (Route.bc part11))
private theorem part69 : Route 2 3 6 1 3 3 2 :=
  (Route.split 2 3 3 3 0 1 3 0 1 2 2 part46 part68)
private theorem part70 : Route 2 3 4 1 2 3 1 :=
  (Route.split 2 3 2 2 0 1 1 1 2 1 1 (Route.bc part4) (Route.bc part64))
private theorem part71 : Route 2 3 6 1 3 5 1 :=
  (Route.split 2 3 2 4 0 1 1 2 2 3 1 (Route.bc part4) part70)
private theorem part72 : Route 3 4 6 2 8 2 3 :=
  (Route.bc (Route.split 3 6 2 2 1 1 3 5 2 1 2 (Route.bc (Route.ab part69)) (Route.bc (Route.ab part71))))
private theorem part73 : Route 4 6 6 3 3 7 8 :=
  (Route.bc (Route.split 4 6 3 3 1 2 1 2 5 3 7 (Route.bc (Route.ab part67)) (Route.bc (Route.ab part72))))
private theorem part74 : Route 4 4 6 2 1 8 6 :=
  (Route.ab (Route.bc (Route.split 4 6 2 2 1 1 4 4 3 3 1 (Route.bc (Route.ab part31)) (Route.bc (Route.ab part31)))))
private theorem part75 : Route 4 6 7 4 3 9 6 :=
  (Route.split 4 6 3 4 2 2 2 1 3 6 6 (Route.bc (Route.ab part72)) (Route.bc part74))
private theorem part76 : Route 4 6 13 7 6 17 3 :=
  (Route.split 4 6 6 7 3 4 3 3 8 9 3 (Route.bc part73) part75)
private theorem part77 : Route 2 3 4 0 2 4 2 :=
  (Route.split 2 3 2 2 0 0 1 1 2 2 2 (Route.bc part4) (Route.bc part4))
private theorem part78 : Route 2 3 7 0 5 6 2 :=
  (Route.split 2 3 3 4 0 0 3 2 2 4 2 part48 part77)
private theorem part79 : Route 2 7 7 1 7 5 5 :=
  (Route.split 2 7 3 4 0 1 5 2 2 3 5 (Route.bc part78) (Route.bc part40))
private theorem part80 : Route 2 7 13 3 10 9 3 :=
  (Route.split 2 7 6 7 2 1 3 7 4 5 3 (Route.bc part41) part79)
private theorem part81 : Route 4 7 13 6 7 18 6 :=
  (Route.ab (Route.bc (Route.split 7 13 2 2 3 3 9 9 3 3 7 (Route.bc (Route.ab part80)) (Route.bc (Route.ab part80)))))
private theorem part82 : Route 4 13 13 13 13 9 11 :=
  (Route.split 4 13 6 7 7 6 6 7 3 6 11 (Route.bc part76) (Route.bc part81))
private theorem part83 : Route 1 1 5 0 2 3 0 :=
  (Route.split 1 1 2 3 0 0 1 1 1 2 0 part1 part6)
private theorem part84 : Route 1 2 5 0 4 3 0 :=
  (Route.bc (Route.split 1 5 1 1 0 0 2 2 0 0 3 (Route.bc part83) (Route.bc part83)))
private theorem part85 : Route 1 3 5 0 6 3 0 :=
  (Route.bc (Route.split 1 5 1 2 0 0 2 4 0 0 3 (Route.bc part83) (Route.bc part84)))
private theorem part86 : Route 2 3 3 1 3 0 2 :=
  (Route.split 2 3 1 2 1 0 0 3 0 0 2 (Route.bc (Route.ab part10)) (Route.bc part45))
private theorem part87 : Route 2 3 5 1 5 4 0 :=
  (Route.split 2 3 2 3 0 1 2 3 2 2 0 (Route.bc (Route.ab part4)) (Route.bc part86))
private theorem part88 : Route 3 3 5 1 5 7 0 :=
  (Route.ab (Route.bc (Route.split 3 5 1 2 0 1 3 4 0 0 5 (Route.bc (Route.ab part85)) (Route.bc (Route.ab part87)))))
private theorem part89 : Route 3 5 6 2 14 0 4 :=
  (Route.split 3 5 3 3 1 1 7 7 0 0 4 (Route.bc (Route.ab part88)) (Route.bc (Route.ab part88)))
private theorem part90 : Route 2 3 4 0 3 2 3 :=
  (Route.split 2 3 2 2 0 0 0 3 2 0 3 (Route.bc part21) (Route.bc part45))
private theorem part91 : Route 2 3 7 1 3 4 2 :=
  (Route.split 2 3 3 4 1 0 0 3 2 2 2 part68 part90)
private theorem part92 : Route 3 3 4 0 2 6 3 :=
  (Route.split 3 3 2 2 0 0 1 1 3 3 3 (Route.bc (Route.ab part46)) (Route.bc (Route.ab part46)))
private theorem part93 : Route 3 3 7 0 4 10 3 :=
  (Route.split 3 3 3 4 0 0 2 2 4 6 3 (Route.bc part49) part92)
private theorem part94 : Route 3 5 7 1 14 3 5 :=
  (Route.bc (Route.split 3 7 2 3 1 0 4 10 2 3 3 (Route.bc (Route.ab part91)) (Route.bc (Route.ab part93))))
private theorem part95 : Route 3 5 13 3 28 3 3 :=
  (Route.split 3 5 6 7 2 1 14 14 0 3 3 part89 part94)
private theorem part96 : Route 5 6 13 6 6 25 6 :=
  (Route.bc (Route.split 5 13 3 3 3 3 3 3 3 3 25 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part95))))
private theorem part97 : Route 2 5 6 1 13 1 3 :=
  (Route.bc (Route.split 2 6 2 3 1 0 4 9 1 2 1 (Route.bc (Route.ab part30)) (Route.bc part54)))
private theorem part98 : Route 2 3 4 0 5 2 2 :=
  (Route.split 2 3 2 2 0 0 1 4 2 0 2 (Route.bc part4) (Route.bc (Route.ab part63)))
private theorem part99 : Route 2 3 7 0 11 2 2 :=
  (Route.split 2 3 3 4 0 0 6 5 0 2 2 part53 part98)
private theorem part100 : Route 2 5 7 1 16 1 3 :=
  (Route.bc (Route.split 2 7 2 3 1 0 5 11 1 2 1 (Route.bc (Route.ab part37)) (Route.bc part99)))
private theorem part101 : Route 2 5 13 2 29 2 2 :=
  (Route.split 2 5 6 7 1 1 13 16 1 1 2 part97 part100)
private theorem part102 : Route 4 5 13 4 27 4 4 :=
  (Route.ab (Route.bc (Route.split 5 13 2 2 2 2 2 2 2 2 27 (Route.bc (Route.ab part101)) (Route.bc (Route.ab part101)))))
private theorem part103 : Route 5 7 13 7 7 24 7 :=
  (Route.bc (Route.split 5 13 3 4 3 4 3 4 3 4 24 (Route.bc (Route.ab part95)) (Route.bc (Route.ab part102))))
private theorem part104 : Route 5 13 13 13 13 13 18 :=
  (Route.split 5 13 6 7 6 7 6 7 6 7 18 (Route.bc part96) (Route.bc part103))
private theorem part105 : Route 9 13 13 26 0 22 29 :=
  (Route.ab (Route.bc (Route.split 13 13 4 5 13 13 9 13 11 18 0 (Route.bc (Route.ab part82)) (Route.bc (Route.ab part104)))))
private theorem part106 : Route 9 13 25 48 0 59 0 :=
  (Route.split 9 13 12 13 22 26 0 0 30 29 0 (Route.bc part60) (Route.bc part105))
private theorem part107 : Route 2 2 4 0 3 3 1 :=
  (Route.split 2 2 2 2 0 0 1 2 2 1 1 (Route.bc part3) (Route.ab (Route.bc part3)))
private theorem part108 : Route 2 2 6 0 4 5 1 :=
  (Route.split 2 2 2 4 0 0 1 3 2 3 1 (Route.bc part3) part107)
private theorem part109 : Route 2 4 6 0 5 5 3 :=
  (Route.bc (Route.split 2 6 2 2 0 0 1 4 2 1 5 (Route.bc part29) (Route.bc part108)))
private theorem part110 : Route 2 6 8 1 7 6 4 :=
  (Route.split 2 6 4 4 0 1 5 2 3 3 4 (Route.bc part109) (Route.bc part31))
private theorem part111 : Route 2 3 4 0 0 4 3 :=
  (Route.split 2 3 2 2 0 0 0 0 2 2 3 (Route.bc part21) (Route.bc part21))
private theorem part112 : Route 2 3 4 1 0 3 2 :=
  (Route.split 2 3 2 2 0 1 0 0 2 1 2 (Route.bc part21) (Route.bc part11))
private theorem part113 : Route 2 4 6 1 0 5 3 :=
  (Route.split 2 4 3 3 0 1 0 0 3 2 3 (Route.bc part111) (Route.bc part112))
private theorem part114 : Route 2 2 4 1 1 2 1 :=
  (Route.split 2 2 2 2 0 1 1 0 1 1 1 part3 part35)
private theorem part115 : Route 2 4 4 1 2 2 3 :=
  (Route.bc (Route.split 2 4 2 2 0 1 1 1 2 1 2 (Route.bc part38) (Route.bc part114)))
private theorem part116 : Route 2 4 6 1 3 5 2 :=
  (Route.split 2 4 2 4 0 1 1 2 2 3 2 (Route.bc part38) (Route.bc part115))
private theorem part117 : Route 2 6 8 2 3 5 4 :=
  (Route.split 2 6 4 4 1 1 0 3 3 2 4 (Route.bc part113) (Route.bc part116))
private theorem part118 : Route 2 8 12 3 10 8 4 :=
  (Route.split 2 8 6 6 1 2 7 3 4 4 4 (Route.bc part110) (Route.bc part117))
private theorem part119 : Route 2 4 6 1 5 4 2 :=
  (Route.bc (Route.split 2 6 2 2 0 1 4 1 1 1 4 (Route.bc part108) (Route.bc part30)))
private theorem part120 : Route 2 6 8 2 7 5 3 :=
  (Route.split 2 6 4 4 1 1 2 5 3 2 3 (Route.bc part31) (Route.bc part119))
private theorem part121 : Route 2 8 12 4 10 7 3 :=
  (Route.split 2 8 6 6 2 2 3 7 4 3 3 (Route.bc part117) (Route.bc part120))
private theorem part122 : Route 2 12 16 7 20 7 4 :=
  (Route.split 2 12 8 8 3 4 10 10 4 3 4 (Route.bc part118) (Route.bc part121))
private theorem part123 : Route 4 12 16 14 13 14 8 :=
  (Route.ab (Route.bc (Route.split 12 16 2 2 7 7 7 7 4 4 13 (Route.bc (Route.ab part122)) (Route.bc (Route.ab part122)))))
private theorem part124 : Route 2 3 8 0 3 6 3 :=
  (Route.split 2 3 4 4 0 0 0 3 4 2 3 part111 part90)
private theorem part125 : Route 2 3 8 1 3 5 2 :=
  (Route.split 2 3 4 4 0 1 3 0 2 3 2 part90 part112)
private theorem part126 : Route 2 6 8 1 6 5 5 :=
  (Route.bc (Route.split 2 8 3 3 0 1 3 3 3 2 5 (Route.bc part124) (Route.bc part125)))
private theorem part127 : Route 2 4 4 0 2 3 4 :=
  (Route.bc (Route.split 2 4 2 2 0 0 1 1 2 2 3 (Route.bc part38) (Route.bc part38)))
private theorem part128 : Route 2 4 8 1 4 5 3 :=
  (Route.split 2 4 4 4 0 1 2 2 3 2 3 part127 part115)
private theorem part129 : Route 2 7 8 2 7 4 5 :=
  (Route.bc (Route.split 2 8 3 4 1 1 3 4 2 3 4 (Route.bc part125) (Route.bc part128)))
private theorem part130 : Route 2 8 13 3 13 10 3 :=
  (Route.split 2 8 6 7 1 2 6 7 5 5 3 (Route.bc part126) (Route.bc part129))
private theorem part131 : Route 2 2 7 0 2 5 2 :=
  (Route.split 2 2 3 4 0 0 1 1 2 3 2 part4 part38)
private theorem part132 : Route 2 2 13 1 3 9 1 :=
  (Route.split 2 2 6 7 1 0 1 2 4 5 1 part30 part131)
private theorem part133 : Route 2 4 13 2 6 8 2 :=
  (Route.bc (Route.split 2 13 2 2 1 1 3 3 1 1 8 (Route.bc part132) (Route.bc part132)))
private theorem part134 : Route 2 8 13 4 12 6 4 :=
  (Route.bc (Route.split 2 13 4 4 2 2 6 6 2 2 6 (Route.bc part133) (Route.bc part133)))
private theorem part135 : Route 4 8 13 7 9 16 7 :=
  (Route.ab (Route.bc (Route.split 8 13 2 2 3 4 10 6 3 4 9 (Route.bc (Route.ab part130)) (Route.bc (Route.ab part134)))))
private theorem part136 : Route 4 13 16 14 18 14 9 :=
  (Route.split 4 13 8 8 7 7 9 9 7 7 9 (Route.bc part135) (Route.bc part135))
private theorem part137 : Route 4 16 25 28 31 17 0 :=
  (Route.split 4 16 12 13 14 14 13 18 8 9 0 (Route.bc part123) (Route.bc part136))
private theorem part138 : Route 1 4 5 0 8 3 0 :=
  (Route.bc (Route.split 1 5 2 2 0 0 4 4 0 0 3 (Route.bc part84) (Route.bc part84)))
private theorem part139 : Route 1 5 8 0 16 0 3 :=
  (Route.split 1 5 4 4 0 0 8 8 0 0 3 (Route.bc part138) (Route.bc part138))
private theorem part140 : Route 2 2 8 0 2 6 2 :=
  (Route.split 2 2 4 4 0 0 1 1 3 3 2 part38 part38)
private theorem part141 : Route 2 3 4 1 3 1 2 :=
  (Route.split 2 3 2 2 0 1 3 0 0 1 2 (Route.bc part45) (Route.bc part11))
private theorem part142 : Route 2 3 8 1 9 1 2 :=
  (Route.split 2 3 4 4 0 1 6 3 0 1 2 part51 part141)
private theorem part143 : Route 2 5 8 1 15 1 4 :=
  (Route.bc (Route.split 2 8 2 3 0 1 6 9 2 2 1 (Route.bc (Route.ab part140)) (Route.bc part142)))
private theorem part144 : Route 3 5 8 1 15 1 7 :=
  (Route.ab (Route.bc (Route.split 5 8 1 2 0 1 0 1 3 4 15 (Route.bc (Route.ab part139)) (Route.bc (Route.ab part143)))))
private theorem part145 : Route 1 3 4 0 4 0 2 :=
  (Route.split 1 3 2 2 0 0 2 2 0 0 2 (Route.bc part43) (Route.bc part43))
private theorem part146 : Route 3 3 4 1 1 3 4 :=
  (Route.bc (Route.split 3 4 1 2 0 1 0 1 2 2 3 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part141))))
private theorem part147 : Route 3 4 5 1 7 6 1 :=
  (Route.split 3 4 2 3 0 1 4 3 2 4 1 (Route.bc (Route.ab part77)) (Route.bc (Route.ab part146)))
private theorem part148 : Route 3 5 8 2 14 2 5 :=
  (Route.split 3 5 4 4 1 1 7 7 1 1 5 (Route.bc part147) (Route.bc part147))
private theorem part149 : Route 5 6 8 3 3 13 12 :=
  (Route.bc (Route.split 5 8 3 3 1 2 1 2 7 5 13 (Route.bc (Route.ab part144)) (Route.bc (Route.ab part148))))
private theorem part150 : Route 2 6 8 2 6 4 4 :=
  (Route.bc (Route.split 2 8 3 3 1 1 3 3 2 2 4 (Route.bc part125) (Route.bc part125)))
private theorem part151 : Route 3 4 4 2 2 2 4 :=
  (Route.bc (Route.split 3 4 2 2 1 1 1 1 2 2 2 (Route.bc (Route.ab part141)) (Route.bc (Route.ab part141))))
private theorem part152 : Route 3 4 6 3 3 6 1 :=
  (Route.split 3 4 2 4 1 2 1 2 2 4 1 (Route.bc (Route.ab part141)) (Route.bc part151))
private theorem part153 : Route 3 6 8 3 5 6 6 :=
  (Route.split 3 6 4 4 0 3 2 3 5 1 6 (Route.bc part55) (Route.bc part152))
private theorem part154 : Route 5 6 8 5 3 10 10 :=
  (Route.ab (Route.bc (Route.split 6 8 2 3 2 3 4 6 4 6 3 (Route.bc (Route.ab part150)) (Route.bc (Route.ab part153)))))
private theorem part155 : Route 5 6 16 8 6 23 7 :=
  (Route.split 5 6 8 8 3 5 3 3 13 10 7 part149 part154)
private theorem part156 : Route 5 12 16 16 12 15 14 :=
  (Route.bc (Route.split 5 16 6 6 8 8 6 6 7 7 15 (Route.bc part155) (Route.bc part155)))
private theorem part157 : Route 4 5 7 2 15 2 6 :=
  (Route.ab (Route.bc (Route.split 5 7 2 2 1 1 1 1 3 3 15 (Route.bc (Route.ab part100)) (Route.bc (Route.ab part100)))))
private theorem part158 : Route 5 7 8 4 4 12 13 :=
  (Route.split 5 7 4 4 2 2 2 2 6 6 13 (Route.bc (Route.ab part157)) (Route.bc (Route.ab part157)))
private theorem part159 : Route 5 8 13 7 7 25 9 :=
  (Route.split 5 8 6 7 3 4 3 4 12 13 9 (Route.bc part149) (Route.bc part158))
private theorem part160 : Route 2 2 8 1 2 5 1 :=
  (Route.split 2 2 4 4 0 1 1 1 3 2 1 part38 part114)
private theorem part161 : Route 2 5 8 2 5 4 3 :=
  (Route.bc (Route.split 2 8 2 3 1 1 2 3 1 2 4 (Route.bc part160) (Route.bc part125)))
private theorem part162 : Route 2 3 5 0 7 2 2 :=
  (Route.split 2 3 2 3 0 0 4 3 0 2 2 (Route.bc (Route.ab part63)) part48)
private theorem part163 : Route 3 4 5 0 4 7 4 :=
  (Route.bc (Route.split 3 5 2 2 0 0 2 2 2 2 7 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part162))))
private theorem part164 : Route 2 3 5 1 6 0 2 :=
  (Route.split 2 3 2 3 0 1 3 3 0 0 2 (Route.bc part45) part86)
private theorem part165 : Route 3 4 5 1 2 6 4 :=
  (Route.bc (Route.split 3 5 2 2 0 1 2 0 2 2 6 (Route.bc (Route.ab part162)) (Route.bc (Route.ab part164))))
private theorem part166 : Route 3 5 8 1 6 8 6 :=
  (Route.split 3 5 4 4 0 1 4 2 4 4 6 (Route.bc part163) (Route.bc part165))
private theorem part167 : Route 5 5 8 3 4 12 9 :=
  (Route.ab (Route.bc (Route.split 5 8 2 3 2 1 4 8 3 6 4 (Route.bc (Route.ab part161)) (Route.bc (Route.ab part166)))))
private theorem part168 : Route 2 8 8 2 8 4 6 :=
  (Route.bc (Route.split 2 8 4 4 1 1 4 4 3 3 4 (Route.bc part128) (Route.bc part128)))
private theorem part169 : Route 3 4 4 0 4 4 5 :=
  (Route.split 3 4 2 2 0 0 2 2 2 2 5 (Route.bc (Route.ab part98)) (Route.bc (Route.ab part98)))
private theorem part170 : Route 2 3 4 0 4 0 4 :=
  (Route.ab (Route.bc (Route.split 3 4 1 1 0 0 0 0 2 2 4 (Route.bc (Route.ab part145)) (Route.bc (Route.ab part145)))))
private theorem part171 : Route 3 4 4 1 1 3 6 :=
  (Route.bc (Route.split 3 4 2 2 0 1 0 1 4 2 3 (Route.bc (Route.ab part170)) (Route.bc (Route.ab part141))))
private theorem part172 : Route 3 4 8 1 5 11 3 :=
  (Route.split 3 4 4 4 0 1 4 1 5 6 3 (Route.bc part169) (Route.bc part171))
private theorem part173 : Route 3 4 4 1 1 4 5 :=
  (Route.split 3 4 2 2 0 1 0 1 3 1 5 (Route.bc (Route.ab part51)) (Route.bc (Route.ab part65)))
private theorem part174 : Route 3 4 8 2 2 10 3 :=
  (Route.split 3 4 4 4 1 1 1 1 5 5 3 (Route.bc part173) (Route.bc part173))
private theorem part175 : Route 3 8 8 3 7 6 9 :=
  (Route.split 3 8 4 4 1 2 5 2 3 3 9 (Route.bc part172) (Route.bc part174))
private theorem part176 : Route 5 8 8 5 5 10 15 :=
  (Route.ab (Route.bc (Route.split 8 8 2 3 2 3 4 6 6 9 5 (Route.bc (Route.ab part168)) (Route.bc (Route.ab part175)))))
private theorem part177 : Route 5 8 13 8 9 24 7 :=
  (Route.split 5 8 5 8 3 5 4 5 9 15 7 (Route.bc part167) (Route.bc part176))
private theorem part178 : Route 5 13 16 15 16 16 17 :=
  (Route.split 5 13 8 8 7 8 7 9 9 7 17 (Route.bc part159) (Route.bc part177))
private theorem part179 : Route 5 16 25 31 28 31 0 :=
  (Route.split 5 16 12 13 16 15 12 16 14 17 0 (Route.bc part156) (Route.bc part178))
private theorem part180 : Route 9 16 25 59 0 48 0 :=
  (Route.ab (Route.bc (Route.split 16 25 4 5 28 31 17 31 0 0 0 (Route.bc (Route.ab part137)) (Route.bc (Route.ab part179)))))
private theorem part181 : Route 9 25 29 107 0 0 0 :=
  (Route.split 9 25 13 16 48 59 0 0 0 0 0 (Route.bc part106) (Route.bc part180))
theorem route_9_25_29 : Route 9 25 29 107 0 0 0 := part181

#print axioms route_9_25_29
end RectangularH3.SplitRoute26
