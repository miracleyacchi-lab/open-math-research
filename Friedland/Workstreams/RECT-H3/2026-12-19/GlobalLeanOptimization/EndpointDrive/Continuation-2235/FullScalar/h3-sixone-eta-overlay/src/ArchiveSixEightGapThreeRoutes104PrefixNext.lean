import NineSplitRoute25
namespace RectangularH3.SplitRoute26
open SplitRoute25
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
private theorem part0 : Route 1 1 1 0 0 0 1 :=
  Route.arm
private theorem part1 : Route 1 1 2 0 1 1 0 :=
  (Route.split 1 1 1 1 0 0 0 1 1 0 0 (Route.bc part0) (Route.ab (Route.bc part0)))
private theorem part2 : Route 1 1 3 0 1 2 0 :=
  (Route.split 1 1 1 2 0 0 0 1 1 1 0 (Route.bc part0) part1)
private theorem part3 : Route 1 2 3 0 4 1 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 2 2 0 0 1 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part2))))
private theorem part4 : Route 1 3 3 0 6 0 1 :=
  (Route.split 1 3 1 2 0 0 2 4 0 0 1 (Route.bc (Route.ab part2)) (Route.bc part3))
private theorem part5 : Route 1 1 1 1 0 0 0 :=
  Route.owner
private theorem part6 : Route 1 1 1 0 0 1 1 :=
  Route.two
private theorem part7 : Route 1 1 2 1 0 1 0 :=
  (Route.split 1 1 1 1 1 0 0 0 0 1 0 part5 part6)
private theorem part8 : Route 1 1 3 1 0 1 0 :=
  (Route.split 1 1 1 2 0 1 0 0 0 1 0 part0 part7)
private theorem part9 : Route 1 2 3 1 3 0 0 :=
  (Route.bc (Route.split 1 3 1 1 0 1 2 1 0 0 0 (Route.bc (Route.ab part2)) (Route.bc (Route.ab part8))))
private theorem part10 : Route 1 3 3 1 5 0 0 :=
  (Route.split 1 3 1 2 0 1 2 3 0 0 0 (Route.bc (Route.ab part2)) (Route.bc part9))
private theorem part11 : Route 2 3 3 1 5 0 1 :=
  (Route.ab (Route.bc (Route.split 3 3 1 1 1 0 0 0 0 1 5 (Route.bc (Route.ab part10)) (Route.bc (Route.ab part4)))))
private theorem part12 : Route 3 3 3 1 1 1 5 :=
  (Route.split 3 3 1 2 0 1 0 1 1 0 5 (Route.bc (Route.ab part4)) (Route.bc (Route.ab (Route.bc part11))))
private theorem part13 : Route 1 2 3 0 2 2 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 1 1 0 0 2 (Route.bc part2) (Route.bc part2)))
private theorem part14 : Route 1 3 3 0 3 0 2 :=
  (Route.split 1 3 1 2 0 0 1 2 0 0 2 (Route.bc part2) (Route.bc part13))
private theorem part15 : Route 1 1 2 0 0 1 1 :=
  (Route.split 1 1 1 1 0 0 0 0 0 1 1 part0 part6)
private theorem part16 : Route 1 1 3 0 0 1 1 :=
  (Route.split 1 1 1 2 0 0 0 0 0 1 1 part0 part15)
private theorem part17 : Route 1 2 3 0 2 1 1 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 2 1 0 1 (Route.bc part16) (Route.bc (Route.ab part2))))
private theorem part18 : Route 1 2 2 0 2 0 1 :=
  (Route.split 1 2 1 1 0 0 1 1 0 0 1 (Route.bc part1) (Route.bc part1))
private theorem part19 : Route 1 1 2 1 0 0 0 :=
  (Route.split 1 1 1 1 0 1 0 0 0 0 0 part0 part5)
private theorem part20 : Route 1 2 2 1 1 0 0 :=
  (Route.split 1 2 1 1 1 0 0 1 0 0 0 (Route.bc part19) (Route.bc part1))
private theorem part21 : Route 2 2 2 1 0 1 1 :=
  (Route.split 2 2 1 1 1 0 0 0 0 1 1 (Route.bc (Route.ab part20)) (Route.bc (Route.ab part18)))
private theorem part22 : Route 2 2 3 1 1 1 1 :=
  (Route.split 2 2 1 2 0 1 0 1 1 0 1 (Route.bc (Route.ab part18)) (Route.ab part21))
private theorem part23 : Route 2 3 3 1 2 1 2 :=
  (Route.bc (Route.split 2 3 1 2 0 1 1 1 1 1 1 (Route.bc (Route.ab part17)) (Route.bc part22)))
private theorem part24 : Route 3 3 3 1 1 2 4 :=
  (Route.bc (Route.split 3 3 1 2 0 1 0 1 2 2 2 (Route.bc (Route.ab part14)) (Route.bc (Route.ab part23))))
private theorem part25 : Route 3 3 6 2 3 9 0 :=
  (Route.split 3 3 3 3 1 1 1 2 5 4 0 (Route.bc part12) (Route.bc (Route.ab part24)))
private theorem part26 : Route 1 2 3 1 1 1 0 :=
  (Route.bc (Route.split 1 3 1 1 1 0 0 1 0 0 1 (Route.bc part8) (Route.bc part2)))
private theorem part27 : Route 1 3 3 1 2 0 1 :=
  (Route.split 1 3 1 2 0 1 1 1 0 0 1 (Route.bc part2) (Route.bc part26))
private theorem part28 : Route 3 3 3 2 1 1 3 :=
  (Route.bc (Route.split 3 3 1 2 1 1 0 1 1 2 1 (Route.bc (Route.ab part27)) (Route.bc (Route.ab part23))))
private theorem part29 : Route 3 3 6 3 2 7 0 :=
  (Route.split 3 3 3 3 1 2 1 1 4 3 0 (Route.bc part24) (Route.bc part28))
private theorem part30 : Route 3 6 6 5 16 0 0 :=
  (Route.split 3 6 3 3 2 3 9 7 0 0 0 (Route.bc (Route.ab part25)) (Route.bc (Route.ab part29)))
private theorem part31 : Route 6 6 6 10 0 0 11 :=
  (Route.split 6 6 3 3 5 5 0 0 0 0 11 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part30)))
private theorem part32 : Route 2 2 3 0 3 3 0 :=
  (Route.small inverse_check)
private theorem part33 : Route 1 1 2 0 0 2 0 :=
  (Route.split 1 1 1 1 0 0 0 0 1 1 0 (Route.bc part0) (Route.bc part0))
private theorem part34 : Route 1 1 3 0 0 3 0 :=
  (Route.split 1 1 1 2 0 0 0 0 1 2 0 (Route.bc part0) part33)
private theorem part35 : Route 1 2 3 0 0 3 0 :=
  (Route.bc (Route.split 1 3 1 1 0 0 0 0 0 0 3 (Route.bc part34) (Route.bc part34)))
private theorem part36 : Route 2 2 3 0 0 6 0 :=
  (Route.ab (Route.bc (Route.split 2 3 1 1 0 0 3 3 0 0 0 (Route.bc (Route.ab part35)) (Route.bc (Route.ab part35)))))
private theorem part37 : Route 2 2 6 0 3 9 0 :=
  (Route.split 2 2 3 3 0 0 3 0 3 6 0 part32 part36)
private theorem part38 : Route 2 2 2 0 1 1 2 :=
  (Route.split 2 2 1 1 0 0 0 1 1 0 2 (Route.bc (Route.ab part18)) (Route.bc (Route.ab (Route.bc part18))))
private theorem part39 : Route 2 2 4 1 2 3 0 :=
  (Route.split 2 2 2 2 0 1 1 1 2 1 0 (Route.bc part38) (Route.bc (Route.ab part21)))
private theorem part40 : Route 2 4 4 2 6 0 1 :=
  (Route.split 2 4 2 2 1 1 3 3 0 0 1 (Route.bc (Route.ab part39)) (Route.bc (Route.ab part39)))
private theorem part41 : Route 2 4 6 3 9 0 0 :=
  (Route.split 2 4 2 4 1 2 3 6 0 0 0 (Route.bc (Route.ab part39)) part40)
private theorem part42 : Route 2 6 6 3 18 0 0 :=
  (Route.split 2 6 2 4 0 3 9 9 0 0 0 (Route.bc (Route.ab part37)) (Route.bc part41))
private theorem part43 : Route 4 6 6 6 15 0 0 :=
  (Route.ab (Route.bc (Route.split 6 6 2 2 3 3 0 0 0 0 15 (Route.bc (Route.ab part42)) (Route.bc (Route.ab part42)))))
private theorem part44 : Route 6 6 7 11 0 0 10 :=
  (Route.split 6 6 3 4 5 6 0 0 0 0 10 (Route.bc (Route.ab part30)) (Route.bc (Route.ab part43)))
private theorem part45 : Route 6 6 13 21 0 0 0 :=
  (Route.split 6 6 6 7 10 11 0 0 0 0 0 part31 part44)
theorem route_6_6_13 : Route 6 6 13 21 0 0 0 := part45
end RectangularH3.SplitRoute26
