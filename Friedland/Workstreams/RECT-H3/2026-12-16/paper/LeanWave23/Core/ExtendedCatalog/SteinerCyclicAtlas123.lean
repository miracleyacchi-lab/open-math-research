import SteinerCyclic23

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

def base19 (b : Fin 3) : List (CyclicPoint 3) :=
  ![[0,1,4],[0,2,9],[0,5,11]] b

def differences19 (δ : CyclicPoint 3) : Fin 3 × CyclicPoint 3 × CyclicPoint 3 × CyclicPoint 3 :=
  ![(0,0,0,0),(0,0,1,4),(1,0,2,9),(0,1,4,0),(0,0,4,1),(2,0,5,11),
    (2,5,11,0),(1,2,9,0),(2,11,0,5),(1,0,9,2),(1,9,0,2),(2,0,11,5),
    (1,9,2,0),(2,11,5,0),(2,5,0,11),(0,4,0,1),(0,4,1,0),(1,2,0,9),
    (0,1,0,4)] (show Fin 19 from δ)

set_option maxHeartbeats 1800000 in
theorem differences19_ok : CyclicVerified 3 base19 differences19 := by unfold CyclicVerified; decide +kernel

def design19 : Design 19 57 :=
  designOfCyclic 3 base19 differences19 differences19_ok

#print axioms design19

def base25 (b : Fin 4) : List (CyclicPoint 4) :=
  ![[0,1,3],[0,4,11],[0,5,13],[0,6,15]] b

def differences25 (δ : CyclicPoint 4) : Fin 4 × CyclicPoint 4 × CyclicPoint 4 × CyclicPoint 4 :=
  ![(0,0,0,0),(0,0,1,3),(0,1,3,0),(0,0,3,1),(1,0,4,11),(2,0,5,13),
    (3,0,6,15),(1,4,11,0),(2,5,13,0),(3,6,15,0),(3,15,0,6),(1,0,11,4),
    (2,13,0,5),(2,0,13,5),(1,11,0,4),(3,0,15,6),(3,15,6,0),(2,13,5,0),
    (1,11,4,0),(3,6,0,15),(2,5,0,13),(1,4,0,11),(0,3,0,1),(0,3,1,0),
    (0,1,0,3)] (show Fin 25 from δ)

set_option maxHeartbeats 1800000 in
theorem differences25_ok : CyclicVerified 4 base25 differences25 := by unfold CyclicVerified; decide +kernel

def design25 : Design 25 100 :=
  designOfCyclic 4 base25 differences25 differences25_ok

#print axioms design25

def base37 (b : Fin 6) : List (CyclicPoint 6) :=
  ![[0,1,3],[0,4,9],[0,6,18],[0,7,20],[0,8,22],[0,10,21]] b

def differences37 (δ : CyclicPoint 6) : Fin 6 × CyclicPoint 6 × CyclicPoint 6 × CyclicPoint 6 :=
  ![(0,0,0,0),(0,0,1,3),(0,1,3,0),(0,0,3,1),(1,0,4,9),(1,4,9,0),
    (2,0,6,18),(3,0,7,20),(4,0,8,22),(1,0,9,4),(5,0,10,21),(5,10,21,0),
    (2,6,18,0),(3,7,20,0),(4,8,22,0),(4,22,0,8),(5,21,0,10),(3,20,0,7),
    (2,0,18,6),(2,18,0,6),(3,0,20,7),(5,0,21,10),(4,0,22,8),(4,22,8,0),
    (3,20,7,0),(2,18,6,0),(5,21,10,0),(5,10,0,21),(1,9,0,4),(4,8,0,22),
    (3,7,0,20),(2,6,0,18),(1,9,4,0),(1,4,0,9),(0,3,0,1),(0,3,1,0),
    (0,1,0,3)] (show Fin 37 from δ)

set_option maxHeartbeats 1800000 in
theorem differences37_ok : CyclicVerified 6 base37 differences37 := by unfold CyclicVerified; decide +kernel

def design37 : Design 37 222 :=
  designOfCyclic 6 base37 differences37 differences37_ok

#print axioms design37

def base43 (b : Fin 7) : List (CyclicPoint 7) :=
  ![[0,1,3],[0,4,9],[0,6,18],[0,7,21],[0,8,23],[0,10,26],[0,11,24]] b

def differences43 (δ : CyclicPoint 7) : Fin 7 × CyclicPoint 7 × CyclicPoint 7 × CyclicPoint 7 :=
  ![(0,0,0,0),(0,0,1,3),(0,1,3,0),(0,0,3,1),(1,0,4,9),(1,4,9,0),
    (2,0,6,18),(3,0,7,21),(4,0,8,23),(1,0,9,4),(5,0,10,26),(6,0,11,24),
    (2,6,18,0),(6,11,24,0),(3,7,21,0),(4,8,23,0),(5,10,26,0),(5,26,0,10),
    (2,0,18,6),(6,24,0,11),(4,23,0,8),(3,0,21,7),(3,21,0,7),(4,0,23,8),
    (6,0,24,11),(2,18,0,6),(5,0,26,10),(5,26,10,0),(4,23,8,0),(3,21,7,0),
    (6,24,11,0),(2,18,6,0),(6,11,0,24),(5,10,0,26),(1,9,0,4),(4,8,0,23),
    (3,7,0,21),(2,6,0,18),(1,9,4,0),(1,4,0,9),(0,3,0,1),(0,3,1,0),
    (0,1,0,3)] (show Fin 43 from δ)

set_option maxHeartbeats 1800000 in
theorem differences43_ok : CyclicVerified 7 base43 differences43 := by unfold CyclicVerified; decide +kernel

def design43 : Design 43 301 :=
  designOfCyclic 7 base43 differences43 differences43_ok

#print axioms design43

end
end RectangularH3.ShortPencil.Steiner
