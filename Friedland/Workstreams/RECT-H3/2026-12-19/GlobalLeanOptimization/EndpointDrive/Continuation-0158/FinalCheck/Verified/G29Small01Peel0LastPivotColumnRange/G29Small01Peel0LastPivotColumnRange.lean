import G29Small01Peel0
namespace RectangularH3.External.G29.Small01.Bank0
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
def checkLastPivotColumnRange (lo len : Nat) : Bool :=
  (List.range len).all fun k => decide (bankOrdered (Fin.ofNat 1103 (lo+k)) 61 = 0)

end
end RectangularH3.External.G29.Small01.Bank0
