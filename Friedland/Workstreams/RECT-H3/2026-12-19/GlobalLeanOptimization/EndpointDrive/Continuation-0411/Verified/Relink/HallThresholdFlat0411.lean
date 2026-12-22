import HallThreshold0411

namespace RectangularH3.Backwards107

-- Scalar evaluation with the seven original indexed values written once;
-- this is definitionally equal to the indexed count.
def thresholdFlat0411 (d0 d1 d2 d3 d4 d5 : Fin 5) (t : ℕ) : Bool :=
  let x0 := d0.val
  let x1 := d1.val
  let x2 := d2.val
  let x3 := d3.val
  let x4 := d4.val
  let x5 := d5.val
  let x6 := 13-widthPrefixSum0411 d0 d1 d2 d3 d4 d5
  let M0 := 34-(x1+x3+x5)
  let M1 := 34-(x2+x4+x6)
  let M2 := 34-(x3+x5+x0)
  let M3 := 34-(x4+x6+x1)
  let M4 := 34-(x5+x0+x2)
  let M5 := 34-(x6+x1+x3)
  let M6 := 34-(x0+x2+x4)
  let W0 := x0*M0
  let N0 := (55-M0)*(9-x6)-(144-x6)
  let W1 := x1*M1
  let N1 := (55-M1)*(9-x0)-(144-x0)
  let W2 := x2*M2
  let N2 := (55-M2)*(9-x1)-(144-x1)
  let W3 := x3*M3
  let N3 := (55-M3)*(9-x2)-(144-x2)
  let W4 := x4*M4
  let N4 := (55-M4)*(9-x3)-(144-x3)
  let W5 := x5*M5
  let N5 := (55-M5)*(9-x4)-(144-x4)
  let W6 := x6*M6
  let N6 := (55-M6)*(9-x5)-(144-x5)
  decide ((if t≤W0 then 1 else 0)+(if t≤W1 then 1 else 0)+(if t≤W2 then 1 else 0)+(if t≤W3 then 1 else 0)+(if t≤W4 then 1 else 0)+(if t≤W5 then 1 else 0)+(if t≤W6 then 1 else 0)<(if t≤N0 then 1 else 0)+(if t≤N1 then 1 else 0)+(if t≤N2 then 1 else 0)+(if t≤N3 then 1 else 0)+(if t≤N4 then 1 else 0)+(if t≤N5 then 1 else 0)+(if t≤N6 then 1 else 0))

theorem threshold_flat_eq0411 (d0 d1 d2 d3 d4 d5 : Fin 5) (t : ℕ) :
    thresholdFlat0411 d0 d1 d2 d3 d4 d5 t =
      thresholdCheck0411 (widthVector0411 d0 d1 d2 d3 d4 d5) t := by
  rfl

def flatPrefixCheck0411 (d0 d1 d2 d3 d4 d5 : Fin 5) (code : ℕ) : Bool :=
  if 9≤widthPrefixSum0411 d0 d1 d2 d3 d4 d5 ∧
      widthPrefixSum0411 d0 d1 d2 d3 d4 d5≤13
  then if code<256 then thresholdFlat0411 d0 d1 d2 d3 d4 d5 code
    else hallCheck0411 (widthVector0411 d0 d1 d2 d3 d4 d5) (code-256)
  else true

theorem flat_prefix_sound0411 {d0 d1 d2 d3 d4 d5 : Fin 5} {code : ℕ}
    (h : flatPrefixCheck0411 d0 d1 d2 d3 d4 d5 code=true)
    (hl : 9≤widthPrefixSum0411 d0 d1 d2 d3 d4 d5)
    (hu : widthPrefixSum0411 d0 d1 d2 d3 d4 d5≤13) :
    combinedCheck0411 (widthVector0411 d0 d1 d2 d3 d4 d5) code=true := by
  simpa only [flatPrefixCheck0411,if_pos (And.intro hl hu),threshold_flat_eq0411,combinedCheck0411] using h

#print axioms flat_prefix_sound0411
end RectangularH3.Backwards107
