# Mandatory literal-room notation correction (both general-orientation dispatchers)

2027-01-01 JST. Immutable clarification. Do not modify originals.
- Corridor/general-orientation PROOF SHA 78de6dbd6703c32ff40ad1659925df414365888aae735fd16f26a8bfe78c4050, §2 line 41;
- Multipole/typed dispatcher PROOF SHA c98c556632971efb0f75273a1ef058cec9e6f07da0e8b30fd563b29908887276, §1 line7.

Both have a typographical extra a in the displayed signed-room definition. Replace ONLY the expression
   Δ=abc−r(a+b+c+P)
by the correct literal signed room
   Δ=abc−r(b+c+P)=abc−r(a+b+c−2), since P=a−2.
This correction is mandatory for every use and audit of either source. No additional proof assumption or different tensor rank convention. With that corrected definition, exact general n,A identities unchanged:
  zE−hw=bK−bnP−hc+hnP=abc−r(b+c+P)+(n+1)hP=Δ+hF;
  zE−h(w+F)=Δ;
  t=z−ceil(hw/E)=floor((hF+Δ)/E).
Thus all subsequent guard predicates and signed Rado/typed quotient equalities are interpreted with true Δ, as the corridor derivation itself already states. In §1 fixed-shape corridor the bound used was already the correct denominator a+b0+c0−2=2b0+2P+q. No formula Δ with extra a is asserted or used. No rank/coverage extension from typo correction. 

