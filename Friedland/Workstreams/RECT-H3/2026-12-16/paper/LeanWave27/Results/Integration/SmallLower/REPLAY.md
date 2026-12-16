Use Lean 4.33.1 and the pinned Mathlib. Import `Target` and `PlateauEndpoint`
from the existing checked kernel, plus `MidLowerResult` in Wave26's checked
smallLower archive. Compile Shape and Assembly in order under `-j1`,
`-DwarningAsError=true` and the indicated memory budget in logs. 
`official_iff_paper_without_smallLower27` supplies the already proved item
rather than asking it as an extra assumption. The other twelve paper
interface entries are still exposed; their overlaps with other new results
do not assert that the twelve entries are collectively solved.
