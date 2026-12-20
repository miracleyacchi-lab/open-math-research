import G29TileCoverageGrid
import G29DirectTile0A0B0M8N46Canonical
import G29DirectTile0A0B46M8N46Canonical

namespace RectangularH3.External.G29

theorem canonicalTopLeft92 :
    LeadingRectangle 0 (canonicalLeadingFactors 0) 0 0 8 92 := by
  have L : LeadingRectangle 0 (canonicalLeadingFactors 0) 0 0 8 46 :=
    LeadingRectangle.ofFin (by decide) (by decide) Direct0A0B0M8N46.covered
  have R : LeadingRectangle 0 (canonicalLeadingFactors 0) 0 46 8 46 :=
    LeadingRectangle.ofFin (by decide) (by decide) Direct0A0B46M8N46.covered
  exact LeadingRectangle.joinCols L R

#print axioms canonicalTopLeft92
end RectangularH3.External.G29
