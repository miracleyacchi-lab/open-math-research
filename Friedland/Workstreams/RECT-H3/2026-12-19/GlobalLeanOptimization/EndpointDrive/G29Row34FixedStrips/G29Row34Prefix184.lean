import G29Row34Join
import G29Row34Strip0N23Final
import G29Row34Strip23N23Final
import G29ActualFrozenTile
import G29Row34Strip50N42Final
import G29Row34Strip92N23Final
import G29Row34Strip115N23Final
import G29Row34Strip138N46Final
namespace RectangularH3.External.G29
noncomputable section
private def stripe0 : Row34Certificate 0 23 where
  fits := by decide
  upper := fun j => R34B0N23.ut j
  equality := R34B0N23.physical
private def stripe23 : Row34Certificate 23 23 where
  fits := by decide
  upper := fun j => R34B23N23.ut j
  equality := R34B23N23.physical
private def stripe46 : Row34Certificate 46 4 where
  fits := by decide
  upper := fun j => plupilotWholeU[j.val]!
  equality := literal_plu_pilot_frozen
private def stripe50 : Row34Certificate 50 42 where
  fits := by decide
  upper := fun j => R34B50N42.ut j
  equality := R34B50N42.physical
private def stripe92 : Row34Certificate 92 23 where
  fits := by decide
  upper := fun j => R34B92N23.ut j
  equality := R34B92N23.physical
private def stripe115 : Row34Certificate 115 23 where
  fits := by decide
  upper := fun j => R34B115N23.ut j
  equality := R34B115N23.physical
private def stripe138 : Row34Certificate 138 46 where
  fits := by decide
  upper := fun j => R34B138N46.ut j
  equality := R34B138N46.physical
def verifiedRow34Prefix184 : Row34Certificate 0 184 := (Row34Certificate.join (Row34Certificate.join stripe0 (Row34Certificate.join stripe23 stripe46)) (Row34Certificate.join (Row34Certificate.join stripe50 stripe92) (Row34Certificate.join stripe115 stripe138)))
#print axioms verifiedRow34Prefix184
end
end RectangularH3.External.G29
