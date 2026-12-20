import G29Row34Join
import G29Row34Strip0N23Final
import G29Row34Strip23N23Final
import G29ActualFrozenTile
import G29Row34Strip50N42Final
import G29Row34Strip92N23Final
import G29Row34Strip115N23Final
import G29Row34Strip138N46Final
import G29Row34Strip184N46Final
import G29Row34Strip230N46Final
import G29Row34Strip276N46Final
import G29Row34Strip322N46Final
import G29Row34Strip368N46Final
import G29Row34Strip414N46Final
import G29Row34Strip460N46Final
import G29Row34Strip506N46Final
import G29Row34Strip552N46Final
import G29Row34Strip598N46Final
import G29Row34Strip644N46Final
import G29Row34Strip690N46Final
import G29Row34Strip736N46Final
import G29Row34Strip782N46Final
import G29Row34Strip828N46Final
import G29Row34Strip874N46Final
import G29Row34Strip920N46Final
import G29Row34Strip966N46Final
import G29Row34Strip1012N46Final
import G29Row34Strip1058N45Final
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
private def stripe184 : Row34Certificate 184 46 where
  fits := by decide
  upper := fun j => R34B184N46.ut j
  equality := R34B184N46.physical
private def stripe230 : Row34Certificate 230 46 where
  fits := by decide
  upper := fun j => R34B230N46.ut j
  equality := R34B230N46.physical
private def stripe276 : Row34Certificate 276 46 where
  fits := by decide
  upper := fun j => R34B276N46.ut j
  equality := R34B276N46.physical
private def stripe322 : Row34Certificate 322 46 where
  fits := by decide
  upper := fun j => R34B322N46.ut j
  equality := R34B322N46.physical
private def stripe368 : Row34Certificate 368 46 where
  fits := by decide
  upper := fun j => R34B368N46.ut j
  equality := R34B368N46.physical
private def stripe414 : Row34Certificate 414 46 where
  fits := by decide
  upper := fun j => R34B414N46.ut j
  equality := R34B414N46.physical
private def stripe460 : Row34Certificate 460 46 where
  fits := by decide
  upper := fun j => R34B460N46.ut j
  equality := R34B460N46.physical
private def stripe506 : Row34Certificate 506 46 where
  fits := by decide
  upper := fun j => R34B506N46.ut j
  equality := R34B506N46.physical
private def stripe552 : Row34Certificate 552 46 where
  fits := by decide
  upper := fun j => R34B552N46.ut j
  equality := R34B552N46.physical
private def stripe598 : Row34Certificate 598 46 where
  fits := by decide
  upper := fun j => R34B598N46.ut j
  equality := R34B598N46.physical
private def stripe644 : Row34Certificate 644 46 where
  fits := by decide
  upper := fun j => R34B644N46.ut j
  equality := R34B644N46.physical
private def stripe690 : Row34Certificate 690 46 where
  fits := by decide
  upper := fun j => R34B690N46.ut j
  equality := R34B690N46.physical
private def stripe736 : Row34Certificate 736 46 where
  fits := by decide
  upper := fun j => R34B736N46.ut j
  equality := R34B736N46.physical
private def stripe782 : Row34Certificate 782 46 where
  fits := by decide
  upper := fun j => R34B782N46.ut j
  equality := R34B782N46.physical
private def stripe828 : Row34Certificate 828 46 where
  fits := by decide
  upper := fun j => R34B828N46.ut j
  equality := R34B828N46.physical
private def stripe874 : Row34Certificate 874 46 where
  fits := by decide
  upper := fun j => R34B874N46.ut j
  equality := R34B874N46.physical
private def stripe920 : Row34Certificate 920 46 where
  fits := by decide
  upper := fun j => R34B920N46.ut j
  equality := R34B920N46.physical
private def stripe966 : Row34Certificate 966 46 where
  fits := by decide
  upper := fun j => R34B966N46.ut j
  equality := R34B966N46.physical
private def stripe1012 : Row34Certificate 1012 46 where
  fits := by decide
  upper := fun j => R34B1012N46.ut j
  equality := R34B1012N46.physical
private def stripe1058 : Row34Certificate 1058 45 where
  fits := by decide
  upper := fun j => R34B1058N45.ut j
  equality := R34B1058N45.physical
def verifiedRow34Prefix1103 : Row34Certificate 0 1103 := (Row34Certificate.join (Row34Certificate.join (Row34Certificate.join (Row34Certificate.join stripe0 (Row34Certificate.join stripe23 stripe46)) (Row34Certificate.join stripe50 (Row34Certificate.join stripe92 stripe115))) (Row34Certificate.join (Row34Certificate.join stripe138 (Row34Certificate.join stripe184 stripe230)) (Row34Certificate.join (Row34Certificate.join stripe276 stripe322) (Row34Certificate.join stripe368 stripe414)))) (Row34Certificate.join (Row34Certificate.join (Row34Certificate.join stripe460 (Row34Certificate.join stripe506 stripe552)) (Row34Certificate.join (Row34Certificate.join stripe598 stripe644) (Row34Certificate.join stripe690 stripe736))) (Row34Certificate.join (Row34Certificate.join stripe782 (Row34Certificate.join stripe828 stripe874)) (Row34Certificate.join (Row34Certificate.join stripe920 stripe966) (Row34Certificate.join stripe1012 stripe1058)))))
#print axioms verifiedRow34Prefix1103
end
end RectangularH3.External.G29
