import X2StarlessShortCollisionAmbient1140
namespace RectangularH3.X2
/-- In the original slot budget each owner plane has dimension at most b.
That physical bound is needed even when the shared overlap is zero. -/
theorem x2_starless_collision_budget1302 (b mi mg mo mt m : ℕ)
    (hOut : mo=m+(b-mi)) (hMi : mi≤b) (hMo : mo≤b)
    (hD : 2≤mg+mo-b) (hStrict : mg+mo-b<b-mt) :
    m+(mg+mt-b)≤mi := by omega
#print axioms x2_starless_collision_budget1302
end RectangularH3.X2
