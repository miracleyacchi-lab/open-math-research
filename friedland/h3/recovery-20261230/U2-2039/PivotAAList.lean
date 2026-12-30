import PivotAATest
namespace RectangularH3.SmallW.Raw.Pivot
open Layout ApplyZ MediumAA StarP3
set_option Elab.async false
set_option maxHeartbeats 420000000
set_option maxRecDepth 180000

def left16:=pending.filter (fun z=>decide (¬available z.1 z.2))
theorem count16:left16=[(17,15),(18,15),(18,16),(19,15),(19,16),(20,16),(21,16),
    (21,17),(21,18),(22,17),(23,18),(23,20),(24,18),(25,19),(27,20),(38,15)]:=by
  decide +kernel

theorem reduce16 (checks:Checks) (ok:StarAA) (f8:Family 5 8) {b c d:ℕ}
    (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d)
    (hd:15≤d) (lo:b<6*d) (hi:5*d≤4*b+8):
    GridSpan 5 b c (expected 5 b c) ∨ (b,d)∈left16:=by
  by_cases big:98≤b
  · exact .inl (five98AA ok st eq big lo.le hi)
  by_cases hit:ready b d
  · left
    rcases hit with h|⟨w,p⟩|⟨hb,low,up,p⟩
    · exact fiveCase st eq (by omega) h
    · exact layout (n:=3) f8 st eq (by omega)
        (use45 (N:=8) (H:=11) (m:=5) (v:=2) (by decide) (by omega) (by decide)
          (by omega) (by decide) (by omega)) ((iffPrice (n:=3) st eq).mp p)
    exact useStarAA ok st eq hb low up ((iffPrice (n:=3) st eq).mp p)
  by_cases z:available b d
  · exact .inl (grid checks ok st eq z)
  right
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true z⟩
  exact List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ⟨st.ordered₁,hd,lo,hi,hit⟩⟩,rfl⟩⟩
#print axioms count16
#print axioms reduce16
end RectangularH3.SmallW.Raw.Pivot
