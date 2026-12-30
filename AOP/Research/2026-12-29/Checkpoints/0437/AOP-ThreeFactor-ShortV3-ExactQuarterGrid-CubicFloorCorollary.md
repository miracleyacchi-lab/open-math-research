# Threshold-free short V3: explicit cubic width suffices for true floor on every fixed first axis

30 December 2026 JST. Pure arithmetic consequence of the independently audited actual short-third floor-bound theorem; no new geometric transfer or square upper assertion. It sharpens item 4 of `AOP-ThreeFactor-Min4To160-Scope-ProvenDispatch-AndActualResiduals.md`.

Prior actual theorem: `AOP-ThresholdFree-ShortThird-PairedPlane-Reservoir-Leakage-V3-20261230.md`, SHA256 4f3e9361ebdac99f61f0b146713e788e33d130967f8cd2692da51f2b1e937e25. Independent audit `AOP/Research/2026-12-29/AOP-ThresholdFree-ShortThird-PairedPlane-Reservoir-V3-Independent-Audit-20261230.md` at immutable e6461a0d232220efea3eb68813139a342f2be6db (cp0286). Its exact statement yields actual affine tangent independence at
    r0=floor[a(2b−τ)/4]
for every 4<=a<=b, 0<=τ<=a−2, c=a+b−2−τ. This is a true lower rank theorem, not any ceiling implication.

Let d=a−2, D=a+b+c−2=2b+2d−τ, and actual expected real rank r*=abc/D. Then direct exact algebra:
    r*− a(2b−τ)/4 = a τ(2d−τ)/(4D).
This nonnegative quantity is at most a d²/(4D), since τ∈[0,d]. The baseline a(2b−τ)/4 is quarter-integral. Hence if
    D > a τ(2d−τ),
(and in particular if D>a d²), the difference is strictly less than 1/4, so its addition cannot reach the next integer and the two floors are exactly equal. If τ=0 equality immediate without this bound. Thus V3 is true critical floor under the explicit width gate.

Uniform sufficient fixed-a condition: b > a(a−2)^2/2, since D=2b+2d−τ>=2b+d. Therefore for EVERY fixed a>=4, all b beyond this cubic threshold and all b<=c<=a+b−2 simultaneously have true independent critical floor. This includes min7,8,9,10 not covered by the separate previous fixed-low-gap theorem a>=11. For strict b<c, consuming pinned previous V24 exact PAPER ceiling (blob c417bef05942554261e183926dcbf85f7bf0e59d) yields all ranks expected; prior ceiling not a new whole independent verification/Lean. For square c=b, this gives only lower, upper separately by prior even-square paper or new eventual polynomial donor result; do not infer square upper from strict V24. Finite short widths outside this sufficient gate may be covered by exact original V3 nonpositive-J gate or other accepted sources, not declared all unresolved. For fixed 7<=a<=160 the infinite strict short strip is thereby closed relative to prior ceiling; any unfilled short formats occur in finite widths. No statement for c>L.
