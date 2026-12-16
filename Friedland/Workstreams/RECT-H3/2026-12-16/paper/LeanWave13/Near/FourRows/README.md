# First gap, four rows: checked formal pieces (Wave 13)
The unbounded first gap is now checked for b divisible by 3, in both parities; the other residues and the official all-parameter target remain open in this Lean tranche.

* MarkReindex, SharedMiddle, MarkTransport: one dependent spare row; coordinate permutations and variable renaming preserve all three mark equations.
* YSpanOpen: genericity of spanning by the actual middle rows.
* JointThreeMarks: the three regular G tests, the H test, and middle spanning have one simultaneous literal witness. This statement concerns separate chart tests and is not yet the entire tensor tangent theorem.
* GConormal, HConormal, ChartAnnihilator, ChartGrid: the shared polynomial witnesses eliminate the actual conormal and produce GridSpan 4 b (b+3) (2b+1) with only the explicit third-coordinate chart and H witness supplied.
* ThirdFrame, FrameGrid: explicit third-coordinate frame construction and its integer-grid consequence given the two anchor decompositions. HWitnessTransport: H witness reindexing to the same middle-and-voice chart.
* AnchorFrames, PureFirstGap: constructs both anchor decompositions and the concrete marks; b_multiple_three_first_gap proves GridSpan 4 (3*q) (3*q+3) (2*(3*q)+1) for all positive q, including both parities. In the allowed H3 region this gives b=6,9,12,…; the separately checked finite Wave 12 cases are not used by this proof.
* MarkRectangular: unbounded local non-mixed G rank test for a receiving group T with a complement U of cardinality at most card T. This includes the nonsquare Cauchy remainder needed in the b≡2 class.
* HKernel, HOpen, HWitnessEven, HWitnessOdd: paired H tests and odd spare; an explicit witness establishes a nonempty polynomial rank open for either parity.
* HPivot, GPivot, HQuotient: a pure planar tangent-annihilator kills the B×span(Z) rectangle when Y spans; this gives exact quotient factorization with a linear section. The transverse voice is removed only after its contraction is known to vanish.
* MixedMarkKernel, MixedMarkLinear, MixedPencil: independent exact eliminations for the mixed mark. Substitute μ = δ+x_i; the spare's derivative coefficient of x_i equals its coefficient of δ. Hence Mx=-μd implies x=μu from Mu=-d and injectivity. The continuity-style ε argument is unnecessary: use ε=1. An invertible leading coefficient supplies a monic nonvanishing polynomial for each slope pencil via characteristic polynomials.

Replay in Lean 4.33.1 with pinned Mathlib, the Wave 12 modules MarkOpen/ExactVelocity/CenteredCauchy and their imported checked dependencies on LEAN_PATH, and ContactColumns (LeanWave2). Compile each module separately with -j1 -M3072 -DwarningAsError=true. Eligible outputs: no sorry/axiom declarations, only standard Lean axioms in #print axioms. This snapshot contains sources, not olean binaries. 
