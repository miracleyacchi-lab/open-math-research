# W25: arbitrary-order Steiner witnesses

**M.** For every positive n take 2n colors and three cyclic layers, and add one point. On colors define F(z)=floor(z/2) + n [z odd], a permutation. The row operation is F((x+y) mod 2n); its diagonal maps each half to the lower half. Pair different colors in one layer to their row entry in the next layer. The uncovered diagonal pairs make vertical triples for lower colors or triples through the extra point for upper colors. SkolemRows25 and SkolemLaw25 prove the identities directly. SkolemDesign25 transports the operation and applies the verified design construction.

**M.** In the reverse direction count only usable lines. Each of t vertices lies on at least ceil((t-1)/2) usable lines. Together the usable lines have at most 3m incidences, and 6m=t(t-1). Thus positive t is odd. No uniqueness of the supplied labels or prior size hypothesis on every supplied line is needed.

**M.** For each orientation let T=min(a,b,floor(r/ceil(c/3))) for c positive (drop the last cap at c=0). The test T>=7 and 3ab<=3r+t(a+b-2), with t=6 floor((T-1)/6)+1, is equivalent to existence of a passing positive-order Skolem head. It produces a genuine GridSpan by the all-residue Wave24 theorem, followed by projection at unchanged r; three orientations use the original expected rank.

**M.** BoseLaw25 uses the inverse of doubling modulo 2n+1; all diagonal pairs are vertical and there is no extra point.

**M.** BoseCells25 partitions 3s owner indices into triples; for each exterior row or column the two honest neighbor labels of each triple supply its missing directions via chain_all.

**M.** BoseGrid25 computes the exact exterior count, proves the global slice assembly and projection and applies the odd-color law for all heads 6n+3 with n nonnegative.

**C.** No finite search or numeric approximation enters the general proof. See ORDER and REPLAY.md for verified scope.

**O.** These head budgets are sufficient conditions only. Failing either or all tests does not imply failure of GridSpan. No unrestricted H3 proof, full PaperInputs construction or official acceptance is claimed.
