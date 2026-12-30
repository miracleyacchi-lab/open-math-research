# Consecutive higher residues on binary cores: an exponential last-width band

30 December 2026 JST. New arithmetic and structural corollary pending independent audit of the actual higher-residue grouped theorem AOP-Arbitrary-Normal-Residue-Grouped-Multiplicity-Gale-Coupling-And-Rational-Rank-Families-20261230.md (SHA256 bed8abfe18d47982197804f6558830e473d077289b971914947a2680bd0d2d8b) and higher-f tilted Hadamard supply AOP-Higher-Residue-Actual-Tilted-Append-And-Disjoint-Toric-Hadamard-20261230.md (SHA256 11e2b48c12ed34abfed23de59d7edc4c4be95482eaaf39fcff8ab35cffe1256b). The lower f-small range uses the already independently checked logarithmic effective-axis result. No fixed-dimension sweep.

Let X=(P¹)^D be the original binary core, N=2^D. Fix any real constant 0<α<1/16, and let T_D=floor(2^(αD)). For all sufficiently large integers D, we claim that at EVERY integer residue 0≤F≤D T_D, the genuine appended product at rank r=N−D−F has expected tangent rank for every final vector width c. Consequently every secant rank has its expected dimension on this explicit balanced width band:
  ceil(N/(1+T_D)−D) ≤ c ≤ N−D.
This proof does not rely on divisibility, prime-factor density, or an omitted adjacent rank. It does not give the remaining central width range or full AOP.

## 1. The integer-slot grouping inputs

For a binary block of projective dimension d and integer-slot residue f=t d with t≥0, the true local weighted normal tests for every selected size and number of rows within radial capacity follow from the integer-slot lemma of the cited generalized theorem. For t=0 its actual normal blocks vanish. For t≥1 require true ordinary independent tangents at t+1 points; this is elementary whenever t+1≤2^floor(d/3). Use binary coordinate words formed by triplicating floor(d/3) arbitrary bits, and zero on unused coordinates. Distinct such words have Hamming distance at least three, so their pure affine tangent coordinate radius-one balls are disjoint. Their true tangent spans are therefore independent.

For any potential source block f>0, the true higher-f tilted Hadamard supply on binary d (old m=d−1) gives simultaneous directness of k f actual Hadamard rows whenever
  f+1≤2^(m/4−4), k≤2^(m/4−1),
  2^m−m−f≥1 and k≤2^m−m
(with m≥16). It uses actual selected labels besides a pinned reserve, so also certifies their radial label capacity. We will provide these bounds to EVERY positive-residue block, avoiding any small rounding change of source status. Zero-residue blocks need no Hadamard supply but must still have enough genuine radials.

## 2. Small residue and single-integer-slot cases

F=0 and F=1 have the already checked exact endpoint/f1 proofs. If 2≤F≤16 log₂ D, the earlier log effective-axis theorem applies with A=1 and m0=2 ceil(log₂ D)+6: for sufficiently large D, 2^(m0−3)≥8D²≥F m0 and D≥F(m0+1). Thus all these residues are genuine.

Now write F=tD+s, 0≤s<D. If s=0, the whole original core is one integer-slot block with t≤T_D. Its actual ordinary rank t+1 is independently certified by triplicated words because α<1/16<1/3. The exact integer-slot local lemma at the full original rank gives the expected appended tangent dimension for every c (coordinate Gale rows and private donor partitions, then true Gale perturbation).

## 3. Genuine dimension partition for every other residue

In the remaining cases use two or three groups of original binary axes. Their integer levels t_j produce residues f_j=t_j d_j with sum exactly F.

If t=0 and 16 log₂ D < s < D/4, use A of dimension s with f_A=s and B of dimension D−s with f_B=0. Both genuine ordinary inputs hold (A rank two, B zero normal). For A, old m=s−1>16 log₂ D−1, so every required bound of §1 holds with f_A=s and k≤M=D+s≤2D for sufficiently large D. In particular 2^(m/4−4) dominates D and s, and the remaining old radial capacities hold. B (zero residue) has its W_B−d_B actual radial capacity larger than M+1. Thus the general grouped proof gives this full fixed-r rank, too.

For the other cases use only groups of dimension at least D/4−1:
* If D/4≤s≤3D/4, set d_A=s,d_B=D−s, t_A=t+1,t_B=t. Then f_A+f_B=tD+s exactly.
* If s<D/4 and t≥1, take d_B=floor((D−s)/3), d_A=d_B+s, d_C=D−s−2d_B. Use t_A=t+1,t_B=t−1,t_C=t. Their dimension sum is D, their residue sum is tD+d_A−d_B=tD+s, and each d_j≥D/4−1 since D−s>3D/4. All t_j≥0.
* If s>3D/4, put e=D−s<D/4. Take d_A=floor((D−e)/3), d_B=d_A+e, d_C=D−e−2d_A. Use t_A=t+2,t_B=t,t_C=t+1. Their residue sum is (t+1)D−e=tD+s, and again all d_j≥D/4−1. This also works t=0.

These are literal partitions of the original number of binary axes; no abstract tensor factors replace them. Every grouping arises by assigning that exact number of original factors to its named group. Its levels satisfy t_j≤T_D+2. Every m_j=d_j−1≥D/4−2. For sufficiently large D, all integer-slot inputs in §1 hold because floor(d_j/3)≥D/12−2 while α<1/16<1/12. Also set M=D+F≤(T_D+1)D. Every positive group has f_j≤(T_D+2)D. Since 2^(m_j/4−4)≥2^(D/16−4.5), and α<1/16, for large D,
  (T_D+2)D+1 < 2^(m_j/4−4).
Thus the real higher-residue Hadamard supplies fit every positive group with k=M, including all source blocks arising after rounding. Their actual old/new radial-count conditions hold by the stronger exponential ambient 2^m_j against these same upper bounds. Each zero group has enough radials as well. This is exact arithmetic for every F in the range, not a sampled coverage check. Apply the generalized genuine multiplicity coupling to obtain the expected rank at this fixed r for all c, using its local tests (the reduced denominator is optional since capacities meet M).

## 4. Consecutive ladder implies the entire stated balanced width band

As F runs over every integer from 0 to D T_D the tested r values are consecutive, from N−D−D T_D through N−D. For c≤N−D the real critical rank R=Nc/(D+c) is at most N−D. The lower bound R≥N−D−D T_D is equivalent to
  c ≥ D(N−D−D T_D)/(D+D T_D) = N/(1+T_D)−D.
Hence for every integer c in the displayed band BOTH the true floor and ceiling of R lie among the consecutive audited fixed-r candidates. Deletion/addition of actual points yields expected dimension for every smaller/larger order. In particular since 1+T_D≥2^(αD), the (slightly more conservative) widths ceil(2^((1−α)D))≤c≤N−D are all covered. Explicit guards hold for all sufficiently large D depending on α; no estimate of an unexecuted finite matrix search is used. This covers arbitrary binary factor count in its stated eventual regime and a whole exponential width band, but not arbitrary original vector dimensions, remaining central c, all secants of all Segres, or Lean formalization.
