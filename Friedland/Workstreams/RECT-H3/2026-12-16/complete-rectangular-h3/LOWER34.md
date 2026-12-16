# Closing the upper flank at all remaining small widths

**M+C.** Assume
$$
    13\le a\le24,\quad a\le b\le34,\quad
    2L-5\le c<(a-1)(b-1),\qquad L=a+b-2.
$$
Put $r=\lceil abc/(L+c)\rceil$, $E=ab-r$. The genuine tangent sum at $r$ generic rank-one terms has dimension $abc$, with the required integer-grid witness.

Use the pinned dependencies of UPPER35.md at 1660eff1a996e3ec08a68beabc19a621409667b0, including MARKED §§1–2, MARKED_FAN §1 and THIRD §§1,3. In this packet use UPPER35 §2, CROSS_LIFTS, CROSS_COST **§1 only**, and EXCEPTIONAL_COLUMNS. No fresh projection, arm estimate, higher contact flag or F1 exit is needed. The auxiliary ranks in lower34.mjs are **not** ranks of sampled three-factor tangent matrices.

## 1. Ordered group tests with multiple marks

Use the actual full-record construction of MARKED. Here $p$ denotes the number of first coordinates in the test (normally $a$), not the dimension of a conormal space. Split the second coordinates into groups. A group of type $(n,H,s)$ uses $n$ columns, has quotient dimension $H$, and contains $s$ of the $k$ fixed diagonal marks. The marks in a group use distinct first coordinates among $1,\ldots,k$ and the first $s$ local columns. Across groups each of the $k$ first indices is used once. Choose $pn-H-s$ further independent generic products inside each group, independent also of its marks. The kernel count summed over the groups is the required product count. The quotient is the direct sum of the group quotients, but **the variations are in the full ambient space**.

For clarity, here is the ordered test **pair** including the cases $s>1$ and $p=k$. For source $(n,H,s)$ let $A$ have rows the unmarked products $x_\nu\otimes y_\nu$. For target $(m,G,t)$ let $F$ have as rows a basis of the annihilator of all its products, marks included. The product ranks are checked. If the groups coincide these are the very same products, not independent copies. Otherwise their mark rows can be taken to be $1,\ldots,s$ and $s+1,\ldots,s+t$ by permutation.

By the frame variation of MARKED §2 a cotangent annihilator lifts to a sum of kernel products with covector coefficients. Drop the marked summands, which have no private coefficients and disappear in the marked domain quotient. Denote the target components of the unmarked covectors by $\beta_\nu$. Variations of the source products require
$$
 \beta_\nu F(x_\nu\otimes Y_{\rm tar})=0,
 \qquad
 \beta_\nu F(X\otimes y_\nu)=0\quad\text{if source and target coincide}.
$$
Indeed, $X\otimes y_\nu$ has no components in other groups; $x_\nu\otimes Y$ can be varied separately in each target. Put $T_{iu}=\sum_\nu A_{\nu,(i,u)}\beta_\nu$. Membership in the raw joint domain gives $T_{iu}=0$ for $i>k,\ u>s$. Let $J$ have as rows a nullspace basis of the transpose of $A$ restricted to these cells, using the identity if there are none. The checked dimension is
$$
       d=(pn-H-s)-(p-k)(n-s)=kn-H+s(p-k-1).
$$
Write the list of covectors as $J^{\mathsf T}Z$. For each of the following private cells impose that $T_{iu}$ annihilates the target projection of the tangent domain of mark $v$:

* $i\le k,\ u>s$: use $v=i$;
* $i>k,\ u\le s$: use $v$ the mark at column $u$.

That projection is $F(e_v\otimes Y_{\rm tar})$, plus $F(X\otimes y_v^{\rm mark})$ exactly when the target contains $v$. The diagonal image is zero. No variations on shared cells are used. Full column rank of these equations and the product equations on the $dG$ unknowns forces this ordered block to vanish. Thus all ordered tests together kill the original cotangent, proving dominance in characteristic zero. Product independence, the kernel chart ranks and the nonzero minors are open conditions. Each test uses only the indicated groups and pulls back to a nonempty open on the common irreducible family of group products and quotient frames. The finite intersection is nonempty; the separate test specializations need not coincide.

## 2. Catalogs, and a transposed self test

All data are literal arrays in lower34.mjs; indices in the code start at zero.

* **plain**: 190 rows $(a,k,n,H,l,r',u,v)$ as in UPPER35 §1, with $k$ groups $(n,H,1)$ and unmarked types $(l,r',0),(u,v,0)$. 
* **blocks**: 317 rows $(a,n_1,H_1,\ldots,n_k,H_k)$ of $k$ groups $(n_j,H_j,1)$, with $b=\sum n_j$, $E=\sum H_j$.
* **nested**: 92 rows $(a,k,H,l,r',u,v,S)$ with **one** group $F_0$ of type $(k,H,k)$ and unmarked types $(l,r',0),(u,v,0)$.

For plain or nested, put $(b',E')=(b-kn,E-kH)$ or $(b-k,E-H)$ respectively. The script checks $lv-ur'=1$ and uses $b'\ge0$, $r'b'\le lE'$, $uE'\le vb'$. The multiplicities $vb'-uE'$ and $lE'-r'b'$ are therefore nonnegative integers and give exactly $(b',E')$. All ordered tests of §1 are checked including self and distinct-copy tests when needed. For $F_0$ only its self test is replaced as follows.

**Transpose (75 rows).** For nonempty $S$, transpose the local rectangle of $F_0$ from $a\times k$ to $k\times a$. Its raw joint domain was the entire local rectangle since all its columns were marked. In the transposed version all its rows are marked, again giving the whole rectangle. Private cells go to private cells with the same mark, and crossed cells remain crossed. The local self conditions are precisely those of the full local record: when projecting to this group, the other second coordinates in each tangent contribute zero. The $k$ entries of $S$ are $(n_j,H_j,1)$ with widths summing to $a$ and heights to $H$. Apply §1 to this smaller grouping with $p=k$; there are no exterior vector constraints. This proves nonemptiness of the self-test open on the space of all local unmarked products, after undoing transposition. The finer splitting was only a witness for this open; one does not demand that the other ordered tests work at the same finer splitting. The resulting open intersects the other ordered-test opens by the argument of §1. No smaller H3 theorem is invoked.

**Direct self (17 rows).** For empty $S$, **self** uses $R_*=k(a-1)-H$ unmarked products in $F_0$. For each $\nu$ use an ambient form $\widetilde\beta_\nu$ annihilating all the kernel products and $x_\nu\otimes Y_{F_0}+X\otimes y_\nu$. These are exactly the quotient covectors subject to the self product tests. Their dimensions are checked to be $z=H-a-k+2$. On $R_*z$ unknowns impose that for $i>k$, $1\le j\le k$ the form
$$
      \sum_\nu x_{\nu i}y_{\nu j}\widetilde\beta_\nu
$$
vanishes on the $a+k-2$ cells of row $j$ or column $j$ other than the marked diagonal. These are precisely the private-cell equations, so full column rank is sufficient. The rank checks use a linear system before elimination or equivalently its reduced system in the indicated kernel charts.

## 3. Concentrated-column records

The 409 **columns** entries are $(a,b,E,k,\mathrm{flip},m,q)$. Set $(A,B)=(a,b)$ or $(b,a)$ according to the flip bit for **record dominance only**. The incidence bounds are applied in the original orientation. For $m=0$ use the $B$ successive differences of $\lfloor j(E+k)/B\rfloor$ starting at $j=0$. Otherwise put $H_*=E+k-(B-m)q$, use the $m$ successive differences of $\lfloor jH_*/m\rfloor$ on the exceptional columns, and use $q$ on all others. This gives the $q_j$ of EXCEPTIONAL_COLUMNS §1. Its numerical hypotheses including (1) are checked.

For each distinct ordinary height the code **col** checks EXCEPTIONAL_COLUMNS (3), and **hot** checks (4)–(5) jointly for $m\ge2$; $m=1$ uses the automatic vanishing there. In **col** only the target frame rank is needed at any individual witness: the full-rank open for (3) intersects the nonempty open of independent owners in every other column. In the sole $m=3$ entry $(a,b,E,k)=(17,17,99,6)$ the heights are $(11,12,12,5,\ldots,5)$; this record handles $c=61$. These checks certify a genuine full record, not a direct sum assumption on the outstanding outputs.

## 4. Application and exact replay

Use THIRD for $E\le3b$. Above $3b$, UPPER35 §2 gives exactly the nonempty $c$-intervals and the initial positive, divisible and terminal reduced-denominator gates. The code uses the **same** scalar smaller-endpoint or integer larger-remaining-endpoint tests as in UPPER35 §2, including its CROSS_COST §1 loss and the same ordinary core options. Each new record is used only with a successful incidence exclusion at the identical $k$. In particular $r>ab/2\ge2L$, $k<a$ and $b>2k-2$ in the record tests. Constant-$r$ projection, not assumed monotonicity of a contact inequality, covers smaller $c$ when using the larger endpoint. This exhausts the upper flank. As there, interpolation of a nonzero literal tangent minor of degree at most $2abc$ gives an integer witness in $\{0,\ldots,2abc\}$.

**C.** Run `node lower34.mjs > out; cmp out lower34.log` with Node.js and no additional packages. Alternatively run all four `node lower34.mjs --shard=N` for $N=0,1,2,3$ and concatenate stdout in that order. **One shard alone is not a proof**, even though it traverses the scalar classification. With `--verbose` the additional lines starting with a left square bracket are exactly the per-system JSON transcripts (type, arguments, successful seed, columns, rows, nullity), hashed with LF endings by SHA256 separately in each shard. The script deduplicates systems before round-robin sharding. Matrix entries are determined by the literal parameters, the indicated construction and the state recurrence $s\leftarrow48271s\bmod2147483647$ returning $s\bmod1009$ after each update. One successful seed suffices; the computation found seeds at most 2.

| System | Count | Columns summed | Maximum columns |
|---|---:|---:|---:|
| pair | 2,343 | 304,854 | 578 |
| self | 17 | 14,968 | 1,920 |
| col | 639 | 263,170 | 648 |
| hot | 32 | 29,729 | 2,912 |

All 3,031 auxiliary systems have zero nullity modulo the prime 1009. Arithmetic is exact in binary64: the generator product is below $2^{47}$; the width guard is 3,200; delayed elimination stores at most $1008+3200\cdot1008^2$ before pivot normalization and multiplying by a pivot inverse stays below $2^{42}$. Pivot rows are reduced before back substitution. Dot products of residue vectors and the scalar interval products are also safely below $2^{53}$, with the same scalar bounds as UPPER35. The certificates lift by nonzero integer minors of the unreduced systems, or by clearing the pivot-chart denominators. No constancy of an arbitrary mod-1009 kernel dimension after lifting is assumed.

There are 15,783 nonempty intervals above $3b$ containing 25,726 triples. The terminal rule handles 213 triples (117 whole intervals). Interval labels: positive 2,787; divisible 1,040; reduced 117; higher 316; integer 194; extra_core 202; marked 3,661; mixed 315; transpose 5,695; self 1,047; col0 249; col1 128; col2 31; col3 1. The catalogs can overlap; these are counts of the selected gates only.

**Scope.** This closes the stated finite rectangle with exact certificates for auxiliary lemmas. It does not assert anything about the separate lower-$c$ flank without its own proof.

For the published CROSS_COST §1 and CROSS_LIFTS companion geometric statements, use `fc29f194675232a073a87817aef5ecbf99bffc40`, all-first-axes-from-25/. The earlier MARKED_FAN/ATLAS/FANS sources are pinned in [DEPENDENCIES](DEPENDENCIES.md).
