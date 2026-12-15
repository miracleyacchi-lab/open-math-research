# Complete center layer at every strict admissible dimension

**M+C.** If \(d=E-L=b-1\) in strict rectangular H3, the original tangent span at the critical \(r\) is full for **every** admissible \((a,b,c)\). No aspect, parity or slack condition remains on this layer. The proof is general outside an explicitly enumerated finite complement. The 73 complement formats are each certified by an exact actual pair/Gale rank.

Put \(\alpha=a-1\), \(j=b-a\). Then \(L=2\alpha+j,\ E=2L-\alpha,\ g=\alpha-4,\ T=2c-r,\ d=b-1\). We use the actual graph, normalized ranks, affine transfer and literal grid bridge of the pinned ALL_WIDTH_CENTER proof. For clarity the exact local numerical requirements in its center case may be read directly off its proof as follows:

* A positive block has part \(e\ge1\), width \(v=\lfloor Le/\alpha\rfloor\) or \(\lceil Le/\alpha\rceil\), \(n=2v-e\), \(h=v-e\), and signed surplus \(s=Le-\alpha v\). Require \(v>e,\ n+1\le b\). On a strict ceiling, with \(\chi=-s>0\), require \(g h\ge\chi\) to exclude mixed-only nonzero projective duals. The lower common-zero incidence works because \(b-1-q\ge g\), here \(q=1\).
* For every strict floor / strict ceiling pair, require \(n+n'+1\le b\) and
\[
 \min_{1\le k\le\min(g,h')}\big((g-k)(h'-k)+kv\big)>s+\chi-2.
\]
The affine transfer proof uses precisely these inequalities: the coefficients of the upper dual in the ordinary target are free before testing its graph, and the fixed lower-code lifts contribute \(k(v-z)\) affine conditions at \(z\) common zero nodes. This is the actual graph argument, with no assumption that the resulting kernel planes are freely variable.

For a multiset of positive blocks require \(\sum e_i=T\) and \(\lceil LT/\alpha\rceil\le\sum v_i\le c\). Their strict upper deficits dominate the strict lower excesses, since the difference is \(\alpha\sum v_i-LT\ge0\). Use the actual cross-block incidence to kill all lower kernels. Add plain \(e=0,v=1\) blocks for any remaining third dimensions: these are already injective and do not need to receive from the lower blocks. This is an exact full-rank assembly with \(r\) labels and \(r-c\) Gale rows. No parity or divisibility requirement is added.

## All widths for \(\alpha\ge43\) by strict-pair arithmetic

Choose an integer \(p\ge6\) with \(6p+7\le\alpha\le p(p+2)+1\); these intervals cover all \(\alpha\ge43\). Partition \(T\) into parts \(p,p+1\). This is possible because \(T+1>(r-1)(\alpha-1)/(E+1)\ge\alpha(\alpha-1)/6>p^2\). Take floors initially and raise them as needed to achieve the budget, or fill the remaining width with plain blocks if all strict floors were raised. The critical inequality gives \(LT\le\alpha c\). Write \(m=p+1\). Any ordered strict pair uses
\[
 n+n'+1\le6m+2\lfloor jm/\alpha\rfloor+2\lceil jm/\alpha\rceil+1
          \le6m+j+2\le b .
\]
Indeed \(m/\alpha\le1/4\), and the middle bound follows by the four residues of \(j\) mod 4. The single block and marker fit as well; \(v\ge2e\), \(h\ge e\), and \(gh\ge2\alpha\). A strict receiver has \(h'\ge e'+1\). When \(k\ge e'+1\) the bracket above is at least \(2e(e'+1)\) from \(kv\) alone. When \(k<e'+1\) use
\[
   (g-k)(e'+1-k)+2ek
      =2e(e'+1)+(e'+1-k)(g-k-2e)\ \ge\ 2e(e'+1).
\]
Here \(g\ge2e+e'+1\). Equal part sizes have complementary residues \(s+\chi=\alpha\), and distinct sizes give cost at least \(2p(p+2)>2\alpha-4\). Thus all positive blocks and strict pairs satisfy the numerical requirements. This is an analytic proof, including the finite-field-free \(a\ge44\) conclusion.

## Exact periodic arithmetic for \(5\le\alpha\le42\)

The replay selects a single adjacent-part rule for each of the 893 classes \((\alpha,j\bmod\alpha)\), possibly starting above its first width. For \(p=1\) the rule uses just unit parts; otherwise \(p,p+1\) partition any \(T\ge p(p-1)\). The criterion \(T+1>(r-1)(\alpha-1)/(E+1)\) and monotonicity of that right side in \(b\) justify the layout once it passes at the representative. All relevant floor/ceiling types are checked at that representative.

To pass to \(j+\alpha\), each width \(v\) rises by \(e\), each \(n\) by \(2e\), each \(h\) by \(e\), and all residues remain unchanged. The gate explicitly imposes \(2e\le\alpha\) for a single block and \(2(e+e')\le\alpha\) for each strict pair, so fit persists. The mixed-only dual exclusion improves. The minimum bracket is nondecreasing: at old ranks every entry increases, and a new rank larger than the old \(h'\) has cost at least \(kv\ge h'_{\rm old}v_{\rm old}\), no less than the old minimum. This proves the whole infinite width class from the arithmetic check; no extrapolation of a tangent-rank sample is used.

In the finite prefixes, the replay searches all positive \(e\) with floor and ceiling widths and uses exact integer bitsets to require \(\sum e=T,\ \lceil LT/\alpha\rceil\le\sum v\le c\). It branches on an incompatible used pair by removing one or the other type. Any feasible compatible layout survives a branch. This gives 870 explicit reserve layouts. Only the 47 tested formats in the exact complement require the separate finite pair/Gale certificates.

## Remaining small cases and actual finite-rank proof

At \(a=5\), the pinned quadratic-width theorem already proves every \(b\ge25\). Its 26 remaining strict center formats with \(b<25\) are exhaustively listed by the critical interval and verified here. At \(a=4\), \(r=2b-1\) would follow, whereas at \(c=b+1\) the dimension fraction already exceeds \(2b-1\); there is no such strict format.

For the 73 finite formats the replay constructs genuine first/second factors over \(\mathbb F_4\). It forms \(W\), the actual annihilator of the radial pairs, and all \(K_i\subset W\) by imposing the real two-arm equations at each pair. It then chooses an actual \(h\times r\) full-row-rank Gale matrix with \(h=r-c\), and confirms exact injectivity of the sum of the \(K_i\) into \(\mathbb F_4^h\otimes W\) with their actual Gale columns. A basis of the right kernel supplies the third coordinates. The original conormal equations therefore have zero kernel over \(\mathbb F_4\); a full original minor has nonzero polynomial reduction in characteristic two. This gives the complex rank and the exact prescribed integer-grid witness. Neither these certificates nor the finite arithmetic replay extend a sampled rank by interpolation in the dimensions.

This proves the whole \(d=b-1\) layer, not arbitrary \(d\). Joined to the preceding \(a\ge26\) upper-band theorem and the archived last three layers, it gives \(b-1\le d\le L\) for every \(a\ge26\).
