# FORTYEIGHT residual: a direct three-exit cover

**Scope.** This certificate checks the exact arithmetic conditions in the frozen FORTYEIGHT comparison routine, not the geometric implications of those conditions. Neither the original subdivision nor any predecessor cover is required as a premise.

## M. Domain and endpoints

In the residual part of FORTYEIGHT put
\[
48\le a\le64,\quad 1\le X=b/a<400,\quad L=a+b-2,\quad c>L,
\quad E=ab-\left\lceil abc/(L+c)\right\rceil>3b.
\]
Here and below the first axis and the layer are integers. Let \(Q=E/L\), \(s=\lfloor Q\rfloor\).
The reductions for nonnegative and equality budgets are used **before** this box argument:
\[
 2s+1\le a,\qquad 0<Y=E-sL<L-s(s+1).
\]
For \(X\ge4\) assume \(3(c-L)>b\), the complement of the previously dispatched short gaps and HALL_WINDOW. Since \(L\le2b\), we have \(Q>3/2\) and hence \(1\le s\le31\), and \(s<Q<s+1\).

Use each row of boxes.tsv as the product of the closed integer axis interval \([a_-,a_+]\), the closed aspect interval \([x,z]\), its layer \(s\), and the half-open ratio interval \((d_-,d_+]\). The strict lower endpoint for the ratio is essential.

To see why the empty-interval convention in the frozen box function still applies, on an aspect interval \([x,z]\) one has
\[
 Q>\frac{3b}{L}=\frac{3}{1+(1-2/a)/X}\ge
 \frac{3}{1+(1-2/a_+)/x}.
\]
Together with \(Q>d_-\) and \(Q>s\) this gives the strict lower bound used in the code. The unchanged natural and canonical caps bound \(Q\) above: writing \(D=c-L\), \(D_0=1/3\) if \(x\ge4\) and 0 otherwise,
\[
 Q\le\frac{ab}{L+c}=\frac{a}{2(1+(1-2/a)/X)+D/b}
 \le\frac{a_+}{2(1+(1-2/a_-)/z)+D_0},
 \qquad Q<s+1-\frac{s(s+1)}{a_+(1+z)-2}.
\]
Also \(Q\le d_+\). Thus a lower bound at least the upper bound makes the subinterval empty, including for the new rational endpoints.

## M. Continuous cover from a finite witness

Fix any integer \(48\le a\le64\) and \(1\le s\le31\). Retain rows whose first-axis interval contains \(a\) and whose layer equals \(s\). Form the ordered list of all distinct retained aspect endpoints, together with 1 and 400. Between each pair of consecutive endpoints, use only rows whose aspect interval contains the **whole closed segment**. Sort their ratio intervals by increasing left endpoint and then right endpoint. Starting at \(d=s\), check each left endpoint is at most \(d\), then replace \(d\) by its maximum with the right endpoint. At every step the processed intervals cover \((s,d]\): each point newly above the previous maximum is strictly above this interval's left endpoint and at most its right endpoint. This includes seams because the right endpoints are included. The final maximum is \(s+1\), so the indicated closed segment times \((s,s+1]\) is covered. The closed segments cover \([1,400]\), including all seams. Taking the union over the discrete axes and layers proves the stated coverage without sampling values of \(b\), \(c\), \(X\) or \(Q\).

The 731 nonempty-by-test boxes use only the width condition of §1, the balanced submersion test, and the ordinary full-plane mixed-product test of §§3–4 with \((u,k_*)=(0,0)\). Thus **within these residual comparisons**, neither the long-singleton extension of §2 nor the folded-cross exit is needed. This says nothing about uses of these results in other reductions or in SIXTYFIVE.

## C. Exact arithmetic

The verifier evaluates the pinned box formula at every row after forcing rational division at all 142 ordinary division sites. See README.md for the correction. Results: 301 mixed, 250 submersion, 180 wide, 10 empty; total 741. The coverage test checks 527 axis/layer pairs and 3,736 closed aspect segments. An exit label is not accepted on trust. The original 395 construction endpoint groups are also checked.

For context, the published split has 1,439 leaves before ratio expansion, or \(1439+396\cdot15+5=7384\) comparisons afterwards. This is a reduction of 6,643 comparison rows, not a timing claim. The smaller cover was found by subdividing or merging adjacent boxes and sometimes enlarging an aspect interval. In particular, all 30 former folded leaves lie at \(X\ge64\) and \(2\le s\le11\). Before merging, for \(2\le s\le10\) it sufficed to use \((a_-,a_+,x,z)=(48,64,63,400)\), and for \(s=11\) the two boxes \((48,56,55,400)\) and \((57,64,63,400)\). The independent coverage test does not rely on this search history.

## O. Lean dependency boundary

There is no claim that 741 comparisons prove H3 by themselves. The original reductions to this residual domain, the common contact and projection inequalities, the three geometric implications, the exact interval certificates and the final span-to-grid connection must be established with the same hypotheses. This packet contains no Lean terminal.
