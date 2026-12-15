# Complete uppermost layer \(E=2L-3\) at all strict dimensions

**M.** In strict rectangular H3, let \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r\). If \(a\ge8\), \(E=2L-3\), the actual critical tangent span is full, unconditionally in every \(b,c\) and every residue of \(L\). This extends the two-by-three actual rectangle proof beyond \(3\mid L\), using genuine shared receiver rows. The remaining \(a=5,6,7\) formats are covered by the affine plain gate, the \(3\mid L\) theorem for \(a=6,7\), and the exact pair/Gale replay described below. With the previous proof-gate screening, it implies the full interval \(b\le d\le L-3\) for all \(a\ge35\). Unrestricted H3 remains open.

## 1. Regular receivers and integer layout

Use the notation, actual third vectors, and extra radial label of the two-by-three rectangle proof. At every special receiver \((i,j)\), take a distinct extra radial label \(\ell\) and specialize \(x_\ell=x_i+x_j\). For a prescribed sender combination \(F=\sum F_s\), use third factors \(e_k-\sum e_s,\ e_k\). The three necessary receiver constraints, on \(F\), are exactly
\[
                 A=F(x_i,y_j),\quad B=F(x_j,y_i),\quad C=F(x_i,y_\ell).
\]
They vanish as explained previously. For a receiver assigned to just one sender these tests plus its three radial equations amount to the full two-by-three rectangle.

If \(T=2c-r\le0\), the usual unassigned pairs suffice. Otherwise \(LT\le3c\), and we take \(T\) singleton sender axes and \(c-T\) receiver pairs. Put \(q=\lfloor(L-3)/3\rfloor\), \(w=L-3-3q\in\{0,1,2\}\). Assign \(q\) ordinary receivers to each sender. There remain at least \(\lceil wT/3\rceil\) receiver pairs, exactly enough for the following grouped layout:
* \(w=0\): no additional receivers.
* \(w=1\): group senders in triples (one shared receiver each), with a possible singleton (one ordinary receiver) or pair (one shared receiver).
* \(w=2\): group senders in triples (two shared receivers each), with one individual additional ordinary receiver per leftover sender (one or two).

The local proof for any one sender group uses at most \(3L-6\le r\) marks (\(9q+6\) for \(w=1\), \(9q+9\) for \(w=2\), fewer for \(w=0\)) including sender owners, all ordinary or shared receiver labels, and one additional radial label per such receiver. For the first inequality use \(1+3q\) per sender and three labels per bridge, giving \(3+9q+3w=3L-6\) even for a full triple. For the second, \(r=ab-2L+3\ge3L-6\) follows from \(ab-5L+9\ge0\) at \(a,b\ge8\). All extra labels are distinct within that local proof and distinct from its owner and receiver labels. They may be actual owner labels of *other* packets; proof conditions for different groups will be intersected as open conditions, not by simultaneously imposing the specializations.

## 2. The bridge for \(w=1\)

Write the group owner axes \(1,2,3\). For a two-sender tail, take \(3\) to be a dummy outside radial label with \(F_3=0\). The single shared receiver combines all present senders. Specialize its marks in a limiting family as
\[
 x_i=x_1+\varepsilon^2 u,\quad x_j=x_2+\varepsilon v,\quad 
 y_\ell=y_3+\varepsilon y_i,\quad x_\ell=x_i+x_j .
\]
Leave the other indicated factors freely variable. Work with divided radial rows: for \(F_1\) divide the radial at \(i\) by \(\varepsilon^2\), for \(F_2\) divide the radial at \(j\) by \(\varepsilon\), and for \(F_3\) divide the radial at \(\ell\) by \(\varepsilon\), using that each form kills its own marked lines. All divided equations are polynomial and equivalent to their corresponding original radial conditions when \(\varepsilon\ne0\).

The third test \(C/\varepsilon\) is regular after replacing its \(F_2\)-contribution by \(-F_2(x_j,y_\ell)/\varepsilon=-F_2(v,y_\ell)\) using the radial equation at \(\ell\), and using \(F_3(x_i,y_\ell)=\varepsilon F_3(x_i,y_i)=0\). The limit of \(C/\varepsilon\) is \(-F_2(v,y_3)\). The limit of \(A\) is \(F_2(x_1,y_j)+F_3(x_1,y_j)\), and that of \(B\) is \(F_1(x_2,y_i)+F_3(x_2,y_i)\). Thus if the three respective tests
\[
             F_2(v,y_3),\qquad F_3(x_1,y_j),\qquad F_1(x_2,y_i)
 \tag{1}
\]
kill the corresponding limiting residual lines, then the limiting system kills all three in this order (skip the dummy). We prove the required scalar ranks in §4.

## 3. The two bridges for \(w=2\)

Use \(F_1+F_2\) in one receiver, \(F_3+F_2\) in the other. Distinguish their labels by \(U,V\). In each receiver take \(x_i=x_2+\varepsilon u\), \(x_\ell=x_i+x_j\), independently varying all other factors. Divide the radial at \(i\) by \(\varepsilon\) for \(F_2\). The limiting tests \(A,C\) in each receiver see *only* its outer form (respectively \(F_1,F_3\)); the test \(B\) then sees its \(F_2\) component when the outer forms vanish. The six selected scalar tests are therefore
\[
 F_1(x_2,y_{jU}), F_1(x_2,y_{\ell U}),\quad
 F_3(x_2,y_{jV}), F_3(x_2,y_{\ell V}),\quad
 F_2(x_{jU},y_{iU}), F_2(x_{jV},y_{iV}).
 \tag{2}
\]

## 4. Exact fixed-rank incidence for the limiting scalar systems

Fix a sender, quotient by its two owner lines, and call the resulting form dimensions \(a-1,b-1\). Its limiting scalar base equations consist of \(r-1\) radial conditions (some normalized), and \(q\) ordinary receivers' three further constraints. Thus their kernel has dimension at least \(w\). We show the base equations augmented by its assigned scalar test(s) in (1) or (2) have no nonzero form. Singletons treated by an additional ordinary receiver are the same argument with a full rectangle rather than (1) or (2). For \(w=0\) no additional scalar tests are needed.

Write \(AB=(a-1)(b-1)=r-1+3q+w\). For \(\rho\ge5\), we prove that every group's fixed-form cost is its displayed number of equations or larger, so the total is at least \(AB\). For lower ranks see the explicit losses below. Costs depend on the actual free projected factor parameter spaces, not abstract rows.

* An ordinary receiver assigned to the selected sender has full two-by-three cost 6 by \(C_{2,3}(\rho)=6\). An ordinary receiver of a different sender contributes only its three radials \(F(x_i,y_i)=F(x_j,y_j)=F(x_i+x_j,y_\ell)=0\); these cost at least 3. Indeed any vanished row image \(F(x_i,-),F(x_j,-),F(x_i+x_j,-)\) costs \(\rho\) on its free row parameters, whereas if none vanishes each independent column costs one. All three rows live in a separate group disjoint from any other groups.
* For the \(w=1\) bridge, include the other two sender owners' radial equations in its special group. For the first form the augmented limiting graph is four edges from \(x_2\) to \(y_2,y_j,y_3,y_i\), plus the edges \((x_3,y_3),(u,y_i)\). If the \(x_2\)-image vanishes, its cost \(\rho\) plus the two independent radials suffices; otherwise it cuts four columns and each extra row imposes its own equation, or the corresponding column in the right radical costs the additional \(\rho-1\). Thus cost is at least 6. For the second form the graph is \(x_1\) to \(y_1,y_i,y_3\), \(v\) to \(y_j,y_3\), and \(x_3\) to \(y_3\). If the first two row images are independent, impose five column constraints then one test on \(x_3\), or lose that last test at a right radical costing an additional \(\rho-2\) at \(y_3\). If the two images are proportional nonzero the rank loss costs \(\rho-1\), of which at most one of these six constraints is lost. If one image vanishes its cost \(\rho\) and the surviving row's at least two covector tests suffice; both vanishing costs \(2\rho\). Thus cost is again at least 6. For the third form there is the complete two-by-two rectangle on \(x_1,x_2\) and \(y_i,y_j\), plus the separate edges \(x_1,y_1\) and \(x_2,y_2\); it costs 6 by the same stratification (independent, proportional, or zero images). In a two-sender tail only the first two computations are needed, with dummy label 3 still contributing its raw radial.
* For \(w=2\), the middle form has two separate normalized groups \((u,y_i),(x_j,y_j),(x_j,y_\ell),(x_j,y_i)\), one in each bridge. Each costs 4: if the \(x_j\) row image vanishes its own cost already exceeds 4; otherwise the three independent column tests are followed by the \(u\)-test, or by the extra right radical condition at \(y_i\). The other two sender owners are free unaffected radials.
* For an outer form in \(w=2\), combine the two bridge groups with the middle owner's radial at label 2; the remaining outer owner's radial is free. Let \(X=F(x_2,-)\), \(D=F(x_{jU},-)\), \(G=F(x_{jV},-)\), with \(U,V\) exchanged if needed so the selected outer belongs to \(U\). The nine normalized scalar equations impose \(X\) on \(y_2,y_{iU},y_{iV}\); both \(X,D\) on \(y_{jU},y_{\ell U}\); \(G\) on \(y_{jV}\); and \(X+G\) on \(y_{\ell V}\). If \(X\ne0\), the loss of two tests from \(D\) proportional to \(X\) costs \(\rho-1\) independently on \(D\). A vanished \(G\) or \(X+G\) loses one test and costs \(\rho\) independently on \(G\). If \(X=0\), its cost \(\rho\ge5\) covers the first three and two paired tests lost, leaving four tests from \(D,G\) (any further losses from vanished \(D,G\) cost \(\rho\) each). So cost is at least 9. This covers six bridge radial conditions, the included sender radial, and the two required extra tests.

For \(\rho\le4\) one may use the following losses from \(AB\):
* \(\rho=4\): assigned and unassigned ordinary groups have their full cost (the rectangle cost is 6). The shared group also has full cost except the outer form of \(w=2\) when \(X=0\); that gives cost at least 8 instead of 9. Thus loss at most 1.
* \(\rho=3\): each assigned ordinary group loses one, other ordinary groups lose none. The \(w=1\) special groups still cost at least 5 by the displayed case splits (in the second form one zero row image leaves at least two column tests, enough). In \(w=2\) the middle form still pays 4 in each group, including when \(x_j\) is in the radical: it pays 3 plus the \(u,y_i\) condition. Each outer form pays at least 7 in its group, with the possible loss only when \(X=0\). Thus total loss at most \(q+2\).
* \(\rho=2\): assigned ordinary groups cost 4, with loss \(2q\); unassigned ordinary groups still cost 3. Discard all special bridge constraints, including included other owners' radials, losing at most 9. A last individual ordinary rectangle, when present, can also be discarded for loss at most 5, but occurs only instead of a bridge. Thus total loss at most \(2q+9\).
* \(\rho=1\): assigned ordinary groups cost at least 2, losing \(4q\); unassigned ordinary groups likewise cost at least 2 (either both row images vanish at cost 2 or the nonzero rows and their distinct columns give at least 2). There are at most \(2q\) such groups. Discard the special group as above. Total loss at most \(6q+9\).

Now \(AB-\rho(L-\rho)=(a-1-\rho)(b-1-\rho)\). At \(a,b\ge8\) this exceeds or equals the displayed losses; substitute \(q\le(L-3)/3\), check at \((8,8)\), and observe the margins increase separately with \(a,b\). Thus projective incidence excludes all nonzero form ranks.

All of these are dimension counts conditional on the single fixed form in the applicable quotient by its fixed owner axes. We vary every other indicated projected factor independently, except the declared polynomial specializations. Thus there is a nonempty open of simultaneous scalar full rank at the regular limit, obtained by intersecting the open for each scalar system on the common irreducible special parameter space (no assumption of independent normalized systems). Subtracting the \(w\) independent selected tests from each full-rank system shows its base kernel has dimension exactly \(w\) and the selected tests kill it. For a singleton using the extra ordinary receiver, a spare constraint may be unused. The triangular limit argument in §§2–3 now implies that at nonzero \(\varepsilon\) near the limit the necessary scalar system kills all sender coefficients in that packet.

## 5. Passing back to actual simultaneous conormal equations

At some nonzero \(\varepsilon\) the necessary scalar equations (now undivided) have full rank. Release the perturbation constraints other than \(x_\ell=x_i+x_j\) for each of the declared receiver groups; injectivity of this scalar system is a nonempty open on that irreducible specialized space. In particular \(y_\ell\) can be released here, removing any collateral restrictions on pure receiver ranks. On this space each receiver \(K_i\cap K_j\) is zero generically, by the disjoint coordinate triple argument after quotient from the two-by-three rectangle proof. There are at most \(3q+2\) declared receiver pairs for the current packet. The other declared groups require at most \(3q-1,3q,3q+1\) triples for \(w=0,1,2\) respectively. These fit in \((a-2)\lfloor(b-2)/3\rfloor\): the sufficient bound \((a-2)(b-4)\ge3(L-2)\) holds when \(a\ge10\), when \(a=9,b\ge11\), or when \(a=8,b\ge12\). For the six smaller pairs \((8,8),(8,9),(8,10),(8,11),(9,9),(9,10)\) the available counts are \(12,12,12,18,14,14\), at least the needed \(10,11,12,13,12,13\). The quotient has exactly \(r-3\) radial slots; use disjoint triples and fill all remaining coordinate cells with the unaffected radials. All receiver opens intersect the scalar rank open. Thus after the scalar constraints kill every \(F_s\), the actual packet conormal system also kills every \(H_k\). Its full-rank minor persists upon release of all extra radial specializations. The packet-rank opens for all groups, and the unassigned receiver opens, intersect in the common full actual pair space. The original tangent rank and integer-grid statements follow as before.

## 6. Small short dimensions

For \(\alpha=3\), the affine plain-receiver bound covers \(v=\lfloor L/3\rfloor\ge3, 2v+1\le b\), including every \(b\ge2a-1\). At \(a=6,7\), the configurations with \(L\equiv0\pmod3\) are also covered by the original two-by-three rectangle theorem. All remaining \(a=5,6,7\) formats on this layer have explicit arithmetic enumeration and literal primal tangent rank GF(1009) certificates in the companion five-primal replay, independently checked by the actual pair/Gale bounded-upper small replay. They certify exactly the finite gaps, not additional infinite families. For \(a=4\) this deficit would give \(r=2b-1\), but \(c\ge b+1\) implies the critical fraction is at least \(4b(b+1)/(2b+3)>2b-1\), a contradiction. Together this closes the whole \(E=2L-3\) layer at every strict admissible \(a,b,c\).
