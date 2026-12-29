# Signed canonical positive and negative routing at s≥30, with the exact rounded cluster gate

Mathematical amendment to the already reviewed signed V4 positive, negative peeling and negative multicast constructions, and to the threshold48 arithmetic amendment SHA256 a58e2ad062aa5ba2146b8a9921f6b90e4cc186040e64c539c4d2f2aee730e954. Independent audit requested. No Lean, format scan, new tangent columns, or abstract substitute normal geometry.

Let \(4\le a\le b<c<(a-1)(b-1),\ L=a+b-2,\ c>L,\ r=\lfloor abc/(L+c)\rfloor,\ E=ab-r,\ \Delta=abc-r(L+c)\), and \(f(j)=j(L-j+1)\). On the actual canonical layer \(f(s)\le E<f(s+1)\), assume \(s\ge30\). Then:
- In the signed positive side \(E\le sL\) use exact V4 if \(a\ge3s+1\).
- In the signed negative side \(Y=E-sL>0,\ W=s(s-1)\) all \(Y<W\) are covered. For \(Y\ge W\) the exact new rounded criterion \(Y\le(s-21)W\) is sufficient. In particular **all negative** are covered when \(L\le(s-20)W+2s+1\).
- The separate \(G\le(q+1)W\) exact signed negative-peeling gate still applies at \(s\ge30\).
In these scopes the actual rank at \(r\) is \(r(L+c)\).

## 1. Positive arithmetic
Use exactly the previously amended V4 proof. Now \(L\ge6s\) gives \(2/L+s/c<1/90+1/6<.18\), and \(m/c<1/6+1/[6s(s-1)]+1/[6(s-1)]<1/5\). Consequently \(v\ge4m\) and \(v\ge145\). This suffices for all absolute v bounds exactly as in the s=48 version: m≤1 leaves ample units, m≥2 gives \((v-m)/2-1\ge m\), and \(\lfloor v/2\rfloor-1\ge m\). In the retained profile without 2 the bound \(m<c/6\) follows with the exact margin \(1-2/(s-1)>0\); the \(\{1,4\}\) profile has \(m<c/8\) by the same \(11/[6s(s-1)]+(1+1/(s-1))/(6s)\) bound. The sole-intermediate and G=0 cycles remain valid even at v145. Rank-one exclusion from genuine exterior radials still has \(r-s>L+1\) since \(a,b\ge91\). WIDE_EVEN and O1 coefficient comparisons themselves use only \(s\ge4\), and the allocations and exact \(\Delta\) probes for incidence are unchanged.

## 2. Peeling: refined q=1 complement usage
Use the exact signed private owners, packets and shaves of NEGATIVE_BEYOND V2. In its notation \(J>s(s+1),\ q=\lfloor L/J\rfloor,\ L=qJ+R,\ G=J-R,\ W\ge870,\ T=W-2\), and \(L>J\). Let \(M_2\) be a bound on the ordinary two-piece degrees and \(M\) the bound including ordinary unit use. Use the following refinements only for the fixed-label capacity and clean matching.
- With no positive small list (all after-free-unit positive lengths ≥T), no complement is needed; \(M\le L/T+L/W+3\).
- For q≥2 keep the same \(M_2=30+5L/W,\ M=31+6L/W\) in the old proof: \(X(1-5/W)-8\ge.98X\) since \(X\ge W\ge870\), and \((W+1)/(2W)<.501\). The actual \(L>2s(s+1)\) in this branch makes the old fixed-label estimate still valid at s=30.
- At q=1 and \(R\le19\), an initial large list has at most \(W+R=T+R+2\), so it is touched at most \(\lfloor(R+2)/2\rfloor+1\le11\) as an existing large complement before dropping below T (every such piece has size at least two). There is at most one completion as a small list, at most \(L/T+2\) final tile visits and at most \(L/W+1\) ordinary unit visits. Hence \(M\le15+L/T+L/W\).
- At q=1 and \(R\ge20\), the same true initial excess bound \(R(1-6/W)-8\) is \(\ge.59R\) at \(W\ge870\). Consequently fewer than \(.501/.59<.85\) of the \(n\) initially large targets can fall below threshold while small lists are being completed. Least-used choice among the surviving initially large targets allows at most \(1+(20/3)u/n\le8+7R/G\) complement touches on each. Add the at-most-one small completion, final tile and free unit bounds above to obtain \(M\le12+7R/G+L/T+L/W\). Here in the mixed-small-demand case \(G>W\), so \(R/G<L/W\). The untouched positive-length and true ordinary tiling arguments of the original proof apply unchanged.

For clean matching one may use uniform \(M_2=31+9L/W,M=32+10L/W\), dominating each displayed bound since \(L/T<1.003L/W\). The signed exact bridge assignments hold: \(L/2>2M_2\), \(9+2q+2M<L\), using \(L>930,\ W\ge870,\ J>930\). For the actual fixed-label count \(s+q(s+1)+Ms+3\), use the appropriate case-specific M (not the uniform Hall count). After dividing by L this is \(<1-4s/L\) in each case. Explicit upper bounds:
\[
\begin{array}{ll}
\text{no small:}&(4s+3)/L+1/s+s/T+s/W<.24,\\
q\ge2:&(32s+3)/L+1/s+6/(s-1)<.76\quad[L>2s(s+1)],\\
q=1,\ R\le19:&(17s+4)/L+s/T+s/W<.63,\\
q=1,\ R\ge20:&(14s+4)/L+7/(s-1)+s/T+s/W<.77 .
\end{array}
\]
All use \(L>s(s+1)\) and check worst at s=30; \(1-4s/L>1-4/31>.87\). Therefore the identical actual private-lift, ordinary-cell, normalized bridge, and exterior scalar system of NEGATIVE_BEYOND §§2,5 applies, with the original probe argument restoring incidence freedom after shaving. All labels are still those of \(r\) genuine points.

## 3. Multicast: exact rounded criterion and actual rank bounds
The signed exact hosts, real active exception clusters and inactive-singleton \(\Delta\) demand of the multicast proof are unchanged. For \(Y\ge W,\ Y\le(s-21)W\), put \(M=s-20\); the actual \(v>Y-2\ge W-2\ge M(M-1)\) splits into clusters of \(m=M-1,M\) as before. For every such m, since \(L\ge Y+s(s+1)+1\), 
\[
 \frac{mL}{Y}\ \ge\ (s-21)\frac{Y+s(s+1)+1}{Y}>s-20,\qquad
 \lfloor mL/Y\rfloor-1\ge s-21\ge Y/W .
\]
This is the **exact rounded lower-host filling criterion**. It is the same inequality used by the original allocation \(hW-A\) and the WIDE_FREE clean packet input; it is not the old stronger continuous sufficient condition \(Y^2+2WY\le(s-21)LW\). The signed host counts \(h/h+1\) still match the exact total. Since the canonical upper implies \(Y\le L-s(s+1)-1\), the whole negative interval satisfies the rounded criterion whenever \(L\le(s-20)W+2s+1\). If \(Y<W,\ L\le2(W+Y)\), the exact peeling fallback \(q=1,\ G\le2W\) of §2 applies.

In the large-Y branch the actual \(L>2s^2\) and \(m\le s-20\) give, with \(K=ML/Y+1\),
\[
 \begin{split}
 r-N &\le (2K+Y/W+4)s+m+3<2L,\\
 s+m+v_i+5 &\le 6s-15+Y/(s-1)<5s-17+L/(s-1)< b/4 .
 \end{split}
\]
The first follows as in WIDE_FREE from \((2s-39)/(s-1)+7/(s+1)<2\); for the last use \(Y<L-s(s+1)\), \(b\ge L/2\), and \((5s-17)/(2s^2)+1/(s-1)<1/8\) at \(s\ge30\). The clean Hall degree bound \(8K+2Y/W+9\le8L/(s-1)+2L/W+17<L/2\) holds. The same affine row-column prescriptions on the actual exceptional support have homogeneous capacity \((a-s-m)(b-s-m-v_i-5)>21(3b/4)>r-N\). The pair of geometric conditions on small/large supports is unchanged: \((m-1)(s+1-m)\ge2s\) at \(m=4\) and \(m=s-20\); the individual actual image has dimension \(>mL/2\). Here actual \(m\ge s-21\ge9\), and all true ordinary groups and normalized shared-unit conditions remain as in source.

For its exterior check, \(\gamma=2M/Y+2/L<.075\) and \(\gamma(2s+1)<5\) (even bound by \((2s+1)(2/(s-1)+1/s^2)\)). Since \(b>W,\ a\ge2s+1\), for \(a\le W\) the increasing comparison \(aW/(a+W)-\gamma a\) is \(>2s-9>s+m+4\); for \(a>W\), use \(ab/L-\gamma a\ge .425a>.425W>2s-16\ge s+m+4\). Thus \(N>mL+2aK+b\), \(N\ge4a-6\); the other comparison \(f(2s)-E>(s-5)L>mL+K+2\) is unchanged. No assumption of full geometric rank from merely counts is made; these are exactly the conditions of the genuine WIDE_FREE exceptional-support and exterior comparisons.

For medium \(20\le Y<W,\ L>2(W+Y)\), take \(m=1,K=L/20+1\), so clean Hall remains \(0.4L+19<L/2\). The sharper actual label bound is \(s+m+v_i+5<6s+6<b/4\) because \(Y/W<1\) and \(b\ge L/2>W\). The exact previous exterior estimate
\[
 (N-2aK)/L>\tfrac{2}{15}(2s-4)-s/10-(7s+4)/L-2a/L>2
\]
still holds using \((7s+4)/L<.124\) and \(s\ge30\). The same literal single-exception rank and exterior incidence follow. The final requirement \(f(2s)-E>L+K+2\) follows as before. The arithmetic assignment, fixed normalized bridge and signed inactive singleton count are exactly the previous proofs.

## 4. Signed tiny Y with sharpened chain reserve
For \(1\le Y<20,L>2(W+Y)\), use unchanged exact hosts with \(vL+\Delta=cY\), and \(\kappa=W+Y\). The nonnormal count is \(<.034c\) and \(v+1<.012c\), as \(19/871+20/1742<.034\). Thus >.966c normal singletons. In even Y the same chains consume \(<.512c\) templates, leaving >.454c fresh normal singletons and \(B<.006c\) short templates. In odd Y the normal count gives \(B>.483c\). To get enough templates here use the **actual tighter partial-residual sum**, not mere division by two: writing the ordinary active remainder \(\ell=L\bmod\kappa\) and inactive remainder \(d=\Delta\bmod\kappa\), 
\[
 2(v\ell+d)-(vL+\Delta)\le-v(\kappa+1)+(\kappa-1).
\]
This follows from \(L-2\ell\ge\kappa+1\) and \(2d-\Delta\le\kappa-1\). For \(v\ge2\) the chain-template count \((v\ell+d)/\rho+v+1\), with \(\rho=Y+1\le20\), is at most \(cY/(2\rho)\le.475c\): \((v-1)\kappa/(2\rho)>v+1\). For \(v=1\) it is at most .475c+2<.477c; for \(v=0\) it is \(<c/(2\rho)+1<.251c\). Thus all odd chains fit the actual short supply. Available fresh owners and the original clean source constraints remain, including \(6(L/W+1)+9<L<c\). The tiny m=1 geometric hypotheses are those of §3 with \(K\le L/20+1\) and no more actual fixed labels. The fully inactive possibility \(v=0\) uses only the signed independent exterior evaluations.

All physical ordinary/paired lifts, actual exception arms and original exterior evaluations now apply. Active clusters have no kernel, inactive singleton nullities total at most \(\Delta\), and deleting auxiliary incidence probes never counts a synthetic direction. The actual signed tangent rank is \(abc-\Delta=r(L+c)\). This proof does not use any finite pointwise enumeration, rounding of the opposite ceiling, nor a hypothesis of generic auxiliary normal planes.
