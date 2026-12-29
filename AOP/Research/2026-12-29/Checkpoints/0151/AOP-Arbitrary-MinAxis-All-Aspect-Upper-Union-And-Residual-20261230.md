# Three-factor arbitrary-aspect floor union and exact remaining gates

30 December 2026 JST. Mathematical assembly; not Lean. The inequalities below are stated separately from the constituent geometry audits. Let 4≤a≤b<c<(a−1)(b−1), L=a+b−2, r=floor(abc/(L+c)), E=ab−r=ceil(abL/(L+c)), Q=ab/(L+c), and f(j)=j(L−j+1). Use the unique lower canonical s, 0≤s≤a−1, such that f(s)≤E<f(s+1), whenever the interval is invoked below. For c≥2b, E<ab/3+1+a(2a−4)/9<f(a) for relevant a; for s≥60 or100 the increasing lower branch is unambiguous. The paper result is the actual floor tangent rank r(L+c), not a new ceiling proof.

## 1. The positive-size gate already holds at c≥2b

For a≥9 and 2b≤c≤2L write u=2L−c in [0,2a−4]. Then
  E < ab/3 + ab u/[3(3L−u)] + 1
    ≤ ab/3 + a(2a−4)/9 + 1
    ≤ f(a/3)=ab/3+a(2a−3)/9.
The second line uses 3L−u≥3b, and the last uses a≥9. For c≥2L simply use E<ab/3+1≤f(a/3). Since f increases from 0 through a−1, canonical s<a/3 and hence a≥3s+1. Thus independent-audit PASS positive V4 applies to **every** canonical E≤sL at c≥2b,s≥100, any aspect. Here E<f(a) follows from the same bound since f(a)=a(b−1)>f(a/3); no assumption on canonical existence is implicit in this band.

## 2. Exact all-aspect contiguous band

Put
  S(L)=max(100, ceil(cube_root(L))+23).
The real cube root occurs only in this numerical sufficient condition and can be replaced by the minimal integer m with m³≥L. If 2b≤c≤floor(ab/S(L))−L, then Q≥S(L). Moreover E/L≥Q and E<f(s+1)≤(s+1)L imply s>Q−1 and hence s≥S(L). Writing m=ceil(cube_root(L)), we have (s−23)s(s−1)≥m³≥L. For this range all positive canonical layers follow from positive V4 and all true negative canonical layers follow from the signed multicast/tiny theorem: its Y<W branch needs no additional restriction, and if Y≥W then Y²+2WY≤(s−21)LW by L≤(s−23)W. The signed tiny fallback L≤2(W+Y) is already in the independent-PASS signed negative-peeling gate G≤(q+1)W.

For a≥100000, combine this with the reviewed short-gap (t=1..9), HALL, BRAID, and very-wide signed strips whose exact union is all L<c<2b. There is no missing endpoint between their upper c=2b−1 and the new lower c=2b. When floor(ab/S(L))−L<2b, this particular second interval is empty, not a claim that cubic clipping always reaches 2b. When it is nonempty it can reach c of order a^(5/3) at bounded aspect, substantially beyond a fixed multiple of L.

## 3. A full open wedge in (a,b), c>L entire

Assume a≥100000 and a²≤b≤a³/65. For 2b≤c≤4b−L, Q≥a/4, so s≥floor(a/4). Each of floor(a/4)−23, floor(a/4), floor(a/4)−1 is at least 249a/1000, while
  L≤a³/65+a < (249a/1000)³.
Indeed 249³/1000³−1/65=0.000053633615...>1/100000, and a/a³≤1/10^10. Thus s≥100, L≤(s−23)s(s−1), and §1 plus the same signed negative theorem give the entire central width interval (regardless of whether §2's more conservative S(L) would have recognized a boundary). For c≥4b−L+1 the continuous E is at most abL/(4b+1)=aL/4−aL/[4(4b+1)], and aL/[4(4b+1)]>1 at these a,b. Hence the rounded E/L≤a/4. Use the independently audited signed FOLDED theorem for 5/4≤E/L≤a/4 and signed charged + physical f1 at 1<E/L<5/4, valid since b≥a²≥24a. Strict balance gives E≥L+1: c≤ab−L−2 implies abL/(c+L)>L. Below the seam c<2b use the exact union of §2. Thus, subject to the signed multicast audit, *all widths L<c in strict balance* in this whole infinite first/second-axis wedge have actual floor rank. This does not claim c≤L, arbitrary b, or a new ceiling there.

## 4. Precise residual of these gates, rather than global coverage

For any 2b≤c and s≥100 no positive layer remains in this particular analysis. A strict negative layer has Y=E−sL∈(0,L), W=s(s−1), J=L−Y, q=floor(L/J), R=L−qJ and G=J−R. After the signed multicast and signed peeling gates, its remaining candidate region is precisely the conjunction
  Y≥W,   Y²+2WY>(s−21)LW,   G>(q+1)W.
For example G≤(q+1)W is automatic if J²≤LW, since G≤J and q+1>L/J. Therefore the residual excludes both a lower-Y window from the cubic condition and an upper-Y window J≤sqrt(LW). This is the complement of these sufficient theorems, not a statement that points in it are defective. Additional FOLDED, physical, charge and corrected-concentration sublayers remove some candidates. The small canonical sizes s<100, c≤L, smaller a where early bands do not cover every gap, higher numbers of factors, and every unsupplied ceiling are separate obligations and are not counted as resolved.

Dependency custody: independently audited AOP-Arbitrary-MinAxis-Signed-Wide-Canonical-Positive-General-V4-20261230.md; signed-PEELING V2 AOP-Arbitrary-MinAxis-Signed-Negative-Beyond-Full-Gate-V2-20261230.md (6ddca202...); pending independent audit AOP-Arbitrary-MinAxis-Signed-Negative-Multicast-And-Tiny-20261230.md (3e937edf...); and the separate already reviewed signed early strips and true upper FOLDED/charged/f1 outputs. This note only combines their exact true floor conclusions and keeps the conjunction above as an explicit next target.
