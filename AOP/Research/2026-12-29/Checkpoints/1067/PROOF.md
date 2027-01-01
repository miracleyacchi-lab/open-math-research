# All perfect three-factor boundary formats by actual binary/ternary marked induction

January 1 2027 JST. Independent mathematical consequence of accepted exact marked leaves, strongest possible statement **for perfect boundary only**; no earlier Friedland/PAPER upper, no new finite rank witnesses or Lean. No priority claim against literature.

## Theorem

For integers 3<=A<=B and C=A+B-1, assume ABC/(A+B+C-2) is integral. Then every ordinary secant rank has its expected affine tangent-sum dimension:
```
dim T_r = min(ABC, r(A+B+C-2)).
```
Equivalently this proves all-ranks nondefectivity for every perfect vector format on this boundary. It includes odd and even A,B and arbitrarily large minimum. Nonperfect formats are not asserted here.

## Arithmetic and structure

Put L=A+B-2 so C=L+1, D=A+B+C-2=2C-1=2A+2B-3. Since gcd(C,D)=1, perfectness is equivalent to D|AB. Let integer ell=AB/D>0 and r=ell*C. Since D>2B (A>=3), ell<A/2, and r is the unique perfect critical rank. The exact identity AB-r=ell*(C-1)=ell*L will be used below.

Decompose the largest actual vector factor of dimension C into 2-dimensional summands and, when C is odd, precisely one 3-dimensional summand and remaining 2-dimensional summands. All dimensions positive and C>=5. For each summand indexed i of width v_i in {2,3}, use precisely t_i=v_i*ell ordinary physical points whose C-label belongs to that summand; these are independent generic actual factor labels in the product for this restricted support. The total ordinary count is sum_i t_i=ell*C=r.

The actual projection of each complete original ordinary tangent to block i from a point in that block is its local ordinary tangent in (v_i,A,B), and from any other block is its C-direction (now first-axis) full fiber over that point's actual A/B pure core. All these summands genuinely belong to original tangent span: varying largest-axis arm through arbitrary independent block directions gives the direct projected fibers; other arms retain their own block. Thus the original affine span is direct sum over i of the actual marked span in (v_i,A,B), with t_i ordinary and u_i=r-t_i first-axis auxiliaries, and zero other-axes auxiliaries. Raw width in block i is
```
t_i (A+B+v_i-2) + v_i(r-t_i)
= t_i L + v_i r
= v_i(ell L+r)
= v_i AB.
```
It remains to certify actual full rank of each marked child, not merely its raw count. For each fixed i, all ordinary/local variables and other labels' aux A,B coordinates are independently free in the common parameter product; generic child nonempty rank-open pulls back to nonempty open. Once each child admits a valid full witness, the finite intersection over common actual product is nonempty by irreducibility. No independent generic replacement of shared labels.

## Every width-2 child

t=2ell is an integer with 2<=t<A<=B. Actual binary marked owner counts m=n=t (ordinary labels truly shared), within both core dimensions and neither equals1. Exact independently accepted CP0883 combined binary evaluator §4 states rank min(2AB,t(A+B)+2u). Its true raw value is 2AB by previous arithmetic. Thus each binary child full.

## The sole possible width-3 child

C odd implies A,B same parity; since D odd and AB=ell D, ell has parity of A. Therefore t=3ell has parity A. We have
```
3 <= t < 3A/2.
```
If t<=A, actual owner counts m=n=t are in 3<=m<=A and 3<=n<=B. CP0899 exact ternary independent-owner bounded kernel theorem gives actual rank min(3AB,t(A+B+1)+3u)=3AB.

If t>A, set d=t-A, s=2A-t. Then d positive even and s>A/2. Also exact AB=ell(2A+2B-3) rearranges
```
B = ell(2A-3)/(A-2ell),
```
where A-2ell>0. Its comparison B>=3ell is equivalent to 6ell>=A+3. Since 3ell>A and A>=3, 6ell>2A>=A+3. Hence t<=B, the true larger-core bound. For A=3,4,5,6 the parity of ell and 0<ell<A/2 force t<=A (A4 has no such ell in this parity). Thus current case A>=7. If d=2, s=A-2>=5=d+3. If d>=4, then d>=3 and s>A/2>=3.5, so s>=3. These are precisely the independently accepted CP0935 ternary middle ordinary perturbation gates with its mandatory clarification (not the independent-owner formula beyond its domain): A<t<=B, and either d>=3,s>=3 or d in {1,2},s>=d+3. Actual generic rank min(3AB,t(A+B+1)+3u)=3AB for arbitrary u, no other aux. Thus the possible ternary child full in every case.

## Conclusion and source locks

The common restricted physical tuple has full dimension sum_i v_i AB=ABC. Its raw total is rD=ABC, hence all original r ordinary tangent blocks are independent in the linear direct-sum sense. Removing any whole marked blocks gives correct lower r'<=r; appending arbitrary actual points gives full dimension upper r'>=r. General rank-open on unrestricted ordinary point product transfers all these witness ranks to generic points. By Terracini this is the claimed all-ranks affine dimension statement; projective dimension is affine minus one for positive r. This is a symbolic proof for all perfect boundary formats, not a finite shape scan, and does not prove any nonperfect boundary or general AOP by itself.

Accepted source hashes, rechecked:
- CP0883 actual binary all counts, /tmp/aop-binary-marked-all-counts-20270101.47iuTK/PROOF.md SHA 1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a.
- CP0899 actual ternary independent-owner 270 kernels, /tmp/aop-ternary-bounded-kernels-20270101.eHS5MW/PROOF.md SHA e21c35cfb2fa1627644885bc84d80be3f53c9fd3d03555dca89157a795236996. Independent original rank log SHA45ffd8d8a2de1d4afd59dc7ebeacd173a5c6bdb4e0beecad265565c90a62aeda. 
- CP0935 actual ternary middle ordinary perturbation, /tmp/aop-ternary-middle-ordinary-perturbation-20270101.ncrOnV/PROOF.md SHA 5cb5bb4df12baa3fd0344e60068f77005cacd633d431f29798a808785dd3e8d7 with mandatory immutable clarification /tmp/aop-ternary-middle-perturb-clarification-20270101.2tCxlG/ADDENDUM.md SHA81988f051356ede33e50461bfe5462e6832f78f97cd0d327797411c687f76364. Independent original 45 kernel replay log SHA1413838e602a48fcadfec1fd24c0b0bfd75aeb9a680de7e92170f3e8dd363493.
- Proof does not use any unverified prior boundary upper or H3 reconstruction. All these are actual characteristic-zero marked rank proofs, independent audits already retained. Original finite bounded residue evidence not rerun. Distinct from previous CP0938 perfect family special parameter construction.

Peer review requested of this arithmetic/actual-label application.
