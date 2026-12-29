# Two-extra diagonal deformation: actual transverse kernels and a new exact cubic identity

Status: proven auxiliary facts and conditional reduction. Does not close room one. Uses already audited binary mixed terminal and true ternary leading/radial setup.

## 1. Actual joint first jets of the other two slices are injective

Keep the ternary two-extra sector: r=q+2, k=L−r, room R=3q−2L≥0, so 2r>L. In the genuine grouped mark configuration (U1,U2,U3,P), with u∈U1 fixed as collision site, the pair of first jet kernels K2=ker B2 and K3=ker B3 satisfies K2∩K3=0 generically.

Indeed omit slice1 and regard slices2,3 as a binary mixed-direction state with t marks in each basis slice and γ'=γ+t−1 common pure-direction budget, provided by P and U1\{u}; these are genuine generic points. The added full shared tangent at u (the omitted U1 mark) has its two independent pure value lines in the binary slices, exactly reproducing the actual base A2,A3 and its normalized first jets. The binary grouped remainder before adding u is
M−γ'−t(L+2)=M−γ−t(L+3)+1=r+1.
After adding its common value lines, both slice quotients have dimension r. Thus the mixed binary theorem has q=r, and its exact lower demand is L since 2r>L. The actual joint derivative at generic u has rank L, proving the intersection is zero. Its hypotheses M≥(L+2)^4, h≤L/4, t≥e2 and remainder all follow from the ternary setup. This is a simultaneous genuine-open condition, not arbitrary independence of Q,C,B2,B3.

## 2. Exact diagonal identity for the last corrected rotation

Let v,w be the two velocities, write w=v+δu, put
S(x)=s2 H2(x)−s3 H3(x),
R2(x)=C(x)−P_Q(x,s2 H2(x)),
R3(x)=C(x)−P_Q(x,s3 H3(x)).
Here H2,H3 are the actual quadratic coefficient tuples of the linear slices as before. The corrected skew residual T(v,w) of FinalRotation-Saturation satisfies the exact homogeneous polynomial identity
T(v,v+δu)−R2(v)+R3(v+δu)
=δ²[P_Q(v,S(u))+δ R3(u)].

Proof by elementary polarization: dC_v(w)−dC_w(v)=−δ dC_v(u)−δ²dC_u(v), and C(w)−C(v)=δ dC_v(u)+δ²dC_u(v)+δ³ C(u), so the combined cubic term is δ³C(u). Also P_H2(v,w)−H2(w)=H2(v)−δ²H2(u), and −P_H3(v,w)+H3(v)=−H3(v)−δ P_H3(v,u), while H3(w)=H3(v)+δP_H3(v,u)+δ²H3(u). Substitution into the corrected skew expression yields exactly δ²[P_Q(v,s2H2(u))−P_Q(w,s3H3(u))+δ C(u)], the claimed formula. No new derivative directions or independent jets presumed. At δ≠0 subtracting the two already included radial columns and dividing by δ² are true rank-preserving column operations.

Meanwhile for δ≠0 the leading span E(v,w) equals
H_Q(v)K2 + H_Q(v+δu)K3 + span(Q(v),P_Q(v,u),Q(u)),
since the three quadratic pair evaluations transform by the invertible scalar triangular polarization matrix. Thus the diagonal-limit residual span can be tested using fixed quadratic coordinates Q(v),P_Q(v,u),Q(u). K2∩K3=0 from §1 helps avoid a forced collision of the two polar-kernel groups at δ=0.

## 3. A conditional diagonal saturation reduction requiring no cubic-divisor parameter count

For a generic v, H_Q(v)K+CQ(v) has dimension 2k+1 where K=K2+K3: any dependence P_Q(v,k0)+bQ(v)=0 has either b≠0, complete-square incidence dim≤3k≤L−6, or b=0, projective parameters dim2k−1 and uniform derivative rank≥2k+4 imply incidence dim≤L−5. Suppose the two additional vectors R2(v),R3(v) are independent modulo this base, so F=H_Q(v)K+span(Q(v),R2(v),R3(v)) has dim2k+3. This is an additional hypothesis about their diagonal specialization; generic independence at v≠w does NOT establish it.

Project to A=C^r/F, dim R+3. For a generic v where dQ_v is surjective, set L_v(u)=P_Q(v,u) mod F (onto linear map) and Q_v(u)=Q(u) mod F. Their rank-drop locus has codim≥2: L_v(u)=0 has codim R+3; for Q_v(u)=a L_v(u), complete the square Q(u−a v)∈F because Q(v)∈F. All Q fibers have dim≤k, so the set of u with fixed a has dim≤k+(2k+3)=3k+3, varying a ≤3k+4=L−R−2. Thus these columns are generically independent and fail together only in codim≥2.

If the final rotation always fails, the identity of §2 and full rank of the diagonal E+R2+R3 limit for generic u force
P_Q(v,S(u)) mod F ∈ span(L_v(u),Q_v(u)).
The same UFD saturation argument as in the FinalRotation proof now uses just a linear and a quadratic column (no arbitrary correlated cubic row factors). The rational coefficients have no divisor poles, hence are polynomials; homogeneity gives a linear form ell_v(u) and scalar a_v such that
P_Q(v,S(u)) mod F = ell_v(u)L_v(u)+a_v Q_v(u)
for every u. This is a strong necessary form of any failed repair, conditional on the stated diagonal independence.

The outstanding obligations are to prove diagonal independence (or handle its exact failure) for the genuine correlated linear-block quadratic jets, and to turn this necessary identity into contradiction by tracking the δ coefficient of the exact diagonal formula. This note makes no claim either step is finished.

## 4. Alternative sufficient critical-pair criterion

A simpler sufficient condition for all repairs, even if the cubic-divisor-size gate fails, is the existence of λ with H_λ corank2 and two distinct simple roots v,w on P(ker H_λ) of the restricted binary cubic C_λ, such that E(v,w)+span(R2(v),R3(w)) has full rank 2k+5. Then λ annihilates this entire space: it annihilates all H_Q(v),H_Q(w) outputs and Q(v),Q(w), and both cubic values vanish. Pairing λ with T gives dC_λ,v(w)−dC_λ,w(v). Both terms are nonzero because the roots are simple and distinct. Independent nonzero rescaling of v,w preserves the full-rank condition and allows making the difference nonzero. Hence T supplies the last dimension at an actual full-rank leading pair and the normalized genuine determinant persists. Establishing such a critical pair uniformly for arbitrary correlated K2,K3,H2,H3 is open. No inference is made merely from marginal genericity of Q,C.
