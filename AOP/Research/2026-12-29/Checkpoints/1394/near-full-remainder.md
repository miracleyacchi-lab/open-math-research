# Actual near-full nonowner remainder via disjoint step-p cycle tilings
2027-01-02 JST. Refines complete packet PROOF.md SHA9f624c7187c4320e7534c607149f64c3e6b2551a90189b9c7cb8e944d2 (same control recurrence and physical ν derivative). Exact upper-side row count independence for s=Lu−1, no arbitrary remainder claim. Useful lower reverse critical with ordinary balanced upper arithmetic.

Let p>=2,L>p,gcd(p,L)=1,m=L+p,k=floor(L/p),r=L−pk (1<=r<p). Nonowner leftover rho=L−1 families, row count r0=m−1=rho+p (desired ceil(m rho/L) when q=1). Let d=gcd(p,rho)=gcd(p,r−1), p_c=p/d, rho_c=rho/d, r_c=(r−1)/d, h_c=p_c−r_c=(p−r+1)/d. Assume
 rho >= (r−1)(p−r+1)+2d²
if r_c>0 (automatic L>=3p²+1). For r_c=0 no bound needed. We prove exact full column rank of actual nonowner augmented packet m rho columns into L(rho+p) rows.

Use control T0=[[A,0],[B,0]] with A diagonal rho-th roots a_l, B_{u,l}=a_l^u with U p shifts modrho, and M_l=a_l^p, actual lambda=t^p,y Vandermonde. As before top recurrence leaves p rho initial modes, bottom normalizable near nu0 and rank equivalent to polynomial evaluation of a^u z^j modulo Q_l(z)=z^p−nu Σ_{j'=1}^{p−1}a_l^{p-j'}z^{j'}−a_l^p. Here evaluation map rows pL (polynomials), columns p rho (remainder coords); show SURJECTIVE (transpose actual bottom independent). Actual finite T perturbation to distinct nonzero slopes and physical V remains as complete proof.

## Cyclic arc starts in each step-p cycle
Step p on Z/rho has d cycles by congruence a=0..d−1. Each cycle length rho_c=p_c k+r_c, step p/d coprime rho_c. Choose p_c starts of arcs, first r_c long gaps k+1 then h_c short gaps k, covering exactly cycle. In scaled coordinate (divide frequency minus a by d), long step increment +h_c, short −r_c mod rho_c, because pk=rho−(r−1). Thus closed integer walk from offset to offset+r_c h_c and back. Let offset_a=a(r_c h_c+2) in this scaled coordinate. Across cycles these translated intervals disjoint and separated by two (including any carry of 1 below), no wrap by stated bound d(r_c h_c+2)<=rho_c. Actual U comprises p starts across all cycles.

At nu0, for last exponent j=p n+z, 0<=z<p, frequencies are u+p n. For z<r (n=0..k), each cycle all frequencies covered and duplicate E short endpoints (next starts). For z>=r (n=0..k−1), no duplicates and missing C long endpoints (start−d r_c). If r_c=0, C empty hence base surjective. Else actual row kernel includes difference pairs for (z,e),0<=z<r,e∈E, high n=k endpoint minus low n=0 next-start. Coker columns indexed (z',c),r<=z'<p,c∈C.

As complete proof, first nu derivative of high duplicate polynomial remainder into deficit residue z' contributes k a^{e−(z'−z)}, no wrap; low n0 no derivative. Thus transfer nonzero k iff e+z=c+z' modrho.

## Surjective matching via tiled intervals
Fix a cycle a. Write any exponent z or z' as d n+ζ,0<=ζ<d.
Restrict source z<r to n=0..r_c−1 (all ζ), i.e. 0<=z<=r−2. For a downward arc with scaled endpoint e0 (relative offset), actual E frequency e=a+d(offset_a+e0). Its selected source position
  e+z = a+ζ+d(offset_a+e0+n)
tiles all scaled downward unit segments [0,r_c h_c−1] for each ζ, once each.

Target z'>=r=d r_c+1 has n=r_c..p_c−1 when ζ!=0, n=r_c+1..p_c−1 if ζ=0. For an upward arc with scaled start c0, actual missing frequency c=a+d(offset_a+c0−r_c), hence
  c+z'=a+ζ+d(offset_a+c0+n−r_c).
These target positions tile all upward unit segments for ζ!=0 and a subset for ζ0. Closed walk upward/downward tilings same interval. Thus each target position matches exactly one chosen source position within same cycle and ζ. Distinct positions across cycles: a+ζ mod d may coincide, but quotient carry floor((a+ζ)/d) only0 or1, and offset_a intervals length r_c h_c separated by2. Bound prevents wrap; no collision with any other chosen source/target. Therefore selected submatrix of induced derivative is permutation matrix times k, covers all missing coker columns. Additional source kernel directions unneeded. Finite nonzero nu gives surjective remainder map by pivot-Schur (full column bottom actual), original nonowner packet independent. Physical equal last-owner projection Y and ordinary family support literal as before; no fake directions.

## Consequence
For general s=Lu−1>=L (u>=2), combine u−1 complete packets of m rows (special ALL radial + nonowner) and this leftover rho=L−1 family,m−1 row nonowner packet. Actual exact augmented column independence at retained row r_total=m(u−1)+(m−1)=m u−1=ceil(m(Lu−1)/L) for q1. Apply q-lift q→q+1 (adds s rows; exact) to general m=qL+p, retained row m u−q since ceil(ms/L)=m u−q. Keeping extra actual quotient rows preserves independence. Thus previous balanced-upper nonperfect family reverse low→high s=Lu−1,r=mu−1 works for all q>=1 (r>=ceil), with upper/lower exact arithmetic when final smaller fraction supported. This is an actual near-full remainder theorem, not all rho.

No numerical tensor rank or Lean. Peer pending.
