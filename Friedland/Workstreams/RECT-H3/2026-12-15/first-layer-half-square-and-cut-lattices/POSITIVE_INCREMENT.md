## Further restrictions for a positive increment

Continue with \(d=1,\ n=s-\tau_v,\ R=r-v\), and \(z=a(x)\) for one selected \(j\). In this paragraph \(L\) denotes the block code above, not \(a+b-2\). We have the stronger identity
\[
                 L=L_j+D_z L_j,\qquad D_z=\operatorname{diag}(z)
\]
with scalar action on each block. In particular \(t\le n\) and \(t<\rho\).

Indeed \(\dim L=n+t,\ \dim L_j=n\). Let \(E_i\subset L^*\) be the dual image of block \(i\), of dimension \(t\). Their common intersection is zero, since the kernels of the block projections contain \(\pi(P_i)\), which together span \(L\) by the unselected \(F_i\) together with \(A_v\). By symmetric subset ranks their intersection on any \(t+1\) indices is already zero: the dimensions drop at least one per step until stable by submodularity on the annihilators. Let \(B:L^*\to L_j^*\) be restriction and \(A:L^*\to L_j^*\) dual to multiplication by \(D_z\) from \(L_j\) into \(L\). The map \(A-z_iB\) kills \(E_i\), and has rank \(n\) except at at most \(n\) distinct scalar values, since \(B\) is onto. Thus \(\ker A\cap\ker B\) lies in the intersection of at least \(R-n\ge t+1\) of the \(E_i\), and vanishes. Duality proves the identity. Comparing dimensions gives \(t\le n\). Projecting the identity to any block yields full block rank of \(L_j\), hence \(t<\rho\). In particular \(\tau_{w-1}\le\rho-1\), so the actual cut always has \(e\ge s+2-\rho\).

There is also a test reflecting the general third marks, with no auxiliary incidence on the pairs. Suppose \(R>c\) and \(g=2t-n>0\). Then
\[
                   g(R-2c+g)\le R-3 .                           \tag{8}
\]
To see this, multiplication by \(D_z-z_i\) on \(L_j\) is injective: its kernel could only be supported at the single block \(i\), whereas deleting any one block of \(L\) preserves its dimension by symmetric block ranks and \(R>\dim L\). Its image is therefore exactly the \(n\)-dimensional kernel of block \(i\) on \(L\). Thus
\(
 \pi(F_i)=(D_z-z_i)g_i
\)
for \(g_i\in L_j\), since \(F_i\in P_i\). The row code \(U'\) of the list \(\pi(F_i)\) on the \(R\) remaining labels has dimension \(n+t\), as noted above. It is contained in the puncturing of the row code of the original third marks, a generic \(c\)-plane. If \(X\) is the row code of the \(g_i\), then \(U'\subset X+D_z X\) by the displayed representation, so \(\dim(U'+D_zU')\le3n\). Thus \(U'\cap D_z U'\) has dimension at least \(g\), choosing all entries of \(z\) nonzero as we may. Apply the distinct-value displacement argument of (3) to the punctured \(c\)-plane; this proves (8).
