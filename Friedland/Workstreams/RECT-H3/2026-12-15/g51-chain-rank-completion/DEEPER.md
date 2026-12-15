# Genuine G51 diagnostic intersection below mixed narrow width

Use the exact G49A/G51 singleton normalization, \(M>K>d+1\), \(1\le d\le K-2\), \(M\ge2d\), and a genuine fraction \(M(d+1)=K\lambda+r\), \(0<r<K\), with \(\ell=\lambda+1\le M\). Put \(h=M-\ell\). Suppose \(K\) admits a partition into \(K-d\) chain lengths \(m_\nu\ge2\) such that
\[
                          m_\nu(h+1)\le M
                          \qquad\text{for every }\nu.                 \tag{C}
\]
Then the exact original and private ranks are \(M(d+1)\) and \(K\lambda\), and the diagnostic augmented rank is \(\min(M(d+1)+d,K\ell)\). In particular G50F holds:
\[
                          \dim(R\cap D)=\max(0,r+d-K).
\]
This new proof does not use a polynomial-bin width gate or extra exponent count. Only original/private rows enter the genuine H3 budget. The fixed-quotient transfer still uses G50B's established hypotheses; general graph feasibility remains separate.

## Exact diagnostic rank

Use the graph construction in h3/G51 note g51-chain-couplings-and-narrow-original-full: take \(v(T)=T^2\), use \(d\) disjoint pair-difference columns \(W\) for the \(d\) ordinary directed path edges, and prescribe \(YW=e_{j+1}\), \(YTW=-e_j\) on the edge \(j\to j+1\). These are actual normalized derivative tests. Since the path noninitial vertices are distinct, \(D=Y(W)\) is their \(d\)-dimensional coordinate span. For the actual length-\(\ell\) matrix use a generic \(\ell\)-plane \(Z=\ker P\subset\mathbb C^M\), where \(P\) has \(h\) rows, as its third evaluation image. The derivative kernel on a chain of \(m\) vertices comes from an endpoint sequence \(x\) with \(PT^s x=0\) for \(0\le s<m\); its state on vertex \(j\) is the appropriate power of \(T\) on \(x\).

A nonzero diagnostic last-slot vector \(z_*\) may be represented by an arbitrary generic row \(\Psi\) on \(Z\). On this chain its diagnostic tests for the \(m-1\) noninitial vertices are exactly \(\Psi T^s x=0\) for \(0\le s<m-1\). The \(\Psi\) is shared across all chains, as required. For every coordinate subset \(I\), the restriction of the \(m\) power stacks of \(P\), plus the \(m-1\) power stacks of the one extra row \(\Psi\), has generic rank \(\min(|I|,mh+m-1)\). To see this, allocate disjoint subsets of eligible coordinates to each row of \(P\) with capacity \(m\), and to \(\Psi\) with capacity \(m-1\). Each resulting Vandermonde power block has full rank, and the total capacity gives the bound. The finitely many required support and chain-length rank opens, with full rank \(P\) and nonzero \(\Psi|_Z\), intersect. Thus each derivative-plus-diagnostic chain kernel has dimension \(M-mh-(m-1)\), nonnegative under (C), and has full spark for individual coordinate evaluations, also after any assigned ordinary zeros as before. In particular the base \(dM+d\) derivative-plus-diagnostic rows are genuinely independent: summing these chain dimensions gives \(K\ell-dM-d\).

The ordinary pair and unpaired rows initially impose same-chain coordinate tests. Choose transfer assignments from their surplus cokernels to the deficient chain evaluation spaces. The row-selective actual perturbation from the chain proof applies **unchanged**: keep \(YW\) and \(YTW\) fixed while varying \(W\) and solving for \(Y\), so both the derivative test and diagnostic \(D=YW\) (as well as \(z_*\)) are fixed. The coupled rank argument now uses the preceding augmented full-spark kernels instead of the unaugmented ones. It realizes exactly the lesser of the total ordinary surplus and total deficiency. Hence the augmented rank is \(\min(M(d+1)+d,K\ell)\), from valid parameters, without assuming independent rowspace rotations.

At original length \(\ell\) and private length \(\lambda=\ell-1\), the unaugmented chain condition of the earlier proof follows from (C): the respective \(h\)'s are \(h\) and \(h+1\). Their ranks are therefore exactly \(M(d+1)\) and \(K\lambda\). These and the augmented rank are simultaneous nonempty opens as in G51. The diagnostic projection identity gives G50F.

## Unbounded deeper-than-narrow family

For integers \(j\ge2,\ 1\le s\le j,\ d\ge2j^2\), put
\[
                       K=d+j,\qquad M=K+d-s.
\]
Then \(M>K>d+1\) and \(M\ge2d\) automatically. The remainder is genuinely
\[
 r=(j-1)(j+s),\qquad \lambda=2d+2-j-s
\]
because \((d-s)(d+1)=(d+j)(d+1-j-s)+(j-1)(j+s)\) and \(0<r<d+j\). Thus \(h=2j-3\). Choose \(j\) balanced chain lengths with largest \(\lceil(d+j)/j\rceil\), all at least two. Their gate (C) holds since
\[
 (2j-2)\lceil(d+j)/j\rceil
 \le (2j-2)(d/j+2)\le 2d\le M.
\]
In particular \(2\le s\le j\) reaches below the G51 mixed narrow width \(K+d-1\) by an unbounded amount. This is an unbounded local theorem, not all remaining smaller widths.
