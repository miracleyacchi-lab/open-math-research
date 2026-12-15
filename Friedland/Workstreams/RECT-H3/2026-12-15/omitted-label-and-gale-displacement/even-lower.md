# The lower side of the even-dimensional two-plane theorem

Suppose $a=2s\ge6$, $a\le b<c<L=a+b-2$, and $r=\lceil abc/(L+c)\rceil$. Put $m=\lfloor r/s\rfloor$. Then H3 holds if
$$
 2r+m(b+c-2)\ \ge\ 2bc .
$$
In particular this always holds when $s\mid r$; in general the test is equivalent to $\sigma=r(L+c)-abc\ge(r\bmod s)(b+c-2)$. Together with the known boundary and cyclic upper theorem this gives **all** $c$ for even $a$ with $a/2\mid r$.

Partition the first factor into $s$ two-planes and assign $m$ or $m+1$ labels to each, totaling $r$. Each assigned size $M$ satisfies $2\le M\le b$, since $2bc/(L+c)<b$, $s$ is integral, and $2bc/(L+c)>2b/3$. Also $r>b+c$ because $6bc-(b+c)(2b+c)=(c-b)(2b-c)>0$ and $L+c<2b+c$.

In one fixed two-plane consider the vector-valued bilinear conormal $F(y,z)$ with values in its two-dimensional dual. Its $M$ own labels provide all three arms, while each of $N=r-M$ outside labels gives two scalar outputs at the outside pair $(y,z)$, by the full first-factor arm. Choose independent middle and third factors at the own labels and distinct first-factor directions in the plane. In own bases the entries at $(i,i)$ vanish by the first-factor arm. At $(i,j)$ for distinct own indices, both first directions annihilate the entry so it vanishes. Entries with only one own index range in a line, and entries with neither index are unrestricted. Thus the initial dimension is
$$
 U=M(c-M)+M(b-M)+2(b-M)(c-M)=2bc-M(b+c)\le 2N .
$$
Process the outside labels as generic independent pairs. Each pair removes two dimensions whenever some evaluation has rank two. A last one-dimensional space needs only one pair. It remains to justify that a collapse to pointwise rank at most one never costs too many tests.

Suppose after $j$ outside labels the remaining space has dimension at least two and every evaluation has rank at most one. In the polynomial ring of the two sets of variables, any two elements now have zero $2\times2$ determinant identically. Take one nonzero element and divide its two components by their gcd (if one component vanishes the common line case is immediate). The resulting primitive vector $Y$ divides every element as a vector: coprimality in the polynomial UFD and the determinant identity make its scalar multiplier a polynomial. The gcd and quotients may be taken bihomogeneous, since factors of a bihomogeneous polynomial are bihomogeneous, by the minimum and maximum degrees separately in each variable set. Thus the primitive vector has bidegree $(0,0),(1,0),(0,1)$ or $(1,1)$; the last would imply dimension one.

* If it is a constant direction $\theta$, write each element $\theta\phi(y,z)$. Except for at most one own index with $x_i\in\ker\theta$, the middle and third arms make $\phi$ descend modulo both corresponding own vectors. The remaining own index imposes its scalar evaluation. Even if there is no exception, we can relax to the same bounds by choosing any one exceptional index. Before the outside tests, the scalar space for each such choice has dimension
$$
 M_0=(b-M+1)(c-M+1)-1,\qquad U-2M_0=(M-2)(b+c-2M)\ge0.
$$
Generic outside evaluations are independent up to this dimension for each of the finitely many choices: the full set of evaluations separates the scalar forms, so choose them successively, and intersect the opens. Hence at most $\max(0,M_0-j)\le N-j$ dimensions remain.
* If $Y=Y(y)$ is linear in $y$, its two components are independent by primitivity. For each element $Y(y)f(z)$, every own middle arm forces $f(z_i)=0$ since $x_i\circ Y$ is a nonzero linear form. Among the $j$ processed outside labels, at most $b-2$ middle vectors lie in $\ker Y$, by general linear position. At the others $f$ must vanish on their third vectors. Hence the residual dimension is at most $\max(0,c-M-\max(0,j-b+2))\le N-j$, using $r\ge b+c-2$. This bound holds even though $Y$ may depend on the processed data. The case of $Y(z)$ is symmetric.

Each subsequent generic outside pair removes at least one dimension while the space is nonzero. The estimates suffice at whatever stage the collapse occurs. These successive generic choices may be implemented over independent indeterminates. All local full-rank conditions hold on nonempty opens in the same factors, so intersecting them kills the whole conormal. This is a direct proof, not an asymptotic estimate or a test bounded in $b,c$. The usual maximal-minor grid bridge applies.
