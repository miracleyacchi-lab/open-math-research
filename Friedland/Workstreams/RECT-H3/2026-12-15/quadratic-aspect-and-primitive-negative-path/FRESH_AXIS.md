# Fresh-second-axis formulation of the genuine perfect negative path

This gives an exact whole-pattern reduction; it does not prove its final determinant is nonzero generically. It avoids treating a carried subspace as if it were independent of the shared radials.

Use the notation of the nonclustered path manuscript. Assume $4\le a\le b<c<(a-1)(b-1)$, a perfect critical budget $r(a+b+c-2)=abc$, and $sL<E<(s+1)(L-s)$ with $s\ge1$. Put $Y=E-sL$, $L=a+b-2$, $W=s(s-1)$, and $v=r-sc=cY/L$. Here $0<Y<L$, and $a\ge2s+1$ by the first-transfer dimension estimate. There are $s$ actual labels in owner group $I_i$ on each coordinate $e_i$ of $C=\mathbb C^c$. Each group sends its ordinary $W$ directed crosses as actual divided third-factor differences to the successor $i+1$, cyclically. Let $z_j=\sum_{i\in N_j}\lambda_{ji}e_i$ be the third factor at exception $e_j$, using the interval-overlap supports of the path. Every label still supplies all its radial columns; no specializations of its first or second factors are needed in the reduction.

The support incidence graph is a forest: between two consecutive common endpoints of the two interval partitions, there are $(\#\text{owners})+(\#\text{exceptions})-1$ nonempty overlap pieces, and consecutive pieces share a support vertex. Exactly common endpoints split components. Each exception has at least two neighboring owners (its interval has full length $L>Y$), each owner meets at most two exceptions, and two exceptions have at most one owner in common. Nonzero weights can be gauged to one by rescaling owner third coordinates and exception vectors in each tree. Owner/radial spans and the already chosen cross destination spans are unchanged by this diagonal gauge. Thus no additional randomness is hidden in the $\lambda_{ji}$.

## Exact first-factor quotient

Fix all genuine first vectors $x_\ell$ generically and leave **all** second vectors $y_\ell$ independently generic, including the exceptions. Put $U_i=\langle x_h:h\in I_i\rangle$, $G_i=A/U_i$, and $g=a-s\ge3$. Quotienting $A\otimes C$ by the owner tangent rows first gives $G=\bigoplus_iG_i$. For each exception define the genuine row vector
\[
 t_j=(\lambda_{ji}\bar x_{e_j,i})_{i\in N_j}\in G ,
\]
where a bar denotes projection to $G_i$. Let $Q=G/\langle t_j:1\le j\le v\rangle$. At each owner the at most two incident exception vectors are independent in $G_i$. By choosing a basis for their lines and a complement $H_i$, one gets an explicit direct decomposition
\[
 Q\cong \bigoplus_i H_i \ \oplus\
 \bigoplus_j\left(\bigoplus_{i\in N_j}\mathbb C\,\bar x_{e_j,i}\right)/\mathbb C\, t_j.
\]
In particular $\dim Q=c(a-s)-v=ca-r$. The arm spans already eliminated are precisely the genuine $B$-free columns, i.e. their first/third vectors tensored by all of $B$, and no radial condition was discarded.

For each label $\ell$, let $R_\ell\subset G$ be the span of the vectors $\bar x_{\ell,i}$ at individual owner coordinates $i$ (its full radial third-factor arm before modding out by the exception rows). Define subspaces before projection to $Q$ by
\[
 \widetilde S_\ell=
 \begin{cases}
 R_\ell+G_i+\bigl(U_i\bmod U_{i+1}\bigr)_{i+1},&\ell\in I_i,\\
 R_\ell+\pi(A\otimes z_j),&\ell=e_j .
 \end{cases}
\]
Here $\pi:A\otimes C\to G$ is the owner quotient and the subscript denotes insertion at that owner coordinate. In the owner case the $G_i$ term is the owner's first-free arm. Its $s-1$ transported crosses at this fixed $y_\ell$ together with its radial line at $i+1$ give precisely the projected $U_i$ term. In the exception case the additional term is the exception's first-free arm. Therefore, with $S_\ell$ the image of $\widetilde S_\ell$ in $Q$, the rank condition for the entire normalized tangent construction is exactly
\[
 \sum_{\ell=1}^r S_\ell\otimes y_\ell=Q\otimes B. \tag{*}
\]
This keeps the factual coupling of all shared radials: the *same* $y_\ell$ multiplies the entire subspace $S_\ell$. It would be wrong to make each column inside $S_\ell$ carry a new independent second factor.

## Each label has exactly the expected width

If $\ell\in I_i$, the first two distinguished coordinates $i,i+1$ contribute $g,s$ dimensions and the other $c-2$ coordinates each contribute one radial line, so $\dim\widetilde S_\ell=c+a-2$. To see it intersects $\langle t_j\rangle$ trivially, any exception meeting an owner outside $\{i,i+1\}$ has zero coefficient in an intersection vector: at that owner the at most two incident projected exception vectors and the projected $x_\ell$ are independent in $G_k$ by $g\ge3$. At most one remaining exception can be supported in those two owners because supports share at most one owner and each has size at least two. If present, its component at $i+1$ is nonzero modulo $U_i+U_{i+1}$ by genericity and $a\ge2s+1$, forcing its coefficient zero as well. Thus $\dim S_\ell=c+a-2$.

If $\ell=e_j$, $\pi(A\otimes z_j)$ has dimension $a$ since the intersection of the participating $U_i$ is zero, already for two generic owners. Its intersection with $R_\ell$ is the one line $t_j$: a first vector with projections proportional to $x_{e_j}$ lies in the intersection of all $U_i+\mathbb C x_{e_j}$ for participating owners, and two such spaces already intersect in $\mathbb C x_{e_j}$ by $2s\le a-1$. Therefore $\dim\widetilde S_\ell=c+a-1$. Any linear combination of the exceptional $t$'s there has vanishing coefficient on every exception meeting an owner outside $N_j$, by the same independence of two projected exceptions and the radial vector. No other exception has its entire support in $N_j$ by the overlap property and its support size at least two. Consequently the intersection with the whole $t$ span is exactly $\mathbb C t_j$ and again $\dim S_\ell=c+a-2$.

Thus (*) is exactly square at a perfect format:
\[
 \sum_\ell \dim S_\ell=r(c+a-2)=b(ca-r)=\dim(Q\otimes B).
\]
There is no loss at the fully explicit first-factor projection or at any individual label before the independently generic second factors have been exposed. The unsolved step is independence of this particular family of tensor subspaces. A bare matroid count or abstract interval cut is not a proof of (*).

## A second optional exact quotient

As $r> b$, choose any $b$ distinct labels and change second-axis coordinates so their genuine independent $y_\ell$ are the basis vectors of $B$ (or specialize them directly to that basis). If they are indexed $\ell_1,\ldots,\ell_b$, quotient their direct sum of $S_{\ell_k}$ in the respective coordinate factors. Then the determinant becomes the independent fresh-label block map
\[
 \bigoplus_{\ell\notin\{\ell_1,\ldots,\ell_b\}} S_\ell
 \longrightarrow \bigoplus_{k=1}^b Q/S_{\ell_k},
 \qquad
 (u_\ell)_\ell\longmapsto\left(\sum_\ell y_{\ell,k}\,[u_\ell]_k\right)_{k=1}^b.
\]
It remains square of size $(r-b)(c+a-2)$. The fresh variables $y_{\ell,k}$ in this expression are independent, but within each block the scalar multiplier is shared. This exact reduction is one way to attack the direct sparse-pattern rank or to check it independently of the previous all-radials-first replay.
