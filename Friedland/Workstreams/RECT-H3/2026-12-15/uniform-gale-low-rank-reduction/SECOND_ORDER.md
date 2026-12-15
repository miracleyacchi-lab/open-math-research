# Second-order Gale constraint in every dimension

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. A necessary structural condition for any hypothetical generic defect, not its exclusion. Use the notation of [PROOF.md](PROOF.md). Let $t>0$ be the generic nullity, $F$ a general vector of the right kernel, and $B=(b_\alpha)_{\alpha=1}^h$, $b_\alpha\in W^*$, a general nonzero left-kernel vector (one exists by the budget inequality). Put $P=\langle F_i\rangle$, $Q=\langle b_\alpha\rangle$ of dimensions $p,q$, $\beta_i=\sum_\alpha\Gamma_{\alpha i}b_\alpha\in K_i^\perp$, $Q_i=Q\cap K_i^\perp$. Then
\[
P\perp Q,\quad
h p-t_{\rm alt}\ \le\
\dim\big(G_\Gamma(\textstyle\bigoplus_i(K_i\cap Q^\perp))\cap P^h\big),
\qquad t_{\rm alt}=2\left\lfloor\frac{(p-1)(q-1)}2\right\rfloor.
\]
Equivalently the dimension of the indicated direct sum must be at least $t+hp-t_{\rm alt}$. These necessary inequalities involve the actual, possibly non-general-position $K_i$ from the point configuration.

**Proof.** Hold the actual pairs fixed, so $W,K_i$ are fixed, and vary only Γ around a point of generic maximal rank. For a perturbation $\delta$ of Γ write $A_\delta$ for the corresponding linear perturbation of $G_\Gamma$. For each $\delta$ constant rank implies $A_\delta F\in\operatorname{im} G_\Gamma$ and $\langle B,A_\delta F\rangle=0$. Using single-entry perturbations yields $P\perp Q$ and the vectors $A_\delta F$ span exactly $P^h$. The same statement holds for every element of the right kernel, not just the chosen $F$.

Choose a lift $R$ (a linear right inverse on the image). Block elimination in an invertible rank-sized block of $G_\Gamma$ yields the second derivative
\[
\langle B,A_\delta R(A_{\delta'}F)\rangle+
\langle B,A_{\delta'} R(A_\delta F)\rangle=0 .                 \tag{2}
\]
Indeed the complementary Schur block is identically zero in a neighborhood of unchanged rank in the Γ variables. Its coefficient in the product of the two perturbation parameters gives (2). The identity is independent of the choice of lift as the first derivative kills all right-kernel corrections.

For $V\in P^h$ write $X=R(V)$. If $\delta$ has only row $\alpha$, with coefficients $u_i$ such that $\sum_i u_iF_i=0$, then $A_\delta F=0$. Apply (2) with $A_{\delta'}F=V$. It gives $\sum_i u_i\langle b_\alpha,X_i\rangle=0$. Consequently there is a unique linear map $S_V:P\to Q^*$ with
\[
X_i\bmod Q^\perp=S_V(F_i).
\]
Here $W/Q^\perp$ is naturally $Q^*$. Existence follows row by row by the relation just proved and then by linearity in $b_\alpha$; uniqueness follows because the $F_i$ span. It is independent of the lift.

Use (2) with two single-entry perturbations. The resulting bilinear form on $P^h$ is alternating and factors through $P^h\to Q\otimes P,\ e_\alpha\otimes v\mapsto b_\alpha\otimes v$: the pairing on the second input already factors there by the definition of $S_V$, and antisymmetry gives factorization on the first input. Hence the rank of $V\mapsto S_V$ is the rank of an alternating form on $Q\otimes P$. Its radical contains every $Q_i\otimes F_i$ since $X_i\in K_i$.

By label-permutation symmetry for the generic left-kernel bundle every q of the $\beta_i$ are independent (their total span is Q, as Γ has full row rank); similarly every p of the $F_i$ are independent. The tensors $\beta_i\otimes F_i$ span at least $p+q-1$ dimensions: take q−1 distinct labels and quotient Q by their β-span. The corresponding q−1 original tensors are independent; the projection of each of p other β vectors is nonzero, and their F vectors are independent. The selection is allowed since $p\le c$ and $q\le h$, thus $p+q\le r$. This gives $\operatorname{rank}(V\mapsto S_V)\le 2\lfloor(p-1)(q-1)/2\rfloor$ by the radical and even rank of an alternating form.

Finally $S_V=0$ iff $V$ has a lift in $\bigoplus_i(K_i\cap Q^\perp)$. All right-kernel corrections are in this direct sum by the first derivative. Rank-nullity now gives the displayed claims. The inequalities do not by themselves contradict the existence of higher-rank defects. No Lean or official submission.
