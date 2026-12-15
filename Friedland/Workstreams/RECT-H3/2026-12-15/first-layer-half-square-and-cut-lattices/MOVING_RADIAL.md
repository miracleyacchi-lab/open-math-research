# Moving-subspace radial correction without a support or Hessian hypothesis

**M.** Let $Z\subset W$ be any equivariant moving subspace on a smooth generic parameter family dominating the pair configurations. Work on a constant-rank open and at a point of submersion to the pair configurations. In particular this applies to any construction by constant-rank linear algebra on the generic defect bundle. Define $Z_i=Z\cap K_i$, $B_i(Z)=Z^\perp\cap K_i^\perp\subset W^*$, where the second perpendicular is the projected pair tangent. Let $I$ be selected labels. In any ambient relation
$$
 \sum_{i\in I,\alpha}G_{i,\alpha}\otimes X_{i,\alpha}
   =\sum_{l=1}^r G'_l\otimes R_l ,
$$
with $G_{i,\alpha}\in Z_i$ and $X_{i,\alpha}$ tangent lifts of elements of $B_i(Z)$, one has
$$
 G'_l\in Z\quad\text{for all }l,\qquad G'_j\in Z_j\quad\text{for } j\notin I.
$$
No hypothesis on the rank of a third-factor flattening is needed.

First, the right-hand coefficients lie in $Z$ by radial independence. Vary one outside pair $j$ arbitrarily while keeping every other pair fixed, lifting the variation to the parameter family. The differential of the moving subspace is a linear map
$$
 \dot Z:Z\longrightarrow (\mathbb C^a\otimes\mathbb C^b)^*/Z.
$$
Its value at a form is the derivative of any local extension in the subspace, modulo $Z$. It pairs unambiguously with all the displayed second factors, since they annihilate $Z$. Evaluate this differential on the tensor identity at the original point; the relation itself need not extend. Each left term gives zero: extend $G_{i,\alpha}$ within $Z_i$ using constant rank, so that its extension kills the *fixed* tangent representative $X_{i,\alpha}$ throughout. On the right extend $G'_l$ in $Z$; it kills its moving radial so the contribution equals $-G'_l(\dot R_l)$. Only label $j$ moves. Thus $G'_j(\dot R_j)=0$ for every projective pair velocity, and its radial value already vanishes. This proves the assertion.

## Enhanced plane test

In $a\ge5,\ b\ge300a,\ 1\le d=E-L\le L-3$, write $H_Z=E-\dim Z$, $s_Z=\dim Z_i$, $w_Z=\dim Z-s_Z$, $m_Z=L-w_Z$. The plane compression proof, using this correction instead of the former support-restricted correction, proves
$$
 \min(am_Z-H_Z,7)s_Z\le H_Zw_Z. \tag{P+}
$$
Indeed all selected subplanes now lie in the $m_Z$-dimensional $B_i(Z)$ and their projected span is at most $H_Z$. The choice $M_0=\min(am_Z,H_Z+7)$ still gives dimensions at most $b-a$; when $Z=0$ or $s_Z=0$ the inequality is immediate. The selected independence and all outside incidence arguments are unchanged.

For $Z=P$ this works even for $p=c$, with $m_Z=m+j$ and $H_Z=E-p$. If $p<c$, or if $p=c$ and $s\ge2$, one may instead take $Z=(\sum J_i)^\perp$. The first case has $H=E-p$ by the contact lift. In the second, the shadow improvement in CONTACT_REFINEMENTS.md gives $\sum B_i=\sum J_i$, so $B_i(Z)=B_i$: one inclusion uses $Z\supseteq P$ and the reverse uses $B_i\subset\sum J_i$. Hence in both cases
$$
 \min(a(m+j)-H,7)(E-H-w)\le Hw .
$$
In this band $p=c$ automatically forces $s\ge c-L>1$. This is a necessary rank inequality, not a full exclusion.
