# SECTOR: genuine divided columns on one common Hamilton cycle

Let the first, middle and third vector spaces have dimensions \(a,b,c\), respectively. Give owner \(h\) distinct labels \(i\) with independent middle vectors \(y_{hi}\), spanning \(U_h\) of dimension \(M_h<b\). Write \(V_g=B/U_g\), \(P_g:B\to V_g\), \(K_g=\dim V_g\). Its full successor is \(f=h+1\) cyclically. Suppose \(d_h=M_h-K_f\ge1\), \(M_h\ge K_g\) for all \(h,g\), and \(\ell_g=c-M_g-M_{g-1}>0\). Use the literal tangent vectors at
\[
 x_{hi}=e_h+\delta(s_{hi}e_f+\theta v_{hi}),\qquad
 (x_{hi},y_{hi},z_{hi}),
\]
where \(v_{hi}\) has no \(h,f\)-component. A selection of slopes \(s_{hi}\) and velocities \(v_{hi}\) will be the same for every receiver.

Suppress \(h\), fixing an evaluation \(i\). Subtract the middle arm at \(i\) in direction \(y_j\) from the third arm at \(j\) in direction \(z_i\). For \(j\ne i\) divide by \(\delta(s_j-s_i)\). Exactly, before any limit, the resulting vector is
\[
 (e_f+\theta (v_j-v_i)/(s_j-s_i))\otimes y_j\otimes z_i.
\]
Add the diagonal column \(e_f\otimes y_i\otimes z_i\), the genuine first arm at \(i\). For \(w\in W_h=\ker(P_fY_h)\), the full part of their \(w\)-linear combination is \(e_f\otimes Y_hw\otimes z_i\). Because \(Y_hw\in U_f\), write \(Y_hw=Y_fu\) uniquely in the actual successor basis. Subtract the third arms of that successor with coefficients \(u\) and direction \(z_i\). This cancels the full part at \(\delta=0\) and does not require any independent variation of the successor's marks. Divide by \(\theta\ne0\), then take \(\delta\to0\), holding all other parameters fixed. The successor-arm error is \(O(\delta/\theta)\) and hence disappears. The result, in the original ambient space, is the single joint row
\[
 \sum_{j\ne i}w_j (v_j-v_i)/(s_j-s_i)\otimes y_j\otimes z_i.       \tag{*}
\]
The coefficient \(u\) is rational on a full-rank chart of \(Y_f\). This procedure also explains omission of the \(i\)-coordinate in SPLIT_GLOBAL §2: when \(P_fy_i\ne0\), projection away from coordinate \(i\) identifies \(W_h\) with the kernel of the full map modulo the ordinary line spanned by \(P_fy_i\). The resulting full pivots are \(K_f-1\) independent directions modulo that line. Using the diagonal column avoids the need to impose this extra open in the derivation of (*).

In the \(\delta\)-limit the ordinary first arms and all own middle and third arms remain. The uncorrected divided columns with arbitrary coefficients (including the diagonal), at \(\theta=0\), give \(e_f\otimes U_h\otimes \langle Z_h\rangle\). The fixed full-rank hypothesis \(P_fY_h\) onto makes these columns fill all incoming heads modulo \(e_f\otimes U_f\otimes C\); own heads are already supplied by own middle arms. Generically \(Z_g,Z_{g-1}\) together have rank \(M_g+M_{g-1}\), so quotienting by those heads and the own third arms leaves precisely the sum of \(V_g\otimes (C/\langle Z_g,Z_{g-1}\rangle)\). Ordinary exterior rows descend there as usual. The full-normalization kernels, head quotients and whole fixed-rank basis selections can all be expressed using minors (no independent auxiliary copies of label vectors).

## No spill at any receiver

Choose the label groups once and let \(\gamma(i)\notin\{h,f\}\) denote the destination of evaluation \(i\). In a third, inner parameter \(t\), set
\[
 s_i=\lambda_{\gamma(i)}+t u_i,\qquad v_i=t \nu_i e_{\gamma(i)}.
\]
Use distinct centers between groups, and distinct \(u_i\) inside each group. At nonzero sufficiently small \(t\) all slopes within a donor are distinct. Once the \(\delta\) and then \(\theta\) limits have been taken, let \(t\to0\). Across different groups the numerator in (*) is \(O(t)\) and the denominator tends to a nonzero constant; inside the same group the ratio is exactly the group's divided difference. Thus evaluation \(i\) retains exactly its \(W_h\)-indexed rows with support only in receiver \(\gamma(i)\), simultaneously at every evaluation. The middle complement bases of \(W_h\) are independent of \(t,\theta,\delta\). If a later local test uses a diagonal completion, adding the corresponding ordinary row changes no span. Nothing requires the limit rows for different evaluations to be linearly independent before the local rank tests.

## Realizing the receiver's free rank witness, not gluing specializations

At fixed \(g\), omit \(g,g-1\). Its exterior donors form the path \(g+1,\ldots,g-2\) with terminal successor \(g-1\). Fix \(U_g,P_g\). Suppose the current donor's basis has the desired generic onto projection \(Y:P_g|_{U_h}\) in label coordinates. For a prescribed generic \(d_h\)-plane \(W_h\) (the same argument works with \(W_h\) required to lie in the coordinate-sum-zero hyperplane), its image \(I=Y_hW_h\subset U_h\) has dimension \(d_h\), and \(\dim P_g I=\min(d_h,K_g)\) on a nonempty open of the jointly variable \(Y,W_h\). Choose \(U_f=I\oplus T\), where \(T\) is a complement of \(U_h\) in the ambient middle space. One can prescribe the images of a chosen complement basis freely by adding vectors in \(U_h\), whose image in \(V_g\) is onto. Since
\[
 \dim T=b-M_h,\qquad \min(d_h,K_g)+b-M_h\ge K_g
\]
(the latter follows from \(d_h+b-M_h=M_f\ge K_g\)), choose \(P_g(U_f)=V_g\). Now any prescribed onto projection matrix for the next basis can be realized by a basis change in \(U_f\); and \(U_f\cap U_h=I\) exactly, so the preceding donor has precisely the required kernel. Iterate along the path. The omitted full-pivot edges are checked by their own nonempty opens, not by assuming the path closes. The exterior third vectors project freely after choosing the two incoming heads for this receiver.

Therefore a nonzero receiver rank minor proved in the free projected variables of this path is a rational nonzero minor in the common actual raw variables. Indeed a nonempty open in the model intersects the additional surjectivity and rank opens used in the path realization; the sparse kernel specialization used merely to exhibit the minor need not itself lie in those opens. Use rational kernel charts that include the witness. Different receivers may choose different charts and different local witnesses; multiplying the nonzero numerators and denominators of their minors and head conditions gives a nonzero polynomial on one irreducible raw parameter family. At a common point, the assigned rows have the disjoint support established above. Their local full ranks, when independently proved, therefore imply common full rank. Choose successive small nonzero parameters in reverse nesting order \(t,\theta,\delta\), keeping a nonzero minor by continuity at each stage of the actual normalized rows. The original polynomial addition differential then has a nonzero maximal minor of degree at most \(2abc\); only that minor is needed for the bounded integer grid.

**Scope.** This completes the actual perturbation and cyclic-path bridge used by SECTOR §§1–2. It uses local rank/packing conditions as inputs; it does not independently verify SECTOR §§3–6, G52B, or any formal submission.
