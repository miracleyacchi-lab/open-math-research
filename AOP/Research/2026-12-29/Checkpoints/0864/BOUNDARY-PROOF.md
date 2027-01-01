# Square negative boundary Δ=a−1: residual source reservoirs filled by true mark-specific B/D corrections

Status: proposed mathematical LOWER-rank result plus eventual all-rank combination with independently proposed upper projection supplement. Independent audit required. No Lean claim. This treats source missing row completely empty (cannot simply extend prior lower proof's m annihilator-basis argument). The new normal map has a p-dimensional kernel and we give its remaining genuine missing-row reservoir lifts. No finite-a extrapolation.

## 1. Scope

Let a≥3,p=a−1≥2, Δ=p (boundary offset), b=2 or b≥4, and
\[
 c=p(b+2a-3)-p,\quad K=p(2a-3)=2p^2-p,\quad
 r_0=apb,\quad r=r_0-p,\quad S=a(b+2a-3)-p,\quad N=a^2bc.
\]
Then the actual affine tangent dimension at rank r is full column \(rS\) (hence also lower ranks). Room \(N-rS=p[a(2a-3)-p]>0\). This is true lower when \(ab>(p-1)[a(2a-3)-p]\). The upper projection supplement treats this target shift with m=p−1, using old negative-m lower at m≤p−1 (including m=1). Together with it, for 
\(b\ge 2(p-1)[a(2a-3)-(p-1)]+3\) and the strict true critical gate, all ranks expected. For a=3 see Section 8 minor correction to prior upper construction. We do not claim every rank at all b or r true lower outside gate. b=3 does not meet the old CP0250 boundary range for this particular deletion count and is not claimed by this lower theorem.

## 2. Central configuration with completely empty source missing row

Use actual D and A dimension a, B rows b, C=U⊕H with U basis f_i,r, r=1,…,p and H dimension K−p. Source cell0 deletes **all p** marks at one row i0; every other cell-row has p marks. So P^0_i0=0, and the omitted U labels are f_{*,t}=f_{i0,t}, t=1,…,p. C graph source normal \(w^0_{i,r}=f_{i,r}+h^0_{i,r}\); non-source normal \(w^e_{i,r}=f_{i,r}+\sum_t\gamma^e_{i,r,t} f_{*,t}+h^e_{i,r}\); non-source missing row marks \(f_{*,t}+h^e_{*,t}\). All actual shared H.

Impose the usual generic outsider independent A frame conditions on full row hyperplanes. The actual rowwise core quotient is H per row in full cells, and in source normal rows \(C/W_C^0\simeq H\oplus \mathrm{span}(f_{*,t})\) dim K. Missing row of source has the main \(A\otimes(C/W_C^0)\) block, and one reservoir \( (A/\langle a^0_{i,r}\rangle)\otimes\langle w^0_{i,r}\rangle\) of dimension p for EACH normal source mark, since source has no own points in that row. This follows directly from the true A/B/C replacements and independent own C graph labels as in previous negative lower. Actual exterior D columns p² at normal rows, p² at source missing row, p²−p at other missing rows, independent modulo respective core on a nonempty open. Same witnesses: H dim K−p=2p(p−1)≥p² for p≥2, so choose p² independent physical H differences at one normal target row, missing-label H marks zero for that witness; at source missing row choose p² incoming projected C vectors with independent H parts (their required f_* coords intact), at a non-source missing row choose p²−p independent H differences relative its own graph. The missing source exterior has no outer/normal reservoir label (every incoming mark at row i0 uses only i0 labels +H). Separate rank witnesses meet generically.

Central kernel consists only of ordinary same-row partner relations, as before: in each present point its A/B tangent intersects same-cell row span in own p-dimensional A-hyperplane because other full-row outsider, and source absent row adds no same-cell row-span intersection. C graph marks independent, exterior independence, remove own radial. Thus
\[
 \ell=ap(p-1)b-p(p-1)
\]
kernel dimension (\(p(p-1)\) deleted in empty source row), exact central rank rS−ℓ. After exterior normal non-source receiver quotient dimension \(F_{\dim}=2p(p-1)-p²=p²-2p\), source adds p further f_* coordinates. Source normal row reservoirs at missing row are as above, dim p per mark.

## 3. Outer motions and first-order source reservoir, non-source B displacement corrections

Choose b0=2 local boundary rows incl i0; outer complementary b−2≥2 when b≥4, any derangement σ of them. Boundary endpoint via Section 7. Choose common independent A covectors \(\mu,n',n\), normals on outer normal rows
\(\pi_i^c=n+t_i n'+\beta_c\mu\) with β distinct across cells, t_i distinct across outer rows. Here **no missing-plane annihilator restriction**; source missing plane zero. Outer p marks independent frame in that hyperplane with \(\mu\ne0\) values and distinct normalized n′/μ per mark, giving usual row outsiders and κ below. Additional outsider inequalities involving local full-row hyperplanes generic as before.

In each actual donor c assign its p marks bijectively onto the p other D receivers, rate \(1/(\beta_c-\beta_e)\) into assigned receiver e. In non-source cells require that at least two donor cells assign DIFFERENT mark indices to source receiver0 (possible p≥2). Mark λ^c_{r,e} denote its actual D rate (zero when not assigned). All outer B paths are
\[
 B^c_{i,r}(\tau)=e_i+\tau\beta_c e_j+\tau\delta^c_{i,r}e_{i0},\qquad j=\sigma(i),
\]
source δ^0 pairwise distinct within row; other cell δ freely chosen mark-specific (new). A,C outer fixed. Local boundary A,B,C,D paths prescribed derivative ZERO at τ=0 (all factors), later interpolate to arbitrary full-rank endpoint; needed for one correction computation.

The actual same-row partner relation r→s is the earlier A replacement by a_s at donor point r minus C replacement by w^c_{i,r} at donor same-row point s, true analytic columns. At τ=0 zero. Its first derivative D term to normal row i in receiver e canceled by true D replacement of donor r plus actual C replacements at receiver e row i. Here
\[
 \theta_e=\pi_i^e(a_s^c)/\pi_i^e(a_r^c)=\mu(a_s^c)/\mu(a_r^c),\quad
 u=a_s^c-\theta_e a_r^c,\ \kappa=\pi_j^e(u)=(t_j-t_i)n'(u)\ne0
\]
independent of receiver. Normal degree-two corrected coefficient X_{c,r,e}: +κ into receiver assigned mark r, −κ into receiver assigned s. Hence for each c,r partner relation space maps isomorphically to outgoing sum-zero coordinate tuples (D).
 
For source0 normal mark r, first derivative also gives \((\delta_r^0-\delta_s^0)a_s^0\otimes e_{i0}\otimes w^0_{i,r}\) in its reservoir. Partners project to p−1 independent directions modulo its own A line, forming exactly the source row hyperplane \(P_i^0/\langle a_r^0\rangle\) in that p-dimensional reservoir, because all p marks basis and δ differences nonzero. Thus ALL p(p−1) source relation directions per outer row lift at first order, independent and pure in their reservoir labels. Residual source reservoir per mark r is now precisely \(A/P_i^0\) one dimension, represented by scalar \(\pi_i^0\) on its A vector against its own C label. No source partner coefficient left for second order; set X_{0,r,e}=0. The remaining m-dimensional style (B) constraints from previous lower proof are NOT applicable (here p−1 all lifted, remaining p residual rows to be supplied by non-source relations).

For non-source c, same mark-specific B displacement gives first derivative in OWN cell c, row i0, C direction w^c_{i,r}. This term lies completely in its core since full-row hyperplane P^c_i0 and own C label; correct explicitly as follows. By outsider condition decompose
\[
 a_s^c=\theta_B a_r^c+\sum_v \eta_v a^c_{i0,v},\quad
 \theta_B=\pi_{i0}^c(a_s^c)/\pi_{i0}^c(a_r^c).
\]
Subtract τ(δ_r−δ_s) times θ_B B-replacement at donor r into FIXED e_i0 plus the indicated actual C-replacements of direction w^c_{i,r} at the local missing-row marks of its own cell c. Together with original first-order D corrections this kills entire first derivative exactly. Their order-two outer normal projection unchanged: new corrections have B support local (e_i0 fixed or local B path); terms involving extra δ from original D corrections go only to i0, not normal j; D-motion-at-original-row terms killed by old exterior/own C as before. Thus the same normal map X applies. Boundary C replacements may use an outer C direction, allowed in global tangent; their own local B support prevents any outer projection. Their **first derivatives vanish identically** because all local point factor derivatives zero and replacement C direction fixed. In particular they contribute no source0 second-order missing-row component. The new donor B replacement into e_i0 has first derivative only via donor's D motion (A,C fixed). This will supply the extra reservoir coefficient below.

## 4. Normal map residual p-kernel, exact common H construction

Fix input i, target j distinct outer rows, choose actual H_ext dimension p² from independent physical H differences at target, γ there zero, all missing-label H marks zero **only at witness**. Non-source normal F=H/H_ext dimension p²−2p; source F⊕p f_* coordinates. These H choices are realizable even p=2 F=0. At input choose actual source H baseline zero projected to F and z_{c,r} images of basis vectors of \(K^{p\times p}\) under a quotient onto F. Construct its kernel L of dim 2p below. As earlier square proof, normal receiver F output is sum of X_{c,r,e}(z_{c,r}−z_{e,r}) with z0=0, actual same H differences. Introduce Z_e invertible receiver difference-coordinate arrays as before; for e>0 \(X_{0,r,e}=-\sum_{c=1}^p Z_{r,e,c}\), and for e=0 \(Z_{r,0,c}=X_{c,r,0}\) c>0. Vanishing F components equivalent to Z_e∈L. Here X0=0 because all source relation directions were lifted at first order.

For each mark r choose vectors w_r,z_r in \(K^p\) with each coordinate nonzero, \(\sum w_r=W_r\ne0\), \(\sum z_r=0\), e.g. w all ones, z all ones except last −(p−1). They are independent. (z_r here kernel coefficient vector, distinct from projected actual differences z_{c,r}.) Let L direct sum over r of their 2-dimensional slices. Then
\[
 Z_{r,e,c}=w_{r,c}A_{r,e}+z_{r,c}B_{r,e}
\]
unique. For e>0 X0=0 forces A_{r,e}=0. Donor sum constraints for c>0 give
\[
 w_{r,c}A_{r,0}+z_{r,c}(B_{r,\rm tot}-B_{r,c})=0,
\quad B_{r,c}=B_{r,\rm tot}+(w_{r,c}/z_{r,c})A_{r,0}.
\]
Choose p γ source f_* evaluations, t=r supported on mark slice r, with \(\sum_c\gamma^c_{i,r,r} z_{r,c}=0\), \(\sum_c\gamma^c_{i,r,r}w_{r,c}\ne0\) (w,z independent; all γ freely chosen at input), and zero other missing-label coordinates for that slice. Thus vanishing source f_* projections forces A_{r,0}=0. Then \(B_{r,c}=T_r:=B_{r,\rm tot}\) for c>0 and \(B_{r,0}=(1-p)T_r\). Consequently each r has exactly one kernel parameter, with
\[
 X_{c,r,0}=Z_{r,0,c}=(1-p)z_{r,c}T_r\quad(c>0).
\]
Elsewhere \(X_{c,r,e}=Z_{r,e,c}=z_{r,c}T_r\) for c>0,e>0,c≠e. No source donor. This satisfies donor sums, all normal components zero, so exact p-dimensional kernel. Domain non-source relation count \(p^2(p-1)\), normal quotient dimension \((p+1)(p²-2p)+p=p^3-p²-p\), difference p. Thus this normal map is surjective with exactly the p parameter deficit; extra missing-row reservoir directions below distinguish that kernel.

This witness uses exactly shared physical H difference marks and common projection kernel L. There are no copied H spaces. Obtaining full combined normal+reservoir rank can use this witness even if normal kernel not equal this diagonal decomposition at a different generic parameter; we prove one nonzero minor, then intersect with all actual outside/frame/central rank opens.

## 5. True order-two residual reservoir coefficient and lifting all p normal kernel directions

Compute the remaining source0 missing-row reservoir scalar for outer donor c>0 relation r→s after ALL first-order corrections of Section 3. At that boundary row project A to \(A/P_i^0\) via π_i^0 against the C-label \(w^0_{i,r}\). The original donor graph \(w^c_{i,r}\) has coefficient exactly one in that reservoir label when expanded by source C graph coordinates; all other components belong main H/f_* and are ignored here. No other reservoir label appears. The already chosen first-order source reservoir directions precisely its hyperplane part, thus quotient is this one scalar.

Write λ_r=λ^c_{r,0}, λ_s=λ^c_{s,0}, δ_r=δ^c_{i,r}, δ_s same. In the degree-two source0 missing-row coefficient:
- original relation contributes \((\lambda_r\delta_r-\lambda_s\delta_s)a_s^c\);
- its first-order D correction using actual donor r D-replacement into E0, multiplier \((\lambda_r-\lambda_s)\theta_0\), contributes the subtracted \(-(\lambda_r-\lambda_s)\delta_r\theta_0 a_r^c\); receiver0 normal C-replacement corrections contain A vectors in P_i^0, so even their mark-specific B displacement into missing row projects zero under π_i^0;
- its OWN-cell boundary B correction from Section 3 contributes \(-(\delta_r-\delta_s)\theta_B\lambda_r a_r^c\) from donor r B replacement's actual D first derivative; LOCAL C-replacement corrections have first derivative zero by the chosen local-factor paths, so give ZERO source0 missing-row term.

There are no other terms at degree two in this row (original relation D×B only, all corrections subtracted times τ). Applying π_i^0 and \(\theta_0\pi_i^0(a_r^c)=\pi_i^0(a_s^c)\) yields exactly
\[
 (\delta_r-\delta_s)\big[\lambda_s\pi_i^0(a_s^c)-\lambda_r\theta_B\pi_i^0(a_r^c)\big]. \tag{R}
\]
This is a true physical correction into the remaining reservoir, not merely the old normal transfer \(\kappa\) extended by a new cell. In particular for r NOT assigned source0 in donor c, only partner s assigned source0 contributes; then λ_r=0, λ_s≠0, and (R) is the single nonzero factor \((δ_r−δ_s)\lambda_s\pi_i^0(a_s^c)\) multiplying α_{c,r,s}. For those fixed donor c,r, old X_{c,r,0} coefficient equals −κ α_{c,r,s}; all other partners cannot contribute in (R) because their source0 D rates both zero. This crucial observation bypasses dependence on θ_B for these marks.

For every mark r, choose some non-source donor c whose assignment to source0 uses s≠r (possible by at least two different source0 assignments). On normal kernel T_r, above \(X_{c,r,0}=(1-p)z_{r,c}T_r\) with all z entries nonzero, hence selected α_{c,r,s} nonzero scalar multiple of T_r. Choose that donor's δ_r−δ_s nonzero, set other donors' δ zero for this one coefficient witness, and all remaining terms for same donor, r vanish by the preceding calculation. Therefore its remaining source reservoir scalar is nonzero multiple of T_r. No other T_{r′} can enter reservoir label w_i,r because original relation and all corrections use the same C donor mark w^c_{i,r}, with source graph coordinate precisely that label; no other normal label results. Thus on the full p-dimensional normal kernel the residual reservoir map is diagonal in T_r with scalar coefficients (linear polynomials in actual δ rates); each nonzero polynomial just witnessed. Each δ parameter may affect other mark labels (other diagonal entries) but no off-diagonal coupling on this kernel. Their finite product nonzero, so choose a single δ tuple making all p diagonal entries nonzero. The old normal isomorphism-to-kernel calculation independent of δ because all its corrections/extra B components supported missing row. It follows the entire normal PLUS remaining-reservoir projection map on non-source corrected order-two relations is injective, exactly p complementary directions repaired. All A/δ/H rank conditions joint by polynomial openness on the same graph parameter space, including local derivative-zero endpoints and usual source first-order reservoir choices. 

Because σ bijective, outer pair input rows target disjoint normal rows; extra residual reservoir labels retain ORIGINAL source input row i,r, also disjoint among outer inputs. Thus all corrected non-source order-two images independent when projected first to outer normal rows (forces coefficients into their normal kernel for each i), then to remaining outer reservoir scalars (kills each of those kernels). First-order source reservoir images already independent in their other p−1 directions per label; all local quotient lifts project zero onto both outer normal and all outer reservoir labels by literal local support. No need to control other boundary components of the order-two lifts.

## 6. Count and joint lifting with actual local boundary points

Each outer row has \(a p(p-1)\) relations split into p(p−1) source first-order and \(p²(p−1)\) non-source second-order, injective as above. The exact local quotient injection into global central quotient is same graph-label proof as sibling: no outer f labels in local C vectors; all main H/f* quotient row maps and actual exterior lists same on boundary; reservoir labels outer i,r have zero coordinates of any local vector. This remains true when source missing row empty (its reservoir basis simply A/line per normal source label, no local source points there). Local graph and old central rank counts unchanged except missing row empty, already used. 

Given an independent local tangent endpoint at actual local lower rank \(r_B=ap b0-p\), choose generic joint center and pick its arbitrary local full-rank tuple. Interpolate each factor by \(x(\tau)=x_0+\tau^2(x_1-x_0)\) with B,C inside their literal local subspaces. This guarantees every local point first derivative zero, required in the correction above, while local endpoint full at τ=1. Valuation elimination yields independent local central quotient lifts of arbitrary order, supported local. The actual local C replacement corrections for outer non-source relations may use outer C direction, but local factors derivative zero guarantees their first derivative zero and all such corrections have local B so do not disturb any normal projection. The global source first-order and corrected non-source second-order lifts kill all outer row normal/remaining reservoirs jointly, then local lifts independent; order arbitrary in local valuation doesn't mix these support projections. Count exact local kernel \(ap(p-1)b0-p(p-1)\) plus \((b-b0)ap(p-1)\) outer relations, exactly ℓ. Add independent central pivots to obtain \(rS\) actual tangent column limits, hence true generic lower independent. 

## 7. Local endpoint and b scope

Take b0=2. CP0250 immutable exact near-boundary fixed-rank coverage of the original four-factor format applies to N_B=2a²,L_B=2a−1,r_B=2ap−p. Indeed \(h_B=N_B-L_B-r_B=p+1=a\), which satisfies 1≤h_B≤L_B−2=2a−3 for a≥3, L_B≥5. Positive room gives full columns. Thus b=2 directly independent at r, and every b≥4 by outer derangement size b−2≥2; no parity condition because any derangement of that many labels works, not necessarily pairs; pairwise i/j determinant witnesses intersect on common source normal pencil and actual H parameters as before. b=3 excluded because CP0250 h=a+Δ=2a−1 exceeds L_B−2=2a−2; no finite-a conclusion extrapolated there. This does not affect stated eventual true-critical gate.

## 8. a=3 upper projection minor scope correction

The improved negative upper projection proof with m=Δ−1≤p−1 already applies for a≥4. At a=3,p=2 target Δ=p=2 and previous lower m=1, all original projection arguments hold with the following simple correction in its selected partner test (and hence we include a=3): when desired receiving e≠0 and only two non-source cells exist, choose other non-source donor c distinct, and e2=source0, instead of requiring both e and e2 non-source. Its D receiver partner directions are still two distinct other cells. Set β'_e2=β'_c to kill boundary e2 contribution, and impose this donor label's γ missing coefficient zero to make T X lie in the H-part even though e2=0. The earlier hidden-component proof explicitly allows that gamma requirement whenever the source appears, and source f* test still independent after omitting one coordinate because its common kernel array row sums zero and no single-coordinate-supported nonzero vector. If desired target e=source0, both non-source cells are available as donor c and second receiver e2. All other local rank, normal lower kernel, H_ext space strict dim>U_*, fixed-v transport and projection corrections remain valid at p=2,m=1. Thus the same eventual b≥2D_m+3 upper holds.

This completes the claimed lower at boundary shift Δ=p, and, with the sibling hidden-component projection upper (including above scope correction), all ranks in that eventual true-critical family. Still no global negative offset beyond p, no b=3 lower here, no new Lean claim. 

