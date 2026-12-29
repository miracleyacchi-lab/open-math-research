# Actual lower tangent rank on rational-aspect rays, with full critical floors for adjacent and near-adjacent degrees
30 December 2026 JST. New theorem using true first-order grid relations. Combined with unconditional second-order ceiling theorem yields all expected ranks for every sufficiently large adjacent-aspect width (a,b,c)=(2C+1,Ct,(C+1)t), C≥3. Also new true floor for h=2 (all C≥2) and h=3,C=2. General result is a lower baseline only; no general central/superabundant conclusion.

## 1. Setup and actual receiver tangent independence

Fix integers R≥C≥2,a=R+C, t≥1 (integer). Let K=RC−n where 1≤n≤C. In a C×R receiver grid, retain n actual matching labels at cells (p,p), p=1,...,n (distinct B and C coordinates). A vectors x_i generic, in particular any two independent. Treat remaining K cells as fictitious labels with independent generic A vectors used only for cross analysis. The actual receiver tangent span is independent: at each matching cell its A arms span all a; every other cell receives at most two radial A vectors from the two possible extant matching row/col marks, independent if both. Equivalently actual tangent generators of each mark have a independent A columns, C−1 B columns and R−1 C columns outside its own position; no linear dependence at any cell. Rank is exactly n(a+C+R−2)=n(2a−2). Receiver actual codim ν=aRC−n(2a−2). (This also agrees with regular-grid deletion count.)

Add t−1 complete C×R donor blocks, all RC marks per block with freely generic A labels, independent across blocks. Generic donor diagonal full by ordinary A arms. Any pair of distinct donor blocks cross full since row R and col C A labels are disjoint parameter sets, whose generic union spans A. Augmented receiver+donor cross also full by same fact; deleting K fictitious labels removes exactly K independent directions at each fixed opposite donor coordinate. Cross B-side quotient per donor col q dimension K, with fictitious basis projected x_l⊗y_l from augmented receiver; cross C-side quotient per donor B row p dimension K, fictitious basis x_l⊗z_l. All per-coordinate augmented-rank opens are nonempty with fixed generic receiver A labels and unrestricted donor A variables.

## 2. Actual simultaneous first-order channels at FULL COLUMN rank

On every donor mark i=(p_i,q_i) simultaneously perturb actual B,C factors into receiver by y_i'=e_{p_i}+η w_i^B,z_i'=e_{q_i}+η w_i^C. The exact row relation A-arm at u in direction x_v minus C-arm at v in direction z_u' for same-row u,v, divided by η, has limit x_v⊗(w_u^B−w_v^B)⊗e_{q_u}. Similarly same-col ordered relation has C-side limit x_v⊗e_{p_u}⊗(w_u^C−w_v^C). These are exactly actual tangent combinations for every η≠0, not independent invented rows. All original tangent columns persist at η→0; donor-donor crosses unaffected in limit.

For fixed donor col q, exactly Bcap=C(R−1) distinct neighboring labels v outside q give these B-side vectors (each v joins unique u in its row at q). Our K=RC−n≥RC−C=Bcap, so select Bcap distinct fictitious filler basis directions in its K-dimensional quotient. On one actual witness fix receiver labels and donor col-q A vectors making augmented cross full. For each distinct neighbor v assign its A vector x_v equal to corresponding fictitious x_l, set all w_u^B for u in q zero, and assign w_v^B=−y_l. Then actual quotient vectors equal that chosen independent subset. Because all chosen v outside q, no alteration of fixed col's augmented cross rank. Thus quotient rank exactly Bcap (full COLUMN rank) is a nonempty open on entire common actual coefficient space; it is NOT a claim that whole K quotient fills when K>Bcap.

At each donor row p, analogous Ccap=R(C−1) distinct neighbors, Ccap≤Bcap≤K; assign them distinct filler x_l,z_l as above to obtain full column rank Ccap, common actual rank-open. All other rank opens for baseline diagonals, augmented crosses, inter-donor crosses, and every cross-coordinate rank intersect on same irreducible product of donor A and independent shared w_B,w_C coordinates. Do not require incompatible witness assignments simultaneously: each is an actual nonempty open on same space, hence finite intersection.

The normalized true relation vectors at η=0 add independent quotient rank Bcap in each of R cross B-side coordinates and Ccap in each of C cross C-side coordinates per donor. Distinct limit blocks direct sum. Therefore limiting span codim at most
  ν + (t−1)[ R(K−Bcap) + C(K−Ccap)].
A minor of this dimension in the true column list has nonzero limit, hence nonzero at sufficiently small η≠0, with every column from ordinary true tangent span. No second-order core repair is required for this lower-rank result.

## 3. Exact parameter slack equality

Total actual marks r=RCt−K, full shape (a,Ct,Rt). Ambient N=aRCt², each mark expected tangent dim a+Ct+Rt−2=a t+a−2. Since R Bcap+C Ccap=RC(a−2), the codim bound is
  ν+(t−1)[aK−RC(a−2)]
  = [aRC−n(2a−2)]+(t−1)[aK−RC(a−2)].
Using n=RC−K this is exactly
  N−r(a t+a−2)
  = [aK−RC(a−2)] t+K(a−2).
The opposite rank bound always holds by parameter count. Thus generic tangent rank exactly r(a t+a−2), INDEPENDENT. Since K≥Bcap≥D∞=RC(a−2)/a, the slack is nonnegative. This proves every r=RC(t−1)+n, 1≤n≤C, and all smaller ranks by deleting marks from one independent tuple. Square R=C included; no floor overcount. The proof needs no equality circuit or receiver full seed; actual receiver independence at small matching is explicit.

## 4. When this is exact critical floor, and all-rank adjacent consequence

For a=R+C, shape (a,Ct,Rt), exact expected ratio
  abc/(a+b+c−2)=RCt−D(t), D(t)=RC(a−2)t/(a t+a−2),
strict increasing toward D∞=RC(a−2)/a. For integer RCt, true floor rcrit=RCt−ceil(D(t)). Eventual correction K_floor=ceil(D∞). For R>C put h=R−C≥1. Since
  Bcap−D∞ = C(R−C)/(R+C)=Ch/(2C+h)>0,
K_floor=Bcap holds exactly when Ch/(2C+h)<1, equivalently h(C−1)<2C. Equality 1 does NOT qualify (then K_floor=Bcap−1). Thus h=1 and h=2 qualify for every C≥2; h=3 qualifies only C=2; other h not asserted. For true floor at finite t need D(t)>Bcap−1, eventually true under strict condition, equivalent
  t > (Bcap−1)(a−2)/(a(D∞−Bcap+1)).
For square R=C, D∞=Bcap integer, same threshold works for eventual floor; paired-strip note gives all lattice residues square.

For adjacent R=C+1,C≥3: exact K_floor=Bcap, K∞ (ceiling correction)=Bcap−1=R(C−1). The unconditional boundary second-order theorem in AOP-2-General-Grid-Double-Tilt-Unconditional-Receiver-Core.md gives actual full tangent at RCt−(Bcap−1) for every sufficiently large integer t. Our independent lower rank RCt−Bcap is the exact dimensional floor at sufficiently large t. Hence both critical ranks expected; all smaller ranks independent by deleting labels, all larger full by appending, so EVERY secant dimension expected for this whole infinite family. No defective exception asserted or hidden: a=2C+1≥7, b=Ct,c=(C+1)t eventually balanced and distinct.

For h=2 (and C=2,h=3), only floor proved here, ceiling remains genuinely open in this route; mixed orientation repair required. For arbitrary wider aspect h beyond inequality, this gives a rigorously independent lower baseline but not full critical floor. No extension to arbitrary lattice residues when gcd(R,C)>1 claimed for nonsquare rays. No archive dependencies, no Lean verification or literature priority claim.
