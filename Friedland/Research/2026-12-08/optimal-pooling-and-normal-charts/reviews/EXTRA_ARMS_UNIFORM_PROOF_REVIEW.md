# Independent review: optimal tagged-pair demand after extra arms

2026-12-08 JST. Reviewer: separate uniform_proof research agent.

Reviewed source: /workspace/scratch/811277683bbe/extra_arm_repair/PROOF.md

SHA-256: 2eb3529bc56a5de2735d036b3382444891bd46cb4374856a3f03c31658040525

**Verdict:** the updated paper theorem, including the odd-e two-anchor pooling argument, is correct under its stated hypotheses and frozen dependencies. No mathematical gap was found. The final hash incorporates the clarification that n>=2 is the number of remaining anchors. This is not a new Lean verification, full-corpus reproof, or literature-priority judgment.

## Scope of this independent review

I read the complete new proof and the frozen TAGGED_TRIPLE_RECEIVER, OVERMARKED_SQUARE_TILES_PROOF, REPEATED_PAIR_DONORS, DONOR_COLLISION_TRANSFER, and MULTI_RECEIVER_DONOR_CRITERION proof bodies. All seven SOURCE_MANIFEST entries' hashes and byte lengths match the frozen copies. I audited the symbolic arguments and how the finite local certificates are used; I did not independently rerun every inherited finite template. The root's literal derivative controls are separate evidence.

## 1. Baseline anchor count and common opens

With n=(m-6v)/3 ordinary blocks and v anchors, the external probe count is

    2n + 3n(n-1) + 10nv + 8v(v-1) + 5v
    = 3n^2-n+10nv+8v^2-3v
    = m(m+2-2v)/3-(m+v) = E0.

The own count is 3n+7v=m+v. After filling all other sectors, the conormal is the literal direct sum of the v two-dimensional anchor conormals. Different derivative coordinates at a common own point can be chosen in the different long blocks, so the claimed sector decomposition does not lose a shared-variable restriction on the tangent domain. The factors themselves remain shared, and the finite nonzero rank polynomials coexist on one irreducible block-supported factor space.

For m>=6v, E0>=E0(6v)=8v^2-3v>=2v, so all designated tags can be assigned among the base arms. They are distinct external labels, exactly as required by the receiver interface.

## 2. Single-anchor evaluation and transversality

The local (6,7) rank facts imply that a sixth actual A-only arm is injective on the two-dimensional kernel after five arms. The tagged-base condition and this sixth-probe condition are nonempty opens on the same local factor space, including the additional tag vector and probe factors. Therefore they coexist. This is the only inherited overmarked dimension theorem needed by the updated proof, apart from the frozen sector templates.

Changing only an anchor's own first factors by an invertible matrix is an allowed independent parameter change. Its external A-only arms are unchanged as subspaces, because the entire A is present. Its conormal and its evaluation image two-plane transform contragrediently, while its tag vector transforms compatibly. Consequently the image two-planes can be chosen with distinct pairwise planes, and with zero triple intersection. These are nonempty rank opens on the same factor space. Intersecting with the independent nonempty cross-sector rank opens is legitimate; the proof does not require one fixed numerical cross witness to survive every chosen coordinate change.

## 3. Two arms for three anchors

Each pooled long pair is a single genuine product. Since the baseline has already killed all ordered cross-sector values, the pooled evaluations on the residual conormal are exactly

    L1(F1)+L2(F2),  L2(F2)+L3(F3).

The middle evaluation is the SAME actual map in both expressions. Their kernel maps into U1 intersect U2 intersect U3=0. All Li are injective, giving zero kernel and rank six on the six-dimensional source. Thus the proof preserves the shared middle long factors rather than substituting independent residual matrices.

## 4. Odd e: exact corank with one partially killed pair

After b complete three-anchor packages, let n=v-3b be the number remaining. For e=2b+1 and n>=2, one pooled arm on the first two anchors maps onto U1+U2=A*, since the two image planes are distinct. Its kernel therefore has dimension one. Projection to either anchor is injective: if one component is zero, injectivity of the other Li forces the other to be zero as well.

A designated tag pair injecting K1 kills this remaining line. Each of the n-2 untouched anchors needs one more pair. Thus the number of tags is n-1 and the exact pre-tag conormal dimension is 1+2(n-2)=2n-3. This is precisely max(0,2v-3e) before saturation, and its ceiling half is n-1. For n=1 the final single-anchor arm kills its two-dimensional conormal; for n=0 it is redundant. The even-e tail packages with one or two anchors also use no more than the available two arms. Hence every e is covered, including saturation and excess arms.

All tags belong to appropriate base anchor probes. The partially killed pair uses one actual anchor tag, so there is no assumption that separately full local maps have independent images. The joint kernel is proved to vanish directly.

## 5. Optimality and genericity

The dimension count before tags is at least max(0,2v-3e) for every actual tuple. Each tag pair supplies at most two scalar equations. The lower bound on tag count is therefore unavoidable. The construction attains that bound and, in the updated proof, attains the exact conormal dimension at the SAME actual specialization. Simultaneous rank nonvanishing then gives a nonempty open of the unrestricted factor-and-tag-vector space. Taking a nonzero coefficient of a minor polynomial in the tag vectors gives the stated open factor set with existential tag vectors.

## 6. Heterogeneous donor composition

For receiver g, the external count is r-(m+v_g)=E0_g+e_g exactly. Each donor satisfies the repeated-slope lemma because it has at least two double clusters, and the stated inequality makes its conormal zero. Total pair supply permits distinct disjoint donor pairs to be assigned to receivers. Different receiver rank conditions pull back to nonempty opens of the common long-factor space because donor first slopes do not enter their external A-only equations.

The frozen localized collision transfer was checked directly: the two divided cross differences are actual tangent-span members for nonzero deformation parameter; at zero their first supports isolate their intended receiver summands. Full rank of the appended polynomial system gives a nonzero original tangent minor at some common nonzero parameter. All three original tangent arms remain present.

The conditional criterion and critical-rank/grid consequences are valid. Its integer feasibility has not been established for every unresolved odd square format, so the original parent remains open. The numerical example is correctly labeled as an improvement for the displayed allocation, not as new-to-literature rank coverage.

