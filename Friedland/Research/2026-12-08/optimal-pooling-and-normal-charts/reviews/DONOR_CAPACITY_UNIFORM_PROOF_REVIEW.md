# Independent review: exact donor-capacity elimination

2026-12-08 JST. Reviewer: separate uniform_proof research agent.

Reviewed source: /workspace/scratch/811277683bbe/extra_arm_repair/DONOR_CAPACITY.md

SHA-256: 78f7d7552ac0e744933230ff88dffe0ad8f7d791c5e366ec79ea6bf69bc14f18

**Verdict:** the closed donor-capacity formula and its application gate are correct for the stated integer domain. I found no mathematical error. This is a symbolic proof review, independent of the bounded dynamic-programming comparisons. No additional broad tests were run, and no Lean verification is claimed.

## 1. Local feasible interval and unique deficient count

The original requirements imply t>=4 and (m-1)t-H>=2; these are exactly t>=tau=max(4,ceil((H+2)/(m-1))). Conversely every count in [tau,m] has pair capacity at least two. Hence the stated total-count feasibility interval is necessary and sufficient for counts alone.

The maximum pair capacity at t is min(floor(t/2),(m-1)t-H). For every t>=tau+1, its second term is at least (m-1)+2=m+1, while the first is at most floor(m/2). Thus only the first admissible count tau can be deficient, exactly by delta. The endpoint tau=m is handled: the total count interval then forces T=D tau, and the formula uses j=0 without calling F on an empty [tau+1,m] interval.

## 2. Parity formula

For fixed total S, sum floor(t_i/2)=(S-o')/2, where o' is the number of odd entries. The three necessary lower bounds on o' in Section2 have the right parity. The maximum o therefore has parity S, lies between zero and n, and minimizes the number of odd entries.

For clarity, attainability also works at both parity types of each endpoint. If l is odd, the minimum sum with o odd entries is n*l_even-o, and the lower-bound term ensures it is <=S. If l is even, that minimum is nl+o; the maximal terms in o are each <=S-nl because u_even>=l and S-nl has parity S. The upper endpoint argument is the transpose: if u is odd, its maximum is n*u_even+o, while if u is even it is nu-o and every term in o is <=nu-S. Thus the interval endpoints for the selected parities enclose S. They have its parity, so increments of two realize S exactly. The single-value odd/even interval cases are correctly separated in the note.

This verifies F exactly, including parity and the n=0 convention, rather than assuming a balanced allocation suffices.

## 3. Activation exchange

Write S=T-D tau. With delta>0, suppose the current number c of active donors is less than j=min(D,S). There is an inactive donor because c<D, and some active donor has increment at least two because S>c. Transferring one point from it to an inactive donor leaves the losing donor strictly above tau. Its capacity decreases by at most one, while the gaining donor increases capacity by delta+(tau mod2)>=1. Thus total capacity does not decrease and the active count rises by one.

Repeating yields exactly j active donors in an optimum. Their fixed sum is Q, their bounds are [tau+1,m], and all their capacities are floor(t_i/2), giving the stated F formula. The inactive donors contribute (D-j)p0. Feasibility of the active interval follows as stated: if S<D, all j=S active increments are exactly one; if S>=D, every donor is active and T lies in [D(tau+1),Dm]. Choosing p_i equal to the resulting capacities proves the reverse attainment inequality.

## 4. Composition and limits

The equality r-t_i>=m(m-t_i)+p_i is precisely p_i<=(m-1)t_i-H. Thus the eliminated variables are exactly those of the inherited actual donor construction, with no relaxation of its p_i>=2 or disjoint-pair requirements. P_max>=W is necessary and sufficient for THESE donor inequalities after receiver choices are fixed. It is not necessary for tensor nondefectivity in general.

At (27,36,361) with G=7,D=3,v=4, the displayed arithmetic T=81,tau=27,p0=10,delta=3,j=0 gives P_max=30. The repaired receiver demand is 21. The p_i=7 example uses a feasible nonmaximal supply as stated. The all-dimensional conclusion removes every individual donor count and pair-count search; it does not prove that some remaining G,D,v works for every unresolved original format.

