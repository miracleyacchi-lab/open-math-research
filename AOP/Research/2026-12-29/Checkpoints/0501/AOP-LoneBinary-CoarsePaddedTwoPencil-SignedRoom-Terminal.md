# Exact signed-room terminal by one padded two-pencil test

Status mathematical proof candidate for independent audit. Uses accepted no-spare primal typed two-pencil banks and new analogous typed dual AOP-LoneBinary-DualCollective-TypedTwoTagBanks-ActualProof.md (audit pending). Removes arithmetic divisibility in a broad large-slack region, not perfect/near-perfect. No uniform marginal schedule. 

Notation (2,d,b,c), d→∞,d=o(b),b≤c,c/b→fixed finite ρ≥1, actual adjacent p, mixed e+κ=S, H high count, L low count, signed room R=Le−Hκ (positive lower, negative upper), |R|<D=S+c. Primal if e≫d (target e),e=O(κ), T∼δ_T d with δ_T tiny relative rank/slot gates, proves exact full expected rank when
 |R| ≥ H e/T.
Dual if κ≫d (target κ),κ=O(e), analogous T, proves when
 |R| ≥ L κ/T.
All quantities literal, can use one side alone. No claim outside room condition. In particular e^2/d or κ²/d small vs b gives large-slack ranks even ultraslow, but room0 not handled.

## 1. Physical padded partition

Unified notation: A bank proof has T types each N0 cells (primal N0=κ, target K=e; dual N0=e,target K=κ), chosen source-type groups G (primal selected H'=T G, dual selected L'=T G). Total Ncells=T N0, J=floor(Ncells/K)≥1 eventually since T→∞ and K=O(N0). Let w=Ncells−J K,0≤w<K. Partition ALL actual cells into J disjoint FULL groups K, remainder w. If w=0 exact existing. If w>0 choose one full group as DONOR and partition its cells into prefix K−w and tail w (any exact actual subsets). Test all J full groups and an additional PADDED group consisting of ALL remainder w + donor prefix K−w. Each literal test target exactly K cells. Split each group's parts into classes assigned to physical slots; each class cells all within one slot, across types use fixed type-specific rows per slot. Use disjoint small proportional pools M_i=Θ(d) physical slots for donor prefix, donor tail, remainder, and all other full groups (four pools, omit empties); choose sum M≤tiny fixed fraction d as accepted actual rank gates. Within each part or group distribute each type's actual cells across that pool nearly evenly (rotate remainder slots separately for each type across repeated groups; thus total per type per slot ≤ceil(N0/M_i)+O(1)). Cells assigned same part/group+slot form one class, with whichever type row counts. Each test uses at most one class per slot: donor prefix/tail distinct pools; padded prefix/remainder distinct pools; other full groups regular pool. Donor prefix exact fixed classes reused in padded test; associated common matrix pair, tag forms, type selectors unchanged (accepted weighted class reuse). Remainder classes disjoint from all full groups. 

Every type's dedicated B column pool length max per-slot cell count ≤O(N0/d+1) (balance); type pools distinct, total C=O(T N0/d+T) small b fraction by δ_T tiny (N0=O(b), d=o(b)). Bank classes largest per-type row count n≤O(K/d+1) (worst group all one type). Chosen source subset G∼ηρ K/T (as primal H', dual L' actual high/low count relation K→∞); K/T→∞ and T/d tiny relative η ensures G≥10 n, accepted strengthened two-pencil. Number tests 2(J+1)=O(T N0/K+1)=o(b) since K≫d. Actual tested counterpart owner labels o(db), selected source subset η fraction small; all bank/extra label budgets O(T N0+d C) small. Exactly accepted primal typed/no-spare geometry or typed dual §3; original labels outside selected owners. Class overlap only donor prefix reuse, no new conormal rows/directions, rank-open overlap dimension proof same. All actual classes and slots distinct except literal donor reuse, no approximation.

## 2. Cone dimension with explicit remainder error

For rank threshold integer 0≤r<K, each class/type actual X,X' two-pencil gives dim≤G avg ranks. The J FULL groups partition their cells; each has class ranks sums≤r in both true test variants, hence disjoint total contribution dim≤G J r. The REMAINDER classes appear all in padded test; ranks sums for them alone≤r since class ranks nonnegative/additive in same actual selected slots. By same two-pencil lemma dimension≤G r (also ambient ≤G w). Thus all selected source component coordinate cone dim≤G [Jr+min(w,r)] for any finite rank strata, independent disjoint full/rem coordinate blocks. Donor rows already counted only once. This is a genuine bound from simultaneous tests, no uniform weighting.

Rearrange using Ncells=J K+w:
 G [Jr+min(w,r)] = (TG) N0 r/K + G ε_r,
 ε_r=min(w,r)−wr/K.
For 0≤w<K,0≤r<K, 0≤ε_r≤min(r,K−r): if r≤w, ε=r(1−w/K)≤r(1−r/K)≤both r,K−r; if r≥w, ε=w(1−r/K)≤r and ≤K−r. Exact. Projective rank chart semicontinuity lifts this intrinsic dimension bound for every selected source subset (real source component count M'=TG). Algebraic Shearer gives full source image dim≤M_full N0 r/K+(M_full/T) ε_r, where M_full=H primal or L dual. No extra error from subset floors, because multiply exact M_full/M'. 

## 3. True derivative absorbs error exactly

Primal: global rank-defective residual transfer, u,v>0; generic actual kernel projects nonzero to each high? For rank bound need generic dual coker projection nonzero to each low (true by symmetry of actual low labels); actual f B x=0 yields combined eval ranks r<e each low, all equal generically by symmetry. Actual kernel-image dimension lower u+L r. Upper from §2 Hκ r/e + (H/T) ε_r. If R≥0, difference before ε is u+R r/e. Room R≥H e/T gives R r/e≥H r/T≥(H/T)ε. Still u>0 strict. If R≤0, difference before ε = v+(−R)(1−r/e); room −R≥H e/T gives ≥v+(H/T)(e−r), absorbs. Thus defect impossible both signs. 

Dual: actual primal kernel projection nonzero each high by symmetry; generic dual image ranks r<κ each high, all equal. Actual derivative lower v+H r, upper L e r/κ+(L/T) ε. If R≤0, difference before ε is v+(−R) r/κ, room −R≥Lκ/T absorbs. If R≥0, difference=u+R(1−r/κ), room R≥Lκ/T absorbs. Exact strict u/v>0. Both cases actual maximal rank residual, true original Schur transfer. All signs individual; no need uniform averaged exact schedule.

This theorem adds nondivisible ultraslow ranks with sufficiently large literal signed room (not merely asymptotic likely room). For perfect/near-perfect room still genuine gap. No Lean or universal proof.