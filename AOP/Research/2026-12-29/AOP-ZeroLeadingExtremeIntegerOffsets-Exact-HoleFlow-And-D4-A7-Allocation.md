# Extreme zero-leading star-hole allocation: exact integral flow and literal D=4 for a7,t2,A5,s'=2

30 December 2026. Sharper **arithmetic allocation** consumption of already root-PASS actual extreme star-hole theorem AOP-ZeroLeadingExtremeIntegerOffsets-Actual-StarHoleReplacement-SmallerDGrid-AllT.md. No new mixed rank calculation, geometry, or faster defect decrement. The conservative greedy D bounds remain valid; an explicitly validated smaller schedule also suffices.

## 1. Finite Hall/flow network instead of greedy sufficient count

Take the exact uniform baseline split-star word of earlier extreme theorem: ordinary pivots in original j0, each source i has exactly s' ordinary target rows in cyclic offsets 1..s', h=A-1-s' residual star; other j all A-1 residual. Concatenate A cycles of stars, each cycle length ell=B0-s', cut word into t destination-position bins size u=e/t. Assign distinct offblock offsets for each (original source j,destination position) wherever actual star-piece count<=D-1; this exact count may be smaller than general ceil(A/t)+1 bound. Translate each origin. Every physical target column has u F residues; protect only origin0's j0 and remove its J=A h edges. Hole demands H_l in actual destination columns l, all outside origin0.

Build a finite flow graph. Source to each hole-target l with integral capacity H_l. For each origin alpha distinct from 0 and l's destination block, add intermediate (l,alpha) node:
- if its baseline j0 star into l already has source i, capacity s', with edges to exactly its s' ordinary target rows k (cyclic offset i-k in 1..s');
- if no such baseline star, capacity1 with edges to every target row k of alpha.
Each such node to each eligible global actual row (alpha,k) has unit capacity. Every global row node has sink capacity1. If flow value J, integral flow yields distinct actual free target rows for all holes. On an occupied-star node drop the ordinary pivot of its fixed source i at assigned row(s), append those new residues into precisely the same physical star. On empty node at most1 row assigned, drop any ordinary pivot (e.g. cyclic source i=k+1), create singleton star. Assign the removed original protected G residues bijectively to these new free G rows. All old G/physical correction conditions identical to accepted proof; every F hole filled, all F star grouping constraints intact, offblock gamma only. This exact arithmetic sufficiency needs no abstract row independence. Failed flow is only failure of THIS allocation, not impossibility of another geometry or of rank.

## 2. Literal D4 allocation in worst a7 zero-leading line

t=2,A=5,s'=2,h=2,J=10,e=30,u=15,D=4. Earlier conservative extreme D19; new generic greedy bound D7; exact allocation works at D4:
 AOP-A7-T2A5-SPrime2-ExtremeStarHole-D4-LiteralAllocation.json
contains complete star pieces i,j,destination position, target rows k, delta, all hole demands and actual displaced ordinary pivot assignments with origin alpha, physical l, source i, target k, original j=0. 
 AOP-ExtremeInteger-StarHole-ExactAllocationFlow.js
constructs deterministic integer Dinic flow and emits allocation (does not prove rank); 
 AOP-ExtremeInteger-StarHole-LiteralAllocation-Verify.js
checks raw schedule DIRECTLY without running any flow: every original residual appears exactly once, actual offblock offsets legal, one source per j/origin/physical target, removed exact J protected edges, assigned displaced pivots formerly ordinary and distinct physical target rows, per-target hole counts matched, no star conflict, all u capacities restored. Executed direct validation result D4,J10,e30,u15,totalF120,F=[15,15,15,15,15,15,15,15],10 distinct rows,40 star pieces, PASS. Thus the accepted actual star-hole theorem consumes this explicit D4 allocation for a7,t2,A5,s=20,s'=2 zero-leading (ts+As'=50=AtP). Retain D+2 pooled nonvanishing if accepted, previous actual coefficient gates, exact one-step defect descent, and no faster or optimal claim. D=2,3 fail THIS baseline schedule offset count, not proven impossible in another construction.
