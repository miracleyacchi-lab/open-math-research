2026-12-30 FB lane, exact read-only source recovery and candidate arithmetic
NOT A LEAN PROOF. No exact true residual count, no arithmetic nonhit theorem, no FB closure.

Official base: miracleyacchi-lab/open-math-research research/h3-recovery-20261230
commit 8fccd8dbf809e229803356871aaefe781f19d3f8, friedland/h3/recovery-20261230/U2-2039.
Latest target is Box193 (box1160 done1275 (box1160 done1161 pendingFB)); pendingFB=box1127 (beyond (Charge101.unmetBox Unified93.fb)).
Root and FB lead own official integration and geometry; this lane does not claim it passed.

RAW provenance (parent independently restored archives):
H3_U4_Recovery951.zip member oldlink/Remainder269.olean
 SHA256 8087014122b293a96f3ed132665026c3738147ac61a42b3b1cd7281a35e9f369 (member manifest confirmed).
H3_Range117_Lean.zip member top-parents/FiniteSingleCollisionNormal0031.olean
 SHA256 f3e74830c2f39f56209534d20e3d8dc25cb6bf7222c3b6b4b8f0dda7a2762c2c (member manifest confirmed).
H3_Join992_U2_996.zip Joined992.olean.zst expands to SHA256 b24e0a02ac9ab64935d2d165770acacceb222802e3795b95b370b5ce3184fe92 (Joined992.sha256 confirmed).
RawJoinedTargets.log has zero matching declaration bodies/types for queried symbols; they were references, not a source recovery success.
Lean v4.33.1, raw readModuleData only with Lean.Environment / Lean.Data.Json; no heavy project import, no proof elaboration or independent K run.

Exact raw guard summary:
Unified93.fb = Unified93.boxes Batch64.boxB.
Unified93.boxes P=Charge92.unmetBox (Charge90.unmetBox (Reduce66.unmetBox P)).
Batch64.boxB=Checked59Root.sub Checked60.B; original nested Checked60/58/52/51/49/48/47 guards and exclusions, exact stored definitions in RawFBAstExact.jsonl.gz.
Charge101 and other existential certificates not decided negatively. Q193=HardPhysicalRankKeyP71 W193 CurrentP71.hard, W193=widthScoped0141 scopeAfterPureNatHigh0314. CurrentP71.hard and collision/roster/nonhit predicates not yet fully recovered/evaluated. Neither AST parser nor candidate roster is formal evidence of membership/nonmembership.
Literal finite window raw: 4<=a, a<=b, 0<r<ab, direct finite rank box, smallRankLow<=smallRankHigh, L+5<=smallRankHigh, 3b<ab-r; c_top=min((a-1)(b-1)-1,floor(r*L/(ab-r))); low=max(b+1,floor((r-1)*L/(ab-r+1))+1). a25..47,b<4a,b<=187,r<=5556 from existing Finite1118 proof.
Pinned direct rank theorem source: commit bbef6cf31a867a0824dad9995c33f05612b5d83c, blob b8e82a899d204fe91dc92f172fd17ed0eed00ee3, Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-0711/Verified/Relink/ScopeDirectRankBoxes0711.lean (direct_rank_top_window0711).
Candidate scalar transform sources: Root988 and Cert987 (exact FC954 bill/feas/fan prior source at e09b5dffd4b693f7495189956f364337886bca68: friedland/h3/recovery-20261229/FC/Root979/source/FC954.lean); V24Trim1127, V24Box1139, Final1160/1 (unpacked 2039 ancestors), Proof38 Grid89/Bank29.

CandidateR2.js uses positive sufficient scalar witnesses (never absence of existential witness as proof). Exact observed local/hosted candidate counts: beyond superset408678, paid985 positive189369, test1142 positive13060, acceptsV positive35767, by89 adds0, row319 excluding last3 removes6 ->170476 planning candidates. All Appendix V last3 rows survive (25,25,c125,r452,E173),(25,25,c124,r451,E174),(27,27,c154,r545,E184). This is not a true FB roster or proof. Current candidate lacks Checked ancestry, Q193 CurrentP71 hard, roster nonhits, checkPlan etc.
TriEvalExactV3.js is a conservative trivalent evaluation utility for supported Nat/Bool expressions; unsupported terms return null. Uses exact BigInt decimal AST (earlier numeric JSON loses big mask precision; DO NOT use). Partial evaluator sample153: 34 scalar exclusions via Checked48, others left unknown; no theorem. The exact AST is source-extraction evidence, not a proof checker. Even parser known results require actual Lean derivation for use.

Restoration and replay (only isolated directory; no shared project writes):
mkdir -p /tmp/h3-dot-fb-window
for f in RawFBAstExact.jsonl RawAllFB.log CandidateR2.json; do gzip -dc "$f.gz" > "/tmp/h3-dot-fb-window/$f"; done
unzip -p H3_U4_Recovery951.zip oldlink/Remainder269.olean >/tmp/h3-dot-fb-window/Remainder269.olean
lean -DwarningAsError=true --run RawFBAst.lean /tmp/h3-dot-fb-window/Remainder269.olean >/tmp/h3-dot-fb-window/RawFBAstExact.jsonl
lean -DwarningAsError=true --run ReadRawFB.lean /tmp/h3-dot-fb-window/Remainder269.olean >/tmp/h3-dot-fb-window/RawAllFB.log
node CandidateR2.js
node TriEvalExactV3.js
Verify raw hashes separately (gzip -dc ... | sha256sum):
802b7f3c310f248ff754840768dd703d553428ef0c48ce72676d0c8603c74a7d RawFBAstExact.jsonl
53b250fd5cc3c811e1ff717e4e61e32bd4a5e9863f0b73841c9f788a256e1e7f RawAllFB.log
93452ae7eb1ffea320b33d146e2bbfd44795a96a33c237e5b368e0a4a8df6764 CandidateR2.json
