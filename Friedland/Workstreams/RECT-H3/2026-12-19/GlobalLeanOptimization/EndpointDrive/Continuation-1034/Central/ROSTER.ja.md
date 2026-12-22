# 中央X.2・元η枠（1034）
基準SHA 4aa7f96ba5bd860ce8ea0686dc945320ca63257f。旧受理結果はハッシュ照合のみ。新規検証は root dispatcher のみ、従来共有ロック・計算制限・許容3公理を維持。純時間とキュー待ち、外部ロック待ちを分離した。

実証明：
- 1012封印後に2件受理（旧 X2Roster1012-0007.tar.gz）：quartic_eta_physical_read1012 は同一Nとη倍率で(72)を N∘B+η(N∘Δ) へ運ぶ。divisible_eq72_zero1012 は w=0 の実正末端全鎖を元D₀、N、ω付きC₀で零化。
- eta_pair_eigen1012 / eta_triple_eigen1012：有向辺1本・2本の三角作用を明示枠により対角化。
- eta_frame_intertwines1034 / eta_frame_preserves_owner_diagonal1034 / etaEigenframe1034：全原ラベルの作用等式、D₀保存、明示逆作用。
- eta_physical_no_three1034 / eta_physical_depth_distinct1034：実π・実色・2所有者の単射から同色3辺連鎖の排除と物理深さの相異性。
- near_eta_same_frame1034：同じ実NearState上で e (D u) = D (e u) および e (Δ u) = Δ (e u) + η⁻¹ • B (e u)。元所有者・回転ラベル・末尾成分を保持。

未閉鎖出口：
完全なη=0実核・非零小行列・長枝hLead・実全Rのhker・GridSpan・公式cutは得ていない。NATIVE-DEPENDENCIES.md に最短消費経路を記録。末端正次元、r=0の独立通常2列、実第三表の元余法線への同一座標代入は別義務。

停止時（01:43:36 UTC）の未受理：FixEq の実Eq72消費、FixTrace の元収縮からのTrace生成／実行列直接消費、FixZero のη=0零欠損核消費はいずれも修正版ソースを別stageに保存、ディスパッチ未起動。初版の失敗は順にパーサー、let Z の定義展開、Fin.lastの添字型同定。初版ログの sorryAx は未解消ゴールによる診断で、受理物には含まれない。Third/Schedule/Nodes の実補助ソースも未起動。再開ソース・票は SourceOnly-1034.tar.gz（受理証拠ではない）。
