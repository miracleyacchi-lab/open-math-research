## HIGHER 17:32 継続（同一幾何の受理境界）

17:03の7件は再検証せず固定。新規受理（strict/K、標準3公理）：
* `HigherActualCoreFibreNormalized1732`:
  実スカラー fibre を評価して、同じ物理荷重で選んだ G,C と
  全純積印付き基底と P の非零性を一つの明示型で供給。
  strict4.815秒/2,803,464 KiB、K4.453秒/2,446,300 KiB。
* `HigherActualRawFrameDimGS1732`:
  一つの実 raw 核フレームから、同じ元座標の GS と GD を
  同時供給し、全対・radial次元と Schubert非零枠を同じ v
  で読む。strict2.930秒/2,428,020 KiB、K4.319秒/2,102,168 KiB。
* `HigherActualThreeOwnerCore1732`:
  選択保持行の L,R,M と同じ元の物理商に初期三所有者配置を
  構成。左右所有者の像は元のL/R、第三所有者は文字通りM。
  共通商の一致を保つ私有分解で、同じ G の全射性と実純積核
  基底を供給。strict4.442秒/2,452,316 KiB、K4.261秒/2,110,936 KiB。

元の巨大存在型の R1/R2 合成だけは22秒打切り（22.079秒/
2,816,388 KiB と22.085秒/2,818,648 KiB）、独立未実施。
同じソースの再走ではなく、元raw frame→GS×GD を分離し、
結果を `HigherActualRawGS1732` の各フィールドの明示型で
渡す新しい経路を試す。旧高欠損のimportメモリ再試験なし。

閉じるべき次の実入力：
- HIGHER.md §3 の最初の3つ L,R,M を同じ
  `higher_retained_full_owner_guard1445` の保持記録から取り、
  `higher_actual_three_owner_core1732` の範囲一致・核基底を
  1624の採用物理アンカーに渡す。残る mathematical input と
  Lean配線を混同しない。後続の共有P、2辺の単純スペクトル、
  印は2辺末端に置く。元の中間行を印と数えない。
- その選択コアの非零scalar fibreを、同じスロット割当・元負荷の
  `HigherActualCoreFibreNormalized1732` へ実供給して初めて、
  本当の全体GSが得られる。Qのraw affine非零と最大接触点への
  特殊化は別段階。この静的枝に可動Z独立微分を追加しない。
- GS/GDができたら、同じ (v,u) について
  `actual_case3a_original_max_conormal` の P,Nmax、
  `actual_case3a_literal_witnesses` の w,keep,outRows、
  `actual_case3a_common_radical_guard` の GK を
  `actual_selected_case3a_schubert_point` で同時選択する。
  `read` の最後の ∃ A を Schubert入力に、先頭3件を
  raw hV/radial/hE に消費する。静的 Formula4 と
  `higher_sqrt_static_formula4_excluded1031` には、この最大点を
  固定した w,p,m,s,j の寸法、正の欠陥ν、実外側小行列が必要。
  元の half-width の最終定理には hHalf があり、そのままの
  流用は不可。可動Zの導入なしで元の式の前提を供給する。

新規無条件GridSpan／公式残存域の除外はない。

* `HigherActualOriginalMarks1732`: 実 append の基底行を
  そのまま保存し、各組の二番目の行だけを元の印にする単射を
  構成。実行写像は選択済みの2辺端点と係数一致する。
  行数は 3+2n。strict3.015秒/2,774,052 KiB、独立4.491秒/
  2,427,740 KiB。
* `HigherActualPreservedLead1732`: 実初期3行の全射性から、
  同じ行を保持する全 append 行和の全射性と元の3-slot lead
  行列の全射性を直接供給する。strict3.379秒/2,776,084 KiB、
  独立4.399秒/2,434,624 KiB。

上記5モジュールの純厳格18.581秒、独立21.923秒。
受理は個別ソース・olean・strict/KログのSHAで区分する。

追加診断：named GS packetのbroad callerは R1 strict22.087秒、
2,814,808KiBで上限、独立未実施。R2で字句型を明示し
決定的heartbeatsを下げると、受理済み higher_actual_gauged_raw_reference1703
の実商データ適用箇所で whnf 停止（4.552秒、2,781,964KiB）。
メモリ例外・数学的反例ではない。R3は適用を小さな型境界へ
切り直した別案。現在の5受理宣言は独立カーネルまで確定。

最終更新（6件確定）：`higher_actual_normalized_to_GS_packet1732`
はR4で受理。旧実商→元法線枠の適用を明示の局所境界にし、
hHitの3成分を個別に同定することで22秒のwhnf停止を解消。
同じ実 G,C,印付き核を消費し、元の raw GS×GD と
その投影・次元の読戻しを一つの packet で返す。
strict3.270秒/2,815,100 KiB、独立4.743秒/2,449,752 KiB。
両半分の消費をつなぐ `HigherActualCoreFibreRawGS1732.lean`
は Pending。依存は揃ったが cutoff 時刻後に新規leaseは取らない。

元保持点→実コア候補 HigherOriginalCoreFromRetained1732 は
R3で証明項の公理一覧が標準3個、診断は unused simp argument
のみ。ただし warningAsError で strict不合格（3.956秒、
2,809,924 KiB）、独立未実施。この未使用引数だけを除いた
ソースを Pending に保存した。受理扱いしない。

6件の純厳格21.851秒＋独立26.666秒。無条件GridSpan・
公式除外は0。最大点の真正接触とFormula4の実消費は未実施。
