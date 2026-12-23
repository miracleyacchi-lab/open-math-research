# 担当D（2026-12-23 14:05継続）幅帰納の真の例外補償
基準 P50。旧 width_native_schedule1338 / common_exception_rows1338、width_step_margin1140、width_even_of_jump_bases1225、grid_odd_seam_width1225、grid_six_short_even1302・grid_five_short_odd1302、例外算術は固定。再検査なし。今回の数学的目的は旧Sを新配置に仮定しない V24 §5.5–7 の高低ペア全辺実割当から width_exception_grid1405 を消費し、真の rank-jump base のみを残すこと。

## 採用経路
- 固定の原ラベルE,A,B,C、新中心s、辺f,g、secured secを用いる。全high/lowを独立に配置して貼り合わせない。
- 各局所pairで原高行 kernel が A_j/Q の foreign 成分を非零に持つこと、低行 augmented surj により実余接線が secured-Y を非零に読むことを供給。
- 原Y銀行で高低同時のω補償を供給し、同一rawの U_L を t=0/1 だけ変える。高核の foreign 係数を保持し、secured-Y の係数だけ変化、低余接はそのωを零と読む。旧Sの満階数をこの特殊化に仮定しない。
- 実polynomial pair block [H,0;D,L] の局所全射から各pairの非零minorを取り、原raw整域上の有限非零積で全pair+unmatched highを同時に選択する予定。余分なCramer一般化なし。
- 同一共通rawで実rowVelocity、own-arm補償によって原物理M核へ持ち上げる。scheduleShift は sec と対応lowの組だけ1、native scheduleから他pair highへの干渉なし。derivative N は own-arm で零。物理conormal testsに戻し既受理 grid_step_firstorder_dual1302 を直接消費する構成。
- 最終 consumer ソース WidthExceptionGrid1405.lean。例外証明が通った後の全称幅帰納 width_short_of_jump_bases1405 は rank jump の真基点のみ要求する。基点供給は別。c<L全域、firstAxes7..12全域、largeFirst/outer等を既証明としない。

## 受理と未受理
正確な定理型は各Lean原ソースの theorem 宣言、受理・ハッシュ・実測は ACCEPTANCE.tsv、未受理は PENDING.tsv、各 strict.log/kernel.log と guard.tsv。Diagnostics/ の失敗は別保存。受理票四ファイル SHA 一致のみ受理。

### 今回の確定数学的進展
旧 width_native_schedule1338 の実全辺割当を再証明せず、その先の幾何入力に集中した。high_kernel_actual1338 は実高行列に非零foreign係数を持つ kernel を供給する。low_conormal_actual1405 は同じ低rowで augmented rank と厳密列数から実conormal と secured-Yとの非零対を供給する。pair_rank_open1405 は high/low row ranks、旧Y/Z銀行の独立性、secured-first二銀行の独立性、除いた銀行のspanという必要7条件を一つの原raw上で同時選択する。omega_at_raw1405 はこの同一rawで原銀行のω係数を供給する。active_low_aug_surj1405 は incidence 制限に正確に戻す。physical_residual_tests1338・physical_rows_zero1338 は原接行列conormal と実reduced-rowを接続し、全行零なら元conormal零。own_test_readback1405 と normal_B_shift_pair_own1405 / C版は全元conormal零を仮定せず、原own-armを消すだけの余接に拡張する（真のkernelへの補償に必要）。pair_block_surj1405・pair_block_preimages1405 は high kernel→low residual bridge を正確に消費する。edge_normalized_sum1405 は旧辺の係数と原sを維持する。sec_pair_block_eval1405 は同じ原rawで sec のY/Z derivative を含むliteral block 評価を保証する。
これらは既受理old width_stepを作り直したものではなく、旧margin条件の補集合に必要な実幾何入力である。新しい無条件領域GridSpanも公式cutも今回この段階では0。firstAxes7..12・short c<L全領域・outer等の全称閉鎖も未達。本作業の受理モジュール数をH3証明率としない。

14:31 drain 追加の確定成果: active_y_bank_read1405、high_variation_weight1405、active_row_vary1405、active_row_vary_compensate1405 が受理。同じ原raw U_j の ω 変化の差を正確に B strip 上の t*α·ω に限定し、**実旧Y銀行係数** b が ω を張るとき、変更後 row.mulVec (u − (t*α) • liftYBank b) = 変更前 row.mulVec u を証明した。旧Sの仮定なし、任意uの実係数なので旧Y銀行で rank と指定foreign重みを保持できる。source dd7ba59f5658b5a9591275847e6e07551231fe5987e46663b9cb9fb844db5734、object 2134470437a88b0c1ef2ee4dc971fbae7ea0c19ee543fd77c3da62b280ba266f。strict 9.300s、audit2.009s、独立K受理、元待機367.768s。この実補償を local pair rank へ実消費するソースが WidthPairBlockWitness1405 であり、まだ未受理。
WidthPairDerivativeScalar1405 r2 はdoc comment後のomit構文エラーのみ、全4公理表示は許容3。次回の明確な構文修正をNEXTに記録。14:30新規投入停止を守ったため再投入なし。
14:32 drainの未受理: WidthSecuredBank1405 r2 は right_inv の match/Sum.elim change の型エラー、WidthRowVelocity1405 r2 は B/C残差の末尾rfl 2箇所のみ、foreign_arm_own1405 は型と公理表示通過したが同一mod全体未受理。各修正候補を NEXT.ja.md に記録。独立K未実施。14:30停止後の修正再投入は行わない。
