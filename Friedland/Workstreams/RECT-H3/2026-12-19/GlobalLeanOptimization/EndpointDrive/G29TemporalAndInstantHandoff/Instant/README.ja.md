# 長方形H3 / Instant向け実装引継ぎ

**この資料だけで公式H3全体を実装できる段階ではない。** 十分に揃った単位は下表の「実装」に限定する。原稿の具体的な配置・仮定の供給元が未照合なら「研究」に戻し、Instantに欠けた数学を補わせない。下位定理の検証はそれが対象とする範囲だけを閉じる。古い資料より本READMEと同commitの検証ログを優先する。

## 公式接続・型・根の固定

- 公式型: OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3。上端を厳密とし、rおよび整数格子を変更しない。先にすべての標点を選び、その後任意の複素テンソルと速度を量化する。
- PAPERINPUTS-AND-V4-TYPES.ja.md の13欄のLean型を参照。実行時の parametric 版は EXACT-TYPES.log の #check を使用（古い PaperOrder126 と混用不可）。一階の証明責務は PaperRows tail full の値を作ることで、狭幅3欄は合格済み。
- 研究根 d367950139538e540e52769a5f49dd9bf3ef0db7 は型照合の固定点。現行ルート: ActualNarrowChild.actual_narrow_middle_endpoint → literal_child_iff_paperRows → reference_h3_iff_child_slim136。hThird の型は EXACT-TYPES.log。提出用制約はピン48b5365d4c77403276aceba7271eed4d2f8c7109の公式一次資料（PROOF-INPUT-INDEX内のリンク）を再確認する。研究派生モジュールを提出可能importと扱わない。
- 仮定の供給の追跡表・元の論文箇所は PROOF-INPUT-INDEX.ja.md。固定主原稿: 406860f29b06ae98dba887dbed753496ea0803d の Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3。数学の未照合は反例や原稿の断絶とは区別する。

## 全13欄の当面の割当

| 欄 | 状態 | 実装・研究の境界、既存出力 |
|---|---|---|
| 1 firstAxes | 部分合格・残部研究 | a=4にFour.Jet.four_complete、末端除外にfirstAxesCell_iff_offTerminal127。SIX_ONEの同一ηのO·R=B·Wと所有者列、Elevenの六graphと最終実費用は仮定を残さない供給が必要。 |
| 2 largeFirst | 部分合格・残部研究 | LargeDispatchArithmeticから追い、pencil_grid39, balanced_grid40, strip_grid34, horizon_grid36の枝を区別。actual-profileを同じ点で構成する責務は未完。 |
| 3 smallWide | 部分合格・残部研究 | SmallWide.CheckedCatalog148 と grid_of_fastShift148 は該当範囲だけ。614の同一点のhReal/hVertを591/595/597等へ供給して206へ。572等を単独で全域証明としない。 |
| 4 early | 部分合格・実装と研究を分離 | 既存3帯と固定点のGridSpan。第3ギャップの数値割当→route/addr→geometry101は実装。ThirdNegativeRemain→表の全被覆と薄枝の未照合部分は研究。Gap2は実物理係数を確認してから。 |
| 5 smallDeficit | 部分合格・残部研究 | LowDeficit127.row3_of_actual_endpoints / row3_of_actual_witnesses。端点集約はこの型を保ち、L+6<E≤2b、2b<E≤3bの同一配置の証人を供給してから。 |
| 6 smallLower | 検証済・接続だけ | Packet.Lower26.smallLower → actual_narrow_middle_endpoint。追加の証人生成をしない。 |
| 7 smallUpper34 | 検証済・接続だけ | SplitBatch27.Narrow.smallUpper34 → 同じMiddle。b≤34の境界を維持。 |
| 8 smallUpper35 | 検証済・接続だけ | SplitBatch27.Upper35.smallUpper35 → 同じMiddle。35≤b≤64を維持。 |
| 9 outer | 部分合格・残部研究 | OUTER-NEAR.ja.md がnear5–8の正確な出口、物理行、所有者、消去、残責務。選択1組の補小行列を全受信先の満階数と同一視しない。 |
| 10 braid | 部分合格・残部研究 | 同一配置の105+23行と局所拡張を再利用。parking/nonparkingの実C/Lとhrows/hzero、全receiverの通常補完を供給する。 |
| 11 projective | 部分合格・残部研究 | ProjectiveOuterCommonFrame143 は同じ実曲線・近傍での外側線形断面。物理F,dBと内側P/費用の入力は別。 |
| 12 centered | 部分合格・実装と研究を分離 | paired_all_mass_final（28,335配送）、paired_width76_shape（固定幅19個のGridSpan）、strict_critical_paired_balance（実全周収支）。同じPlan.paintの容量とHall/positiveは別。固定G29の実装は下記。 |
| 13 upper47 | 部分合格・残部研究 | Upper47Union.verified_unionはE≤Lまたはa∣Eまたはb∣E。upper47_of_remainのRemainを、同じ実商・同じ基点のHIGHER等で証明しなければ全域にならない。 |

## 範囲が確定した単位: 固定G29

共通Pは元の516星 roster。大側32組・singleton74・mixedは合格済み。G29Fixed34Endpoint.grid_fixed_g29_of_small4 は小同士4組の「元Pに対し legal、支持は当該面、同じX,Yで物理行列が全射」の入力だけを消費して固定 GridSpan 25 47 75 608 を返す。大側・mixedの証明を再実装しない。

小側の証明手順は、(1) 元レシピの射影行列との等式、(2) 1103×1104の左右の核と共有2×2、(3) 先頭1103列の単項剥離、(4) 残差の時点パックとKrylov–Bézout、(5) 同じ整数テンソル積行列をModularLiftで複素に戻し、所有腕で射影前に戻す、(6) 共通開集合に入れる。整数証明書の再生コードはReplay。閉じた数学は、G29KrylovTemporal.temporal_step_of_exact_pack（係数合同）、temporal_moments_from_steps（端点とモーメント）、G29KrylovBezout.det_ne_zero_of_checked_moments（逆転特性多項式から非特異性）。未通過なのは固定実行列との照合を含む全残差の厳格＋独立検証。数値実験を定理として代用しない。旧キット01_G29の大行列PLUは再実装不要。

## 各単位に共通の受入テスト

Lean 4.33.1を使う。固定源のimport名とSHAを変えず、対象外の依存を上書きしない。公式親 reduction のプロジェクトと研究用のimport閉包は分ける。Kとするには同一ソースで、既存の指定環境・メモリガードのもとで下記の両コマンドと公理出力を記録する。

    lake env lean -j1 -M3350 -DwarningAsError=true -R src -o obj/Module.olean src/Module.lean
    lake env leanchecker -v Module

LEAN_PATHに既存の固定依存と出力objを渡す。#print axioms で実際の最終宣言を調べ、propext, Classical.choice, Quot.sound 以外を実装で追加しない。公理・sorry・admit・native_decide・外部数値結果の仮定化は禁止。有限証人でも公式型・共通標点・実射影との等式を一つずつ照合する。公式提出しない。

型・論文・実装の既存配布元: [ExternalImplementationの共通／分岐キット](https://github.com/miracleyacchi-lab/open-math-research/tree/fa5c6dbaef885214a075a86164755c7838135645/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/ExternalImplementation)。過去の未完了表記は保存用であり、最新結果は本ディレクトリの検証記録・上表を優先する。v4で既に検証された3欄の再実装、公式の量化順・上端の変更、および旧大規模証明書の総当たり再確認は担当範囲外。
