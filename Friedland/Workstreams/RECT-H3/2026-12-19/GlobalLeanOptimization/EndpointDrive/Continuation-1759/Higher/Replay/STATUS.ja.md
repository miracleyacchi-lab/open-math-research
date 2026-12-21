# HIGHER / 17:59継続

## 実際の受理
- `RectangularH3.LowDeficit.higher_original_core_from_retained1732`。保存したR3の警告1件だけを除いた同じ証明。選択した元保持レコード、same-P affine anchor、物理三所有者核、元の全マーク付き端点、非零スカラー繊維を同一のappend表から得る。厳格5.165秒・2,828,752KiB、独立4.493秒・2,462,736KiB。
- `RectangularH3.LowDeficit.higher_actual_core_fibre_raw_GS1732`。同じF・マーク・元スロットからの非零繊維を `higher_actual_core_fibre_normalized1732` へ渡し、その同じ物理商・純積核を `higher_actual_normalized_to_GS_packet1732` へ直接渡し、`Nonempty (HigherActualRawGS1732 pa pb vars Q)` を返す。厳格3.152秒・2,797,464KiB、独立4.608秒・2,451,144KiB。
- `RectangularH3.LowDeficit.higher_actual_retained_eval1759`。全所有者のliteral private minor、3組のliteral pair injection、すべての後続所有者のliteral triple surjectivityを同じ保持レコードTから、上の元coreが要求する直積上の線形写像へ読戻す。厳格3.196秒・2,794,856KiB、独立4.449秒・2,451,356KiB。
- `RectangularH3.SharedSpine.Literal.higher_actual_native_same_point1759`。 `HigherActualRawGS1732` を元のXYZ最大normalチャートで実消費し、GS（寸法ガード込み）、G₀、Nmax、共通radical GK、局所・outsideのピボットを同一点で選び、元の接空間次元・根基次元・枠のQ非零性を得る。半幅hHalfなし。厳格5.050秒・3,333,372KiB、独立5.113秒・2,874,000KiB。

- `RectangularH3.LowDeficit.higherRetainedOwnerRename_symm1759`、`higher_actual_owner_fibre_read1759`：順序つきpairの添字を同値で読み替え、元のcrossセル・横私有セル・同じ非零スカラー繊維を保存する。厳格2.772秒・2,421,708KiB、独立4.372秒・2,102,812KiB。
- `RectangularH3.SharedSpine.Literal.higher_actual_schubert_from_raw_open1759`：実raw openを上の最大normal同一点のconsumerで消費し、列の逆同値で元接行列のkernelへ戻して `k * (L a b - w) * sN ≤ pN * H` を得る。仮定は全Q非零に対する実raw packet、同じ原最大normalチャート、局所・outside証人、対応する数値次元。厳格5.172秒・3,349,532KiB、独立5.228秒・2,889,160KiB。
全受理の許容公理は propext、Classical.choice、Quot.sound のみ。ソースが完全な定理型を記録している。旧受理モジュールは参照だけで再検証なし。Lean 4.33.1、-j1 -M3350、warningAsError、strict22秒・独立40秒、既存共有flock/メモリガードを維持。

## 最終出口までの未受理接続
- `HigherActualOriginalSlots1759`：元coreの2辺appendのマーク（先頭3行と各末尾行）をFin kと同値にし、ordered crossの同一性を保持してP/Rを読戻す。元の物理spare row、同じdependent slot上に既合格固定スカラー基底を貼る。
- `HigherActualT0RawOpen1759`：任意のQ≠0から既合格列保持多項式を取得し、同じTでprivate ranksを要求し、三所有者core、上記元スロット、非零繊維を通じてraw GS/GDを出す。一つの原配置で実現する。ここが未受理なら、単なる抽象 `hFibre` 受理と区別する。
- `HigherStaticGridOfRawOpen1759` → `HigherActualT0Grid1759` → `HigherActualWideSqrtGrid1759`：同一の物理最大点とQ読戻しを静的Schubertへ、outside・根基・欠損・スラックを `actual_case3a_formula4_at_native_point` へ渡す。b≥350・2b<E・4E<5L・先行二次障害外に限る。既合格の (E<c) と静的Formula4の反対側を消費し、非自明な可動Z微分を再導入しない。式の正確な型と未検証情報はPendingソースを参照する。

新規公式残存域除外なし。未受理のソースは形式化候補であり、紙面の障害や無条件GridSpanの合格を主張しない。

## 診断と再開順
- OriginalSlots R7では、元の実マークの読戻し、元の同じ行・スロットの基底、補正のowner row側係数の読戻しまで通過。残りは同じFin k節点における `Pi.single` のifを、片側だけ簡約して止まった2ゴール。R8は残ったifを `if_pos h / if_neg h` で直接消費する。数学的反例ではない。
- 静的Formula4候補 R1 は `ProjectedTangent.olean` の読み込み不足（1.861秒、1,089,428KiB、独立未実施）。既存唯一のオブジェクトを固定し、直接の上流ProjectedLift/ModularLift/Targetが現行検索順で同じSHAであることを確認し、依存を丸ごと追加しなかった。R2は、Strict.firstを渡さなかった一箇所のNat算術とkernelメモリ例外（11.546秒、3,432,784KiB、独立未実施）で拒否された。R3はNat算術を直したソース。残るkernel資源問題が再現する場合は同じ重い宣言を再試行せず、元最大点上のw>0（元x座標の全域spanとNの消滅から矛盾）を実際に分離して使用し、式(4)の最終consumerの型展開を抑える。上限変更なし。
- 平方根容量予算 R1 は旧 `HigherSqrtStaticFormula4Excluded1031.olean` の検索先がないため未実施。予算証明はその上流定理を必要としないため軽い算術importのみへ変更。後段は合格済み1031/1015オブジェクトの正しいハッシュを使用する（ADDITIONAL-INPUT-PINS）。既合格算術カタログ再検証ではない。
- 優先する検証: OriginalSlots R8 → T0RawOpen（原保持Qのpullback・実スカラー繊維・GS/GDの完全合成）。並行してStaticGridの実消費を検証。geometry-freeのGridSpan受理前の状態は、公式除外ではない。
- Verified の同名ファイルは後続合格を示す。Pending に残る同名旧スナップショットがあっても検証済みソースとして参照しない。

18:19:27 JST確定: OriginalSlots R8では前段の全ゴールが消え、標準3公理を出力、拒否理由は既に空の `all_goals` が未使用であるという警告1件だけ（4.356秒、3,355,792KiB）。Pendingはこの行だけを削除した版、厳格・独立とも未実施。受理済みとは数えない。次回はこのソースのみを検証し、そのあとでT0RawOpenを実行する。
