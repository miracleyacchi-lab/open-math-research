# 02:45 G9実G2再開
P37基準1a117c2175bf24c9810007e0c5c6b8d45762aa87。G29や旧テープを再開しない。担当5の厳密予算に対し、ここではG2の実座標、第4行と根基枝、同じ物理Mのδ特化を扱った。

- 第4行は元の xk を保持し、非零な Mᵀxk の一行ピボットで元の yk を選ぶ。通常の三行左チャートの第2番Fin3ラベル（0始点でxβ,v,xk）をそのまま右チャートへ写す。全旧変数の評価を保存。
- rank-ρ根基は元の行と列から非零ρ小行列を選んで被覆する。二根基は Mᵀ と M の物理係数を同じ元局所化から順に移す。片根基は右がρ+1、左がρ+2、非根基が4、両根基が2ρのスロット損失。階数2は min(4,ρ+1)=3 を使用する。
- 旧 ThirdG9SingleTargetSlices0005 は受理オブジェクトがなく旧strictは22秒停止。既受理の元slice式から、外側iと内側kの選択和を分離して物理軸条件を供給した。依存定理を再検査していない。
- 原共有印iを一つだけ x_i=xα+δv、y_i=yβ+δw と動かす。δ≠0で補助列は真の arm から計算でき、消滅条件は同じ物理行列のもの。δ=0で結合交差 eP+eQ の他方を引けるのは、同一元配置の実 owner radical が消えるからであり、別raw点の条件を併置しない。固定G29の手法の部品は意味のみ参考にし、その証拠を反復しない。
- 最終不足は、現実の全受信側の原 owner 商で普通列と同じ5個のG2原ラベルを実配置に戻すこと、実hBudgetを各occupancyに供給し、同じ原rawでその普通＋特殊閉条件の例外多項式の引戻しが非零となる標点を一括選択すること。単一の抽象matrixのchart/δ transportのみを無条件GridSpanと数えない。数学上の原配置・rank枝が欠ける場合は局所構成を採用できる範囲を明示する。

## 実 hzero への入力の型と再開順
1. `ThirdG9ActualG2PhysicalRows0245.lean` は `(g9MovedZero0245 ... )ᵀ.mulVec w=0` から、物理P/Q切片の4行をちょうど読む。交差の2列は同じ移動ラベルを先端とし、同じ retained k を両方向に参照する。別々の特殊化の読み替えは禁止。
2. Pの普通添字は原外部集合から `{label,rightOwner,k}`、Q転置では `{label,leftOwner,k}` を除いたもの。既受理の `g9_bridge_original_radial_count0027`、`g9_bridge_disjoint_labels0027` を供給に使う。移動印のδ=0値を普通パラメータとして自由に再割当しない。他の移動印が当該普通集合に入るかも必ず原分割で監査する。各受信側の原商上のパラメータが全射に読めなければ、共通多項式積の議論は使えない。
3. `g9_joined_occupied_projector0245` の `hPay` と同型の予算供給は、別担当の `ThirdG9ActualSpecialOccupiedPay0245.lean` の受理オブジェクトを使用する。これは raw のラベル・商の読み戻しを代替しない。
4. 共通の正常化実標点で `Function.Surjective ((g9MovedPoly0245 X Y group extra order picks moves).map (eval (fun _ => 0))).mulVec` を得た後だけ、`g9_actual_hzero_of_moved_fibre0245` の同一δで元の物理 `g9PhysicalZeroMatrix2342` に戻す。その実 hzero を旧 `grid_of_g9_weighted_literal2342` に供給する。追加の数学仮定を隠さない。

## 固定検証
通常の共有 guard のもと Lean 4.33.1 `-j1 -M3350 -DwarningAsError=true` strict 22秒、独立 `leanchecker -v` 17秒。上限変更・既受理依存の再検証なし。`acceptance.tsv` / `VERIFIED-SHA256SUMS` は S+K 固定物、`DRAFT-SOURCES.txt` は未受理の再開用ソース。first attempt の lock timeout (exit 75) は strict 失敗ではなく、`diagnostics/` は失敗ログのみ。局所補題の公理は既存許容の3つのみ。無条件GridSpan／最新公式除外はいずれも新規なし。

`RectangularH3.ThirdG9.g9_actual_hzero_of_moved_fibre0245` は受理済み。原物理Mでの結論だが入力として正常化δ=0の全射性を要求するため、条件付き経路である（strict 3.409s / K 3.596s、peak 3,109,172 / 2,690,660 KiB）。`g9_moved_poly_eval0245` の受理済み entrywise 評価を用い、旧weighted dualの結論型へ直接戻す。δ=0の数値検査・独立点の全射性を代用するものではない。

03:10固定: `g9_actual_g2_rows_of_moved_zero0245` と同じ原ロスターの明示的 affine 読戻し `g9_moved_first_at0245` / `g9_moved_second_at0245`、片根基左右を含む `g2_special_all_raw_charts0245` まで S+K 合格。最後の projector は本体が elaboration され標準3公理を表示したが、`letI` linter が strict を失敗させた（4.764秒・2,529,528 KiB）。通常の `let` に直した再開用ソースを保存したが、再試行は shared guard 待機で cutoff に達し、独立検証未実施。projection が全射性や公式切断を与えたという扱いはしない。
