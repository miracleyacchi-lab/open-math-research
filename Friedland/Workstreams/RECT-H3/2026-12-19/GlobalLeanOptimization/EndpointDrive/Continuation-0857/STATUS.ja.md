# 長方形H3・08:57継続受理記録

基準：73fd08813259ff2efbe21728df98a95482908e81。第4版・統合稿・第24版・既受理ソースは変更していない。成果は研究ブランチのみ。PR・公式提出なし。

## 公式根と残存範囲

受理済みの公式根は P37 のまま：
```lean
RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
  H3Exact ↔ Ends scopeAfterG29D2425660203
```
`Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)`。中央X.2と一般G9だけが残りという網羅定理はない。新規無条件領域 GridSpan、新規公式除外はいずれも0。

固定点 `RectangularH3.Packed5.GF5ShardF42772.exact_grid_77_0412 : GridSpan 4 27 72 77` は既受理で再計算していない。P38の3宣言（`valid_fixed_d2_42772_0203`、`official_after_g29_and_d2_both_0203`、`no_second_deficit_after_g29_and_d2_both_0203`）は旧import閉包の不足により未起動。Leanの定理本体が失敗したわけではなく、独立検証・公理監査も未実施。第2欠損の最後の点の公式除外と第2欠損全層終了はまだ数えない。消費ソースSHA-256は `01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2`。元の排除宣言の型は `{a b c : ℕ} → Strict a b c → scopeAfterG29D2Both0203 a b c → deficit a b c = L a b + 2 → False`（新たな Cap 仮定なし）。

## P38の実復元

- 最初に旧基準のP37 1333・P38 1482研究オブジェクト、双方79直接標準・40未解決のヘッダ境界を再現した。最終統合メタデータは P37 1346・P38 1495研究、双方86直接標準、未解決35。初期40入口のうち8件を解消し、3件が新たに露出。P38追加分による独自の未解決入口は0。数学的未証明数ではない。
- 旧223とWing4の元アーカイブを回収。37+65=102件、76件は作業時の旧キャッシュになかった。原バイトの照合と新規検証を分離。異なる同名 `PencilWideGlobal` は現行の既選択SHAを維持。原物発見前に元ソースから必要物だけ再構築した旧A10二件は、発見後に元バイナリにも一致。残りの重複旧数値計算は停止。
- `SetPivot` は元Gitソースを固定し二相で復元。Strict 2.273s / 2,380,168 KiB、名前付き監査 1.475s、独立 3.377s / 2,047,140 KiB。純計算と別の共有ロック待機 40.730s。受理証拠は `Recovery/SetPivot/`。
- `HigherActualCrossDoubleCost0941` と `HigherT0FixedCoreSlotHit0925` は原SHA一致。さらに元ソースの最小再構築で `SharedSpineSchubertGraph`、`HigherActualEdgeEigenbasis`、`HigherActualCoreExtension`、`HigherActualOneBlockProducts` などを厳格・名前付き公理・独立で復元。CoreExtensionの新出力は当時の原SHAにも一致。標準の Eigenspace.Charpoly は固定Mathlib版のキャッシュを復元。
- 元25境界の未供給4件は `EarlyThirdGridFromQuotas100`、`EarlyThirdGroupBalance100`、`ThirdGridReceiptBridgeNext`、`ThirdOfficialAfterRestored387Ends`。次は元Early/Third物理DAGを葉から復旧する。高欠損旧側の鍵は `SharedSpineCase3aFinalActual` の固定オブジェクトおよび `OfficialAfterThirdWingA16Fifth0828` の原閉包。原受理票の各ハッシュは `SpineRecovery/EXPECTED-ORIGINAL-OBJECTS.tsv`。別版Relinkは流用しない。
- 再開手順は `OfficialReplay/snapshot.sh` と `OfficialReplay/run-closed.sh`。旧ツールの別形式TSVと取り違えない。未閉包ではP38を起動しないことを試験した。閉包成立時だけ実バイトを新規ディレクトリに選択し、固定ソースを標準3公理、Lean4.33.1、固定Mathlib、-j1 -M3350、warningAsError、単一共有ロック、4450000 KiB床、Strict22/K17で検証する。

## 中央X.2

- 同じUiから一次の元D.yを戻し、選んだ短枝でhLead/hz/hkillを同じ商に保持。副標点について(77)の実ストライプとBasicの順位を同一フレームに供給。hExの全部分集合条件は、完全所有者フィルタの実B′次元・真の(78)欠損・一つのhBox予算に帰着した。実基礎点のHorner表を供給する定理は選んだ長枝near-bankとの同一性を自動では与えない。
- `RectangularH3.X2.near_all_rows0857` は同じ番号付き係数表で(71)(72)に必要な ε 因子と plain/link の零評価を証明した。実配置全体の補償と元の接行列の係数一致とは区別する。
- 次の消費 `RectangularH3.X2.x2_ordered_physical_minor0453` の未供給は、同じ d,M,L の `h0 : eval 0 (d * M.det) ≠ 0` と `hRead : ∀ x, (∀ i, x i ≠ 0) → eval x d ≠ 0 → M.map (eval x) = eval x d • L x`。通常列・補償項・長枝階数を原点で揃える。原式(54)の hCancel は全元座標上の `∀ l, (∑ j, w j * y (p (basic j)) l) + (∑ j, v j * y (pn j) l) = 0`。元の次所有者の核と指定重み空間の一致が必要。商のhYだけでは十分でない。元Uiでの実Next/Outの交差・核、原重みが核に入るときの全座標hCancel、および番号付きHorner重みの独立性・元の係数モーメントは受理済み。残るのはその重み空間の零延長と実Next所有者核の一致を、指定係数を保った同じ点で示すこと。例外Hall/Radoは実ロスターのhCore・hB・hBoxを供給して初めて全必要部分集合の次元を得る。部分算術、X.3/X.4大量葉は未着手。

## 一般G9

- Step Bで元ラベルの純特殊・混合特殊の有料スロット、実ドナー予算、奇数枝の循環橋を証明。元星のターゲットマスクは通常星を一軸、共有橋を二軸で評価し、同一ビンに収まることを `htarget : ∀ i j, j ∈ target i → star i = some (recv j)` から供給。旧「ビン全体へ送る」型を通常星に適用しない。全ビンの厳密需要を充足する具体的 `recv/star/target` は未供給。
- Step CのQ側は元ラベルと物理座標を同じ原多項式環へ戻した。対について零特殊化の補助行列が全射なら、非零の同じδの元選択列に戻せることを二相受理。零点の `hRank : Function.Surjective (g9PairAugment0857 D sel x y group extra l k rev i P Q v z).mulVec` および指定された元の腕・放射列の所属はまだ実証人を要する。単独の完全所有者枝では、元腕・放射列の所属とラベル埋込みの下で、局所階数の仮定なしに元行列の全射証人を与える `RectangularH3.ThirdG9.g9_full_owner_singleton_hlocal0857` が受理された。Strict 3.144s / 3,056,896 KiB、独立 3.282s / 2,633,100 KiB、標準3公理。完全所有者以外の単独と一般の対は未完。
- `RectangularH3.ThirdG9.g9_grid_of_literal_original_locals0857` は各実ブロックの `hLocal : ∀ t, ∃ p : G9SameOriginalRaw0412 a b r → ℂ, Function.Surjective ((g9OriginalRawBlock0453 group extra l k rev (D t) (sel t)).map (eval p)).mulVec` と同じ元ラベルの hsel/hcover を受け取り、同じ原点と元G2の実行列を通して GridSpan を返す。出口接続の受理であり、全ビンの hLocal を供給したものではない。全橋を同時δ=0にはしていない。一般G9の公式除外はなし。

各封印のSHAは `CHECKPOINTS.tsv`、元ソース・オブジェクト・厳格・独立のハッシュ、純計算の時間が記録されている場合のピークは `METRICS.tsv`。ログにない値は未計測扱い。待機・タイムアウト・依存不足を証明不成立に含めない。

集約中に受理：`RectangularH3.X2.selected_physical_H0_and_basic0857` は、明記した実次元・独立・包含条件の下で、実(78)のH0選択と元基本座標のB′評価を同じFから供給する。全ロスターでの条件供給を完了したわけではない。`RectangularH3.ThirdG9.g9_full_owner_actual_local0857` は `own : Fin t ↪ Fin r`、`∀ i, group (own i) = P`、`t ≤ a`、`t ≤ b`、`r = t + (a-t)*(b-t)` から残余ラベルを補い、元受信先 `{P}` の `g9FullOwnerSelect0857 own P` に対して原raw上の実全射証人を直接与える。全ビンへの供給は未完。原点の局所証明は公式領域の除外とは区別する。

台帳に記録した57件は、旧依存の原ソース復元と条件付きまたは局所的な証明の二相受理票の合計。取得済み旧223/Wing4の原バイトはこの数に含めない。公式カット数・進捗率ではない。
