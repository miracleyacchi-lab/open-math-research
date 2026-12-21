# 長方形H3 0412：第2欠損最後の固定端点の無条件証明

基準 3753132904af88cf5bf045fdf1e0c02e34af32e9。研究ブランチのみ。
第4版、統合稿、論文第24版、G29・42566・D8・BAND・HIGHERその他既受理証拠を保持。
公式提出・PRなし。旧G29残差テープの再生成・再検証なし。

## D2：9実入力と無条件GridSpan

```lean
RectangularH3.Packed5.GF5ShardF42772.valid : GF5.Valid D
RectangularH3.Packed5.GF5ShardF42772.exact_grid : GridSpan 4 27 72 (expected 4 27 72)
RectangularH3.Packed5.GF5ShardF42772.exact_grid_77_0412 : GridSpan 4 27 72 77
```

旧5入力のハッシュを照合して再利用。hHG・hHS・hG・hOwnを同じ初期データ D : GF5.Data 4 27 72 77 5 31 に供給。
この回の56必要モジュールを厳格Lean・独立カーネル・公理監査に通し、末端は単独で永続化。
C43の17片は全部受理済み。別途、17 importのみの集約を検証し、巨大な数値計算の再演なし。
最終Gridは厳格2.455秒、独立3.169秒、公理監査2.027秒。許容3公理のみ。
固定チェックポイント 4942a965224ae6259ac6a951c529926b95e1a6b1、
アーカイブSHA-256 ccb79a49a69aa43eb38509c0276a732302298d7999362aec903535cc56f2b854。
ソース・オブジェクト・両ログ・受理票を読み戻した。D2末端の未解決依存0。
D2/Terminal の平文ログ・ソースは閲覧用。オブジェクトは上のチェックポイント内。

## P38は未受理（公式除外0）

現行の最後の受理済み累積根は
RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
H3Exact ↔ Ends scopeAfterG29D2425660203 (P37)。
P37の既受理一点同値が示す最後の第2欠損点を実際に無条件証明したが、
旧P37に接続したP38の厳格・独立はまだ実行していない。新規公式除外に数えない。
主な理由は旧推移依存。最新のバイナリヘッダー探索は、1,131研究モジュール、
直接見えている標準依存54、未回収または選択未確定の最初の境界25。
これは後続依存の総数でも旧証明の数学的失敗・OOMでもない。
Official/Recovery/P37-FIRST-MISSING-UPDATED.tsv の parent 列に沿って再開する。
特に ThirdGridReceiptBridgeNext とその実幾何、Case3aLocalStandardMinimum0925、
第三ギャップ旧出口、D7/D9と初期Scopeの旧オブジェクトを追う。
Case3aScope0848、thin Coverage、Case3aValidMinimum0925、および既受理G29オブジェクトの
多数を元ハッシュで復元。元ハッシュが確認できない不可欠な旧ソースの復元と、
変更なしの元オブジェクト回収はアーカイブENVで分離。P37全体は再検証していない。
P38候補は固定0245の Official/OfficialD242772AfterP370203.lean のまま。
推移閉包を閉じたら、D2/Terminalの実証人を用いて元候補を厳格・独立・公理監査・読戻しする。

## 中央X.2と一般G9

中央：同じ元回転・二色で作用素の逆T²と固有分解を受理。
一つの実物理所有者枠Jで、通常・例外の両方の普通列・差商列の射影独立性を受理
（selected_physical_77_stripes0412）。原ロスターのLiteralDonor.y読み戻し、
全区間の元行列階数、真正H0・Hall・Radoの全受信先消費は未供給。
X.3/X.4の大量算術は起動していない。

G9：外側切片の元列支持と、同じ二切片の実所有者腕・δ≠0での二列の消滅を受理。
t=4,5の原ラベル配置と同じ占有チャートでの厳密な実費用下界を受理。
橋は一回計上し、階数2での橋寄与は3。外部の実Step B配分から全受信先への適用、
各対の正規化全射性、復帰後の同じ原環での非零条件の積、全体のhzeroは未供給。
旧全橋同時δ=0で独立とする経路は再開していない。
新しい一般領域の無条件GridSpan・公式切断なし。

CHECKPOINTS.tsvはこの回の各最大5モジュールの遠隔読戻し済みバッチ。
Operations/restore_checkpoints.py は既存の正規スクリプトの対象Continuationだけを切替。
Toolchain・guard・現在のsource/strict/K付きmanifestは既存固定ルートに従い、再演なし。
