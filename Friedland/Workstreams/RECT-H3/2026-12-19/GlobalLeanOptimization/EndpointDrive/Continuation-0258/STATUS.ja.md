# 長方形H3 2026-12-23 02:58開始分
基準 ca13d604a01c59ba6138b5693e384975df3b8b98、研究ブランチ research/rect-h3-global-lean-plan-20261219。第4版・統合稿・V24・既受理原本保持。公式提出・PRなし。
## 公式根・成果の区別
基準公式根は P26 `RectangularH3.Backwards107.official_after_lower_odd_boundary0225 : H3Exact ↔ Ends scopeAfterLowerOddBoundary0225` 。旧source fbd19902a7770973d83851f712ea1880ca02b5d906bb5452a4ee964bf43aae1c、native/fresh object 804f779506875380f54b10317f841cf218face5c20ba731c3d734fc5f13faa1d。既存89 cut、6893 mains/11715 companions。今回1 cut（下記確定P27）、全域閉鎖13葉中0、H3Exact未証明。
新しい正式な証明義務同値 `official_p26_iff_all_rank_tops0258 : H3Exact ↔ P26AllRankTopInputs0258` が strict3.652s/audit2.774s/K4.018s・標準3で受理。全域の臨界階数区間をその真の右端のみへ整理、89祖先条件を保持。元P26を実消費しているが全入力は未供給。小欠損のe添字同値も受理。元Capを一般に削除しない。
無条件GridSpan新一般化：t4両奇 a≥9, a≤b, b>2a²−a, c=L+4 の `grid_odd_t4_max_low_axis0258`、より狭いa≥17の `grid_odd_t4_max_symbolic0258`。前者が強い。元PureNumericRosterの真の物理消費、既祖先Hitに含まれるため公式新規領域増分は0。外部数値・条件付き証明と区別。
## BAND91/E
BAND91(13,13,91;134) は全42/42窓、4/4終端、無条件GridSpan、singletonValid、P26実liveを固定。旧61carrier・8178宣言は再計算なし。今回のEはBAND95(13,13,95;135)旧祖先証明の再配線である。
D union監査：共有3662 mains(標準3644+研究18),10932 companions; P26-only3112(標準261+研究2851),783 companions; BAND91-only163（61 compact 30613488B、102 retained 9761816B）。102全部の置換でも後者は小さい。BAND95独占368 old mains 77501960B（標準・companionsなし）・34 outside descendantsの参照はただ一つ `grid_13_13_95_lower0027`。型・値の逆到達で7565/7968 decl, 577 external const/14 boundary module。旧object SHA368/368 archive custody、365/368四点受理票照合、残3は原exact objectを確認したが同梱受理票なし。新再生は全て真正kernel addDecl+独立同Lean kernel replay。最初の実試験15 decl、2159696→213408B、strict2.045s/audit1.801s/K2.337s。後続の22/17秒停止は実run_cmd境界で分割し未受理だけ試験。E全体完了・header-only・final strict/audit/K・freshはまだ未実施。D以前の3432908KiB exit134は旧失敗として維持。圧縮byteからRSS改善を推定しない。
## 中央 / early / 小欠損 / 全体
Audit/CENTRAL-STATUS.ja.md、Audit/P26-RESIDUAL-DELTA.ja.md、Audit/SMALLDEFICIT-STATUS.ja.md と受理ソースを参照。中央の本物の入力・補空間・同一raw selected block・row分母を供給。全Hall、実行列、GridSpan未達。earlyのt4一般化と実(7,9,14;32)P26 liveを受理。外部F2検査を実Lean反射器に接続し9 shard全部882行と健全性合成を受理。無条件 RectangularH3.Noncyclic79140258.grid_7914 : GridSpan 7 9 14 32。公式切断の成否は末尾の確定結果を参照。小欠損では上端飽和とLの倍数は旧Matchingにより既除外、真右端の下端飽和はa=5, b≥10, c=b+1 の必要条件まで。非飽和・下端a5の実幾何不足。13葉の実入力は未供給。
## 保存・検証
下記の実集計、Operations/METRICSではなくルート METRICS.tsv, CHECKPOINTS.tsv, Operations/MEASURED-SUMMARY.txt。全受理source/object/log/input/receiptはSeals（最大3件束）、分割のSHA256を確認。旧P26 rootは再計算せず、既存exact archiveを祖先SHAで保持。新P27 freshは下記のとおり同一SHAで合格。失敗・未起動・条件付き・旧再生を区別する。候補E再開はOperations/E95-RESUME-0258.tar.gz分割、E95-PROGRESS.tsvとE95-STATS.txt。

## 最終確定：新公式根 P27
`RectangularH3.Backwards107.official_after_noncyclic7914_0258 : H3Exact ↔ Ends scopeAfterNoncyclic79140258`、
`scopeAfterNoncyclic79140258 = afterHit scopeAfterLowerOddBoundary0225 noncyclic7914Hit0258`、`noncyclic7914Hit0258 a b c := a=7 ∧ b=9 ∧ c=14`。
実P26の残存点 (7,9,14;32) を真に消費、90祖先Valid。新規公式cut1。旧P26のすべてのcutを保持。c=L=14 の両奇下側の固定点であり一般下側全域ではない。
原source f42411ece473fd6617f51215bf745a627e3fc2daa8d3ce2463bed3f6fc7a2f1a。
native strict2.448s/3421340KiB、audit2.492s/3387588KiB、K4.320s/3068844KiB、全exit0。空の選択環境からD26の実provider＋14追加をSHAで復元：6788 mains（圧縮済みD26親6774＋14）、11715 companions、frontier0。fresh strict2.550s/3422956KiB、audit2.093s/3389656KiB、K2.753s/3071924KiB。両object同一SHA256 66794bc9af1436b972768b2a9f6549059303d79b645d0f104bae2e527997318f。許容3公理のみ。選択manifestの親stem不足という診断失敗を保存し、同一P26 root SHAと検査済み旧headerで修正してから実再生。別機械のツールチェーン再構築ではない。
P27 exact deltaのSHA256 88552b8cbe5a557b754f4af1c1c146d359f05f2918b58470e257edea5ca7c605（OfficialReplay/P27-EXACT-DELTA.tar.gz 分割）。P26 AllRankTopの等価型はそのまま有用。P27 90 cut版の端点型は今回まだ未合成。次回は新P27を最終起点、89→90の正確な祖先回収を追加する。旧BAND候補EはD/P26からの監査であり、新P27への累積合成を行う必要。既証明のBAND物理91は再計算しない。
