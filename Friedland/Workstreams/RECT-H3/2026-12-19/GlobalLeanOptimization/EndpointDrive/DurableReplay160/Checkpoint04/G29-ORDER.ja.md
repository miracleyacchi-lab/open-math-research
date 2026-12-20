# G29 復旧・実行順（固定 (25,47,75;608)）
- 元証跡保存済み: 行0–63。行64–127は接続切断前に厳格＋独立PASSを観測したが元ログ／olean未回収。観測と原データを分ける。
- RECEIPT1 は復元ソースの import DAG のみ順番に再生成し、Receipt1 だけ厳格＋独立で再取得。Receipt0 を実行禁止。復元した依存の単なる olean 再生成は新規合格件数に数えない。共有 h3-recovery-tools/lean.lock、MemAvailable 4,450,000 KiB、各130秒、Lean -j1/-M3350。
- LEFT128PLUS は Receipt2–16（行128–1040）。Words0All→最初8時点の物理接続には保存済みReceipt0の実際の import 成果物が必要。搬入できない間は無断で再実行しない。
- 残り7銀行は (0,1)右 → (2,3)左右 → (4,5)左右 → (6,7)左右。SHA一致したA0アンカー、各Tail→Words→Exec→RangeJoin→≤32行の独立チェック→WordsAll。pending-physical は未合格ソースで、現行左キューは変更なし。
- 幾何側: 元ロスター／第三支え／所有腕 → 左右Peel/Holesと共有2×2 → 両残差行列式非零 → 局所物理全射 → SmallExactTails → 固定GridSpan。
- 時間側は保存BATCH-MANIFEST順。行・観測テープ、初期／末尾一致、Krylov–Bézoutを接続して各bankのG29ExactTemporalDet。新規検証と旧合格は分けて数える。元から受理済み34ブロックに再検証ジョブを追加しない。

永続復旧記録 f53971ab1fb63b1fcaaa3605ed757259f932583f には観測メモと復元コードがあり、失われたReceipt1の元実行ログは含まれていない。restore_anchors.py は8アンカーを保存源SHAと一致させる。restore_temporal_sources.py は各銀行の保存manifest順を変えず、要求した分だけ数値Leanソースを元SHAで復元する（Lean検証なし）。
G29Small01Words0AllArchived / G29Temporal01LActual8Archived は、Receipt0のoleanがない間も残りの接続だけ検証できるよう、保存済み先頭64行を明示的な引数にした復旧用ドラフト。新規公理ではなく、無条件合格でもない。
