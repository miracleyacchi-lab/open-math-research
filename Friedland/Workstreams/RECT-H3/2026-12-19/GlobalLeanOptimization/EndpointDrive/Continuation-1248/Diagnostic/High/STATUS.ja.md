旧ワーカーを回収した時点で新規32モジュールはStrict/K合格・2件は既存を再利用済み。Case3aValidMinimum0925Relink1159は既存と同型の無条件Valid sharedSpineCase3aHighHit0848を供給する。Strict 4.916秒 / RSS 3,381,704 KiB、独立 12.923秒 / 2,961,092 KiB。ソース・ログ・オブジェクトは全32件の元receiptとハッシュを照合しReplay/Highに封印した。

最終公式消費OfficialHighAfterD7Relink1159はStrictでinterpreter memory exception、4.475秒 / 3,470,856 KiB、exit 134。独立カーネルは未実施。完全に同じ2つのimportだけを含む診断は3.996秒 / 3,470,540 KiB、exit 134。定理本体以前の依存閉包による障害であり、定理本体の再試行は行っていない。新規公式除外なし。

実際に入力したソースヘッダの静的監査：共通4,973、供給側のみ337、公式根側のみ439。旧経路と比べ正規化閉包5,779→5,749。これはRSSではなく、2-import header診断で残る容量不足が独立に確認された。調査表ACTUAL-IMPORT-DELTA.logの各辺を今後の削減候補の判定に使用できるが、未検証の追加削減は採用していない。
