# Early/Third 12:07 原閉包の再開点
基準86b2e451b3b14cb10e27b55fae3be1e835e64256。前回受理物を再検証せず、
原の厳格・独立・名前付き監査および許容3公理を維持。
復元マイルストーンとP38の元消費者起動基準は MILESTONES.tsv、P38-CONSUMER.ja.md。
今回の新規受理物は EARLY-1207-* の最大5件のバッチ、BATCH.json、
環境票、Dispatchの原入力SHAと順序で照合する。
単一rootディスパッチのみ起動。投入→起動時間は依存待ちも含み、
共有ロック待ち、保持、strict/監査/Kとは別。イベント和は壁時計ではない。
投入→起動はディスパッチャが記録した現ticketの時刻を基準とする。
ORDERED-IMPORTSのファイル存在は受理判定ではない。名前付き監査・Kの
両相受理票とdispatch結果が揃ったものに限って受理を数える。

GATE-PROFILE.tsv の候補数は4つの入口に共通の祖先を含むため加算しない。
この表は現ローカル受理下の正規ソースの残数であり、歴史バイト選択ではない。
Bridgeの残数0でも GATE-PINS.tsv が hash-mismatch ならP38入口は未解消。
ハッシュ差と隔離消費は BRIDGE-HASH-RECONCILIATION.ja.md / Isolated を参照。
FRONTIER.tsv は最新受理の続き。RESTART-TICKETS.tsv は開始時の16本の共通
元ソース、下位優先のquotas/balance/Dispatch、別系統CacheAuditの直接依存ピン。
既存アーカイブの元証拠探索と各ソースのGit blobは Continuation-1140 の
Recovery/Early/ARCHIVE-INDEX.ja.md と TOP-ENDPOINT-PINS.tsv を参照。
既受理原物を再検証せず、別名/代替版を採用しない。

ThirdGridGeometryNext は受理済み ThirdGridGeometryGlueNext と
EarlyCanonicalPurePhysical101 に依存。後者の直接の3入力は
EarlyPurePlanCompletion100、EarlyPositiveTicketOrigin99、EarlyTicketLadderOrigin100。
元の実幾何を供給した後に ThirdGridReceiptBridgeNext を閉じる。
旧splitのA18B2小消費は1034の隔離結果のまま。旧387、Wing4、223の
個別数値を再判定しない。新規の公式除外には、P38本体の厳格/K/監査を別途要する。
