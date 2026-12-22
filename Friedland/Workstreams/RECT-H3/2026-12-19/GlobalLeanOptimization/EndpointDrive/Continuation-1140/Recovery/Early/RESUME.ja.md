# Early/Third 11:40 原閉包の再開点
基準8b2c21c2064c404a350c94c470ba198d4af5c85a。前回受理物を再検証せず、
原の厳格・独立・名前付き監査および許容3公理を維持。
今回の新規受理物は EARLY-1140-* の最大5件のバッチ、BATCH.json、
環境票、Dispatchの原入力SHAと順序で照合する。
単一rootディスパッチのみ起動。投入→起動時間は依存待ちも含み、
共有ロック待ち、保持、strict/監査/Kとは別。イベント和は壁時計ではない。
投入→起動はディスパッチャが記録した現ticketの時刻を基準とする。
ORDERED-IMPORTSのファイル存在は受理判定ではない。名前付き監査・Kの
両相受理票とdispatch結果が揃ったものに限って受理を数える。

GATE-PROFILE.tsv の候補数は4つの入口に共通の祖先を含むため加算しない。
FRONTIER.tsv は最新受理の続き。EXACT-CHAIN.tsv は開始時に確認した
ThirdGridReceiptBridgeNext までの32件の元ソース・直接依存ピン。
ARCHIVE-INDEX.ja.md の既存アーカイブ走査では原オブジェクトを新規回収
できなかった。正規ソースと既受理の選択順を使用し、別名/代替版を採用しない。

ThirdGridGeometryNext は受理済み ThirdGridGeometryGlueNext と
EarlyCanonicalPurePhysical101 に依存。後者の直接の3入力は
EarlyPurePlanCompletion100、EarlyPositiveTicketOrigin99、EarlyTicketLadderOrigin100。
元の実幾何を供給した後に ThirdGridReceiptBridgeNext を閉じる。
旧splitのA18B2小消費は1034の隔離結果のまま。旧387、Wing4、223の
個別数値を再判定しない。新規の公式除外には、P38本体の厳格/K/監査を別途要する。

今回の公開保存はSeals/early-*.tar.gzで同じ受理物を一括保管。旧個別封印を複製しない。対応はCHECKPOINTS.tsv/METRICS.tsv。
