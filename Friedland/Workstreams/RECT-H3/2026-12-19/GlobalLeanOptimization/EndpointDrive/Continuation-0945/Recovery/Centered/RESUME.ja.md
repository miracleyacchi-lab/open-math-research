# A16 に至る旧 CENTERED 入力の原バイト回収
固定基準 27f7b3658402cfa45a2f6b56fb176a04193a0f7e に既に存在する
PaperV4EvidenceAudit/Continuation-02/Implementation-08/CENTERED の7分割アーカイブを
FOUR-WIDTHS-GIT-PARTS.tsv の Git blob で全7片を照合し、その名前順に連結した。
連結アーカイブ SHA-256:
70783f3f3f0e416181081ffe1de8e2f7ca6dab4802db95e56100d853aad2869e
元バイトは同じ履歴にあるため再アップロードしていない。

オブジェクト4件は内部ハッシュおよび
OfficialReplay/CENTERED-0115-ORIGINAL-RECEIPT.json の元消費側の入力SHAに一致した。
共通の CenteredPairedBandHelpers も元アーカイブの内部ハッシュ一致。
5件とも再評価・再ビルドしていない。
ただし BandHelpers → CenteredLiteralPlanBands → CenteredPaintRunReceipt →
CenteredPhysicalTicketRead / CenteredSamePlanRunGate の推移閉包は未復旧。
CenteredPaired25_26_80Selection と 42_73/42_74、元 A15 cut も別の未完入力。

源泉となる CenteredLiteralPlanBands/CenteredPaintRunReceipt などの原ソースは、
SOURCE-ARCHIVE-GIT-PINS.tsv の centered-singleton-restore-and-run.tar.gz
（SHA-256 17126acd2fc2ef047deb81a58bf1958a7159fb420f336316b540fec0c6f3bff5）
に存在する。このアーカイブに .olean は入っていない。
A16 第一〜第五の ThinA16 5葉はすべて ThirdGridReceiptBridgeNext を共通に使う。
二つの支流が張るため、幅ごとの再検証を先に行っても A16 の定理は起動可能にならない。
