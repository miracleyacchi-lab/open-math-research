# Early / Third 10:12 旧保管物の回収
基準 ecfcd0775eaab08dfb6f7e780bcee5ef42252e56。Git の固定パス・blob は archive-pins.tsv、
endpoint-receipts-pins.tsv、verified-new03-pins.tsv。各 part を blob 照合の後に番号順連結。
圧縮物・内部受理票・内部メンバーの SHA-256 を検査し、Lean は再走していない。
原 archive バイトは既存 Git に保持済みで、再アップロードしない。

- ThirdFiniteAllocationGridResidualNext の archive receipt は同じ Git 上の
  ActualCompletion/Verified の receipt.json とバイト一致。原ソースの SHA-256
  3d10c4a27e94d9f44654a9dcba1c8ff7d98715bdf81d1ae7894b61cc9f092923 は
  0453 ThirdClosure の固定ソースと一致。原 olean は
  6233b81d58db7bbb3da119b4913fa3707f34cc0b2ef4abe32152d7fc27859fa8。
  受理済み原物の回収であり、このターンに元 consumer を検証したわけではない。
  元 import にはまだ ThirdAllocationPacketDispatchNext と他の A17–A29 が必要。
- Verified-Units 3 archive から A17B0 split 版とその4残余入力、A17B1Residual0 の計6原物も回収。
  ThirdNumericAllocationPilotNext は 0453 の既選択と同一 SHA で重複コピーしない。
  A17B0 の archive 版と 0453 AllocationCustody の平坦版は別原ソース。4分割の
  全8配分データの順序と重複、および receipt 定理のソース上の型は一致したが、
  元 consumer 受理票は個々の archived import をハッシュで列挙していない。
  したがって別版の暗黙置換はせず、同一閉包での正規選択・消費の検証前は候補を隔離する。
- ThirdGridFirst8Actual も同 archive に名前はあるが、補助入力の全保管を同時に確認できず、
  この回収台帳の数に含めない。既存任務外の BAND/SIX_ONE は再計算も選択もしない。

追記：PhysicalContinuation01/02 の Verified-New.tar.zst と Verified-New-02.tar.zst
全21片も Git blob を照合して連結した（verified-new0102-pins.tsv、
VERIFIED-NEW0102-AUDIT.tsv）。A17B0/B1/B2/B3・A18B0/B1/B2 の7件の
主モジュールが揃い、A19B0 の4分割も揃ったが A19B0本体は未回収。
7主モジュールで、各残余ログの連結配分データを平坦ソースと比較し、順序・
重複を含む全行、および公開 receipt 宣言の型のソース表現が一致した
（ALL-ALLOCATION-RECONCILIATION.tsv）。これは旧消費定理の入力 SHA を
決める証拠でもカーネル再検証でもない。

再確認対象の原オブジェクトは37件（数字側の既選択 ThirdNumericAllocationPilotNext を除く）。
OLD consumer の原 SHA が確定した1件と、同一データだが split 版の入力群36件を
区別し、全体を P38 直接先端の減少や新規厳格/K合格に数えない。
