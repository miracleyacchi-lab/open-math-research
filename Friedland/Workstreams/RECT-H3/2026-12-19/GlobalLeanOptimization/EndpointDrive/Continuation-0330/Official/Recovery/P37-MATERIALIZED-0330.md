# P37復元の追加到達点（Lean再実行なし）

先行調査 P37-PINS.md を追跡した後、以下の公開済みアーカイブをすべて連結／ダイジェスト照合して展開した。既受理オブジェクトの復元であり、新規の証明受理ではない。
固定取得元は基準37262c215f3609d7df60dfcd04c972099412ed9e。

- 0203 GF5-42566-Grid0203 parts00–15（SHA-256 24942ad7115f4b8ca39970b3911f87acb20a0348ee0581440d3bb24a44d73ab6）。GF5ShardF42566Grid本体が存在。
- 0203 G29-all25-objects parts00–33（SHA-256 d8e38cf33bcc046b05c7200afc20545114ac312a81f4af9c978d2945b3290121）。CyclicAllLiteralRoot0134本体を含む。
- 0203 G29-all25-receipts 単体（SHA-256 c3601c78343574edeeac496f75ca7fb74cc6b0fb4c379d92f5313316bb29fb5f）。
- 0027 BAND-0027 parts00–13（SHA-256 fada9252ddfaab58cad435e1c2448d55b0533f39db67b4c34cfb8d2efbd6ac5a）。BandLowerGridComplete0027本体が存在。
- 0005 General-0005 parts00–04（SHA-256 4e8bedba5533affb5aed10f3881257d9eafb4e837a1b025f95d7066abf155c99）。OfficialD2FirstPressure0005、D2ExactP320005と実パック部品。
- 0027 General-0027 単体（SHA-256 0806ee16926df9ebd783c3bbeadeee3e38c47df090fe0a4b865cea7f47a68618）。OfficialD2SecondPressure0005を回収。
- 0907 Replay/Case3aLow/Case3aLowRoute.olean.gz を展開し、0907 Verified/Case3aLow/receipt.json
  のオブジェクトSHA-256 ca174a022e78ea65314d1429d4615b9c5e53ef96ae70f3a2d93466b9c7e8d4b0 と一致。
  直下 Case3aScope0848.olean（3c37e34401639d63948bf9c129beb4c27235d6591dc2fb9bf3070d3a4f1e42eb）
  を含めた旧探索面の閉包は未確定。

P37オブジェクトの保存・読戻しとP37の推移import閉包が完全に再構成できたことを区別する。
旧K末尾の merged-k-regular の正規ピン、過去のScope・Coverageの影を含めて再探索が必要。
P38は42772側の無条件GridSpanと旧輸送閉包が両方揃ってから、厳格／独立で消費する。
旧G29の残差テープは再実行していない。
