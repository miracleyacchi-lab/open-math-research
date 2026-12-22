# P38：10:57再開
基準 8b83ce6ee11fbbb11663cd1a94f751628792b1e1。
正規 P37: RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
H3Exact ↔ Ends scopeAfterG29D2425660203。
Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)。
P38の原ソースを変更しない。Continuation-0857/OfficialReplay/OfficialD242772AfterP370203.lean、
SHA-256 01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2。
二入力 OfficialD2AfterG290203、GF5ShardF42772Grid。後者の既受理オブジェクト
ffaf01477828a3f954206fe59ca77a85eade53b77df117e58342c23fea3670d1 はハッシュ照合だけ。
 
FinalUnionは原InspectHeader.lean をガード内で使ったヘッダ選択。SELECTEDは証跡で、再開用検索パス表ではない。旧1034の依存表と、今回の新しい原ソース＋受理オブジェクト（SealsのBATCH.json内のSHA）を比較し、別snapshotへ追加。閉包の各ハッシュを確認し後段run-closed.shは完備時だけ。
 
P38本体を起動していないため、P38-audit-targets.txt の3宣言は未受理。この未起動をメモリ不足と呼ばない。P38が予定通り消費された場合のみ、旧Scope+Capに対する残存固定点 (4,27,72;77) の切断と第2欠損層の空性を宣言できる。空性の宣言に外側Capは付けない。D8・BAND・G29は旧根へ実際に入ったcutを保持し、この通常継続で再調査しない。
 
早期次の共通入口は元配分の実幾何供給と旧CENTERED。回収した原配分splitは同じ定理型だけを理由に採用しない。旧A19B0集約の原オブジェクトは未回収。A16の5幅の個別再生で代替しない。固定候補をUIのエラーから推定せず、P37/P38双方の同名候補とハッシュを照合する。
