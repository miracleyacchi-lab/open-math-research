# 0412 一般G9 — 実二切片の列支持と非零δによる戻し

原典は bc1d81d8fc7d682cf829aa767a37f898dbeffad2 の Friedland/Workstreams/RECT-H3/2026-12-15/all-equality-layers/PROOF.md G9 Step B/C、特に行34–43と53。複数橋を同時δ=0にしない。03:30で受理した実ラベル断面を保存したまま、二切片の外からの行項を落としてよい根拠と、非零δで加えた列が元列の帰結であることを厳格化した。

## 新規受理
- ThirdG9LiteralPairSupport0412: g9_literal_old_arm_read0412 は元の ProjectedTangent.tangentMatrix の三腕と新しく明示した同じ添字の係数が文字通り等しい。g9_literal_support_read0412 は物理 group/extra と元 l,k,rev の列から対象外の物理成分が零と証明。g9_literal_block_conormal0412 は元全切片の消滅式を、許された元列だけで実受信者対／単独切片に制限する。一般に全行列を単に行射影したものを採用しない。Strict 3.944s/3,083,956 KiB、別監査1.901s、K2.718s/2,674,776 KiB、待機0.006s、保持8.694s。
- ThirdG9PairDividedColumns0412: g9_pair_actual_divided_columns0412 は同一の元元列（自分の元所有者 α の第二腕、β の第一腕、移動 i の P/Q 対角）を仮定に持つ。実 x_i=xα+δv,y_i=yβ+δw,δ≠0 の下で、二つの局所追加列の消滅を真の受信者対の原行で導く。別の行列又は部外切片の式は使用しない。Strict 2.818s/3,092,500 KiB、別監査2.313s、K3.229s/2,675,396 KiB、待機8.004s、保持8.498s。
- 合計2受理。全宣言を許容3公理で別audit。既合格再検証なし。guard 5回中3回は構文・simp linter修正の診断。既合格の停止箇所を上限変更で回避しない。

## 未完と固定回収
- ThirdG9OriginalRawBlocks0412.lean は単独・対の元列を同一の未移動原 x/y 多項式環に載せ、元の Contact.simultaneous_surjective を実際の局所原列に接続する草稿。ContactOpen の実受理oleanと旧加重原列consumerの依存が未復元。未起動・未監査。
- 隣の G9Recovery は 7394aafccbcf02e1f36fe018663db9f9ce351ae0, Continuation-1104/Replay/ThirdG9/objects.tar.gz (Git blob 2bdb5343206052493bf07b04646f55b624a6c819) を読み、旧 ThirdG9LiteralStarMatrix1104.olean 固定SHA1e788626e180405ced2fbbd7c60f4326cb1268c608f148852b124b2a49dfebdd に一致することを確認したもの。古い受理の再走ではない。ThirdG9PhysicalGridTransport.olean / ContactOpen.olean は別途不足。未復元closureを受理済みと数えない。
- 残る数学入力は原 Step B 完全 bin/星配分から当該 sel/extra とclean rosterの全受信者供給、非平坦を含む各 rank の実予算、同じ原各対のδ=0正規化全射、その局所δ≠0復帰で得た原 raw 非零小行列。全体の weighted hzero、GridSpan、公式切断は未成立（新規公式除外0）。
