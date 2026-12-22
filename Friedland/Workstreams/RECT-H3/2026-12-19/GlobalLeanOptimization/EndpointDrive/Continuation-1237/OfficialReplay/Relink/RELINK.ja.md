# P38 正規再リンク試験（1207基準）

別配線は原オブジェクトを差し替えない。Scope/Cap/Ends/Valid の新しい
モジュール境界では、旧 ThirdOfficialAfterRestored387Ends と同じ定義本体および
証明を使用する。その旧モジュールを同時にロードして同名宣言を二重に生成しては
ならない。finiteNegative387 の実証明は別の対になる消費モジュールに残した。

## この試験で消費された実入力

- P38ScopeInterfaceRelink1237 は Plateau のみを直接 import。研究側の厳密な四原
  オブジェクトは Plateau / Target / Coverage / GridBase。元 Scope/Cap/Ends/Valid、
  all_iff_ends、official_iff_ends、afterHit_iff を別の検証可能な境界に置いた。
- P38D2ValidRelink1237 は新しい Scope 境界と受理済み
  GF5ShardF42772Grid から
  RectangularH3.Backwards107.valid_fixed_d2_42772_0203 :
  Valid fixedD242772Hit0203 を実証明。新しい境界を除く167研究オブジェクトは
  1207のP38選択と全てバイト一致。固定端点の再検証はしていない。
- ThirdWingThinA17Part00Relink1237 は受理済み別版
  ThirdGridReceiptBridgeNext (fe118b1a…) を消費し、17/28/46、17/32/50、17/34/52 の
  元と同じ三つの型を新モジュール境界に再リンク。歴史版1cdd4fb8…への一致ではない。
  元ソース Git blob 4e2496f8e38d9723f9afbef615affe0edddc8970。
- ThirdWingA17FirstValidRelink1237 は上記三証人と新Scope境界を実際に合成し、
  RectangularH3.Backwards107.valid_third_wing_a17_first_0910 :
  Valid thirdWingA17FirstHit0910 を供給。元A17 cut ソース Git blob
  a73bf1e9620e3dcbd8baa3c03a122191d07bdec8 の前半のみを切り出した。
  公式 cut は後半の別ファイル（未実行）であり、現在のP37からの新規除外はない。

## 確定した境界

- 元P38の第二定理が必要とするP37側の証明は
  official_after_g29_and_d2_42566_0203。第三定理が必要とするP37側の証明は
  p37_second_remaining_0203.mp。第三定理の hp.2.1 が祖先Capを供給し、
  追加の外部Cap引数はない。端点Validだけの成功を、第二・第三定理やP38本体の
  起動として扱わない。
- 通常のimportではこの二宣言だけ取り出せないため、P37全閉包の復元または完全な
  代替P37消費経路が必要。1207選択の観測グラフ上、18先端の逆到達は、
  元P38消費側自身を含む150頂点（既選択131、未解決18、根1）。Earlyの既知別版
  三入力の逆到達は86頂点。先端の向こう側の未発見辺はこの数に含まない。
- A17公式 cut の次の停止点は Case3aRootReduction0848。実際に消費するのは
  official_after_third_wing_a16_fifth_ends_0828 で、対応ブランチの旧オブジェクト
  は未選択。A17のValidをP37と称しない。
- 旧387の ffb9bee7… と純Scope論理の分離は完了したが、実cutの検証投入は
  不可。拡張静的プローブでは273研究オブジェクト、未読ヘッダ1、到達して未取得17。
  第三ギャップの個別証明を再計算しない。未取得の内訳は
  ThirdHistoricalNegative387Next と residual A19〜A29 の16葉。
  ThirdFiniteAllocationGridResidualNext (6233b81d…) と別閉包で再受理の
  Dispatch (007f4308…) があることだけから、旧オブジェクトの混合を許可しない。
  静的プローブの候補パスは完全閉包ではない。

## 次の最短経路

1. 387の不足葉は元バイト回収を優先。別配線では、葉に同じ原Numeric providerが
   選ばれることを確定し、Bridgeに依存する最小の集約consumerだけ再リンクする。
2. 387 cut と A16 側の閉包供給を別に検証。Case3aRootReduction と A17 cut を
   既存の引数のまま結合し、変更された逆到達頂点だけを根まで再リンクする。
3. 同じ元Scope・祖先Cap・期待階数のP37実証明に対して、元P38第二・第三定理を
   実消費してから全欠損2層消滅を記録する。旧P38は未変更。

## 受理結果（厳格 / 名前付き公理監査 / 独立K）

| 新モジュール | 秒 | 厳格 / 独立K peak KiB |
| --- | --- | --- |
| P38ScopeInterfaceRelink1237 | 1.829 / 1.827 / 2.540 | 2567176 / 2237700 |
| P38D2ValidRelink1237 | 1.747 / 1.851 / 2.523 | 2604476 / 2284380 |
| ThirdWingThinA17Part00Relink1237 | 11.685 / 2.295 / 11.656 | 2698436 / 2340148 |
| ThirdWingA17FirstValidRelink1237 | 2.034 / 2.044 / 5.006 | 2645416 / 2321620 |

A17 GridSpan三型（すべて追加仮定なし）:
- RectangularH3.EarlyTransport46.wing_thin_17_28_actual : GridSpan 17 28 46 (expected 17 28 46)
- RectangularH3.EarlyTransport46.wing_thin_17_32_actual : GridSpan 17 32 50 (expected 17 32 50)
- RectangularH3.EarlyTransport46.wing_thin_17_34_actual : GridSpan 17 34 52 (expected 17 34 52)

387不足16葉の元Leanソースは固定基準コミット上の
Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/
配下の RecoveryAndFiniteCoverage/ThirdGap/RestoredAllocationBatches.tar.gz と
restored-source-sha256.tsv に所在（束Git blob b638e84841c3fda3b732ad6a61eff662ce99dad0）。
この正確な Git blob の束はソースのみ。16葉のバイナリ回収や再計算はしていない。
