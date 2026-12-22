# 長方形H3、2026-12-22 12:37 JST 継続
基準 `ababb90606d00d8e8c8b69a43c078cbec0e03f19`。第4版、統合稿、V24、既受理成果は固定。公式提出・PR・CI起動なし。
公式根は引き続き `RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203`。**H3Exact全域は未完成。新規公式除外0件。**

## 新規の無条件領域定理：一般G9の偶数費用・純広幅枝
`RectangularH3.ThirdG9.g9_even_wide_grid1237` は
`R=u+(t-q)+v*t, c=u+1+v, 6≤t, 1≤q≤t-2, (L-t+1)/2≤v, 2*t+1≤a≤b, t≤R, L+2=a+b, 4*t≤L, R+t*(L-t+1)=a*b, a*b*c≤R*(L+c), ((t-1)*(L-t))%2=0`
から `GridSpan a b c R` を返す。幾何証人・局所階数・共通配置を仮定しない。正確な型とNat演算は `Verified/G9/ThirdG9EvenWideGrid1237.lean` に保存。
- 同じ支払済みラベルを保持し、通常受信先の幅と全費用を実際の順序付き記録で証明。特殊受信先とfull ownerには同じ `assigned/star/target` と元ラベルを渡し、通常受信先の証明を追加。各局所証人を同一原raw環に置き、受理済み `g9_grid_of_literal_original_locals0857` を直接消費して全受信先の共通点・元行列・GridSpanまで到達。
- 公式接続用の `RectangularH3.Backwards107.valid_third_g9_even_wide1237 : ∀ {a b c}, Strict a b c → thirdG9EvenWideHit1237 a b c → GridSpan a b c (expected a b c)` も合格。公式削減のためには現在P37の実消費が必要。証人受理を最新Scope/Capとの交差や公式除外と混同しない。奇数費用・混合・対への拡張はしていない。
- GridSpan：厳格3.622秒・3,219,028 KiB、名前付き公理監査3.309秒、独立7.907秒・2,801,868 KiB。公式用Hit証人：厳格3.967秒・3,218,296 KiB、監査3.846秒、独立8.076秒・2,801,508 KiB。いずれも propext / Classical.choice / Quot.sound のみ。

## P38：原バイト回収と実消費の再リンク
原P38の正確な未復元先端18→17。HigherT0ProjectedCells0925 の実バイトSHAを固定ピンに照合し、旧束から回収。別に再構築したSchubert関連5件はすべて原バイト一致だが未復元先端の向こう側にあるため、この17の減少には数えない。原P38は未起動。厳格/K失敗や数学的反例ではない。詳細は `OfficialReplay/FinalUnion/P38-FRONTIER.tsv` と `Recovery/SMALLNEW.ja.md`。
- 別閉包は既存D2 GridSpanを再検査せず `RectangularH3.Backwards107.valid_fixed_d2_42772_0203 : Valid fixedD242772Hit0203` を厳格・独立で受理。旧P37の継承を含む公式同値と第二欠損層空性（追加Capなし）は未実施。A17第一群では別Bridgeから3つの元GridSpanを再リンクして同じ `valid_third_wing_a17_first_0910` を消費・合格。いずれも新規公式除外でない。
- `SharedSpineCase3aSchubertAtLiteralSupportRelink1237` は使わない PairDimension import だけを削除。元のSchubert定理型で厳格・独立に合格。旧オブジェクトとは混ぜない。HIGHER・固定Pの別先端があるためこれだけでは原公式閉包は閉じない。
- 原バイト経路は限定的に続行できる。別配線は少なくとも固定D2 Validまでの閉包を小さくできたが、全P37まで短いとは未確定。既知の150逆到達頂点は静的見積り。387の新規入力監査では、旧分類器と16葉のオブジェクトが追加の下流前提で、ソース所在は確認したが再計算せず。詳細・実測は `OfficialReplay/Relink/RELINK.ja.md`。

## 中央X.2、他の領域
物理第一腕の受信タグ、零carryでの実支持、同じマーク上での合成、通常・番号・carryのタグ付き行列のraw読戻し、全ピボットからの実補償を進めた。元の全受信先のH0階数・例外列・2人送り手・Hallの同時供給は未完。完全な `x2_ordered_physical_minor0453` の `h0/hRead` は未供給。長枝の原Horner式と随伴行列・次数区間・carry、固定H0の普通Hallを1小行列で供給する経路も検証した。中央全域GridSpanは未証明。大規模算術は起動していない。
13枝のP37監査では、中央とこのG9だけで現行P37を尽くさない。P37に残る第2欠損(4,27,72)は既存の別GridSpanで閉じる証人があるが、その公式切断はまだ無い。元Scope・祖先Capを変更していない。

再開は `OfficialReplay/RESTART.ja.md`。各封印は最大3証明、全公理・実測・ハッシュは `METRICS.tsv`、未起動/型失敗を含むキューは `Operations/TICKET-STATUS.json`。実施条件は Lean4.33.1、-j1 -M3350、warningAsError、strict22秒、独立17秒、単一共有ロック、4,450,000 KiBメモリ床。

最終保存の待ち行列は停止・ドレイン済み。厳格+独立+公理監査を受理したもの45件（証明達成率ではない）。未受理30件、事前票拒否15件、未投入4件、ハッシュ一致による既受理再利用1件。共有ガード保持合計764.580秒、外部待機イベント合計1.748秒（いずれも壁時計と区別）。同一名前空間での古い/新しい実装の混在を許可しない。

G9公式消費側のソースのみ `OfficialReplay/Pending/OfficialAfterG9EvenWide1237.lean` に保存。元P37の推移閉包不足のため未起動。中央の `X2NearNextBankExtend1237` は指定補償を保つ有効な拡張の存在まで受理。元pnラベルへの実現は別の未検証ソースであり、下位の同一実配置・全Hallを省略できない。
