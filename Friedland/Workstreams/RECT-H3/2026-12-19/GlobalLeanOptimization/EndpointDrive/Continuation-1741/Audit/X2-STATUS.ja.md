# X.2 同じ実 owner raw assignment / 1741

固定補完 `x2_cotype_fixed_source_completion1616`、元星の実列と同じ
Out 前像の `x2_cotype_fixed_marked_source1616`、実 ambient quotient
`cotype_neighbor_quot1702` を凍結し、再走しない。
1702 の単一 FixedSourceSlots は strict 22.070秒/2,518,652 KiB、
診断なし exit124、独立未実施。条件変更・大きい手順の再試行は行わない。

1. SlotDefinition は、元 slope/speed/z/W/W′/WC/anchor をそのまま
   入れ、補完 RO/RR だけを供給する literal t0 を定義。
   `x2_cotype_literal_source_slots1741` はその source が固定 e の
   同じ行列そのものであることを証明する候補。
2. SourceBlocks は accepted FixedMarked を直接消費し、上記行列の
   det≠0・元 head の W 所属・元 Out の所属を依存 Slot の展開前に
   証明する候補。両者を通常共有キューに投入。
3. FixedSourceSlots は両受理票の後だけ投入し、同じ record への文字通りの
   読戻しを合成。FixedOwnerSplit は既受理の target admission を使い
   元 J を固定したまま X/Y/Z 係数を構築する。新しい J や e は選ばない。
4. FixedCommon で全 owner を一つの ambient x に配置する予定。
   原 (77) 全体、同一物理の protected g,p、H0/Hall 同時非零と
   真の M,d,L の h0/hRead は依然未供給。局所 accepted と無条件 GridSpan
   や公式切断を混同しない。現在新規公式切断なし。

SlotDefinition 受理済み：厳格4.543秒/2,348,628 KiB、監査4.257秒/2,319,724 KiB、
独立13.924秒/2,028,056 KiB、標準3公理。olean SHA256
765e945a30dab9920d11cfae0400db9771c3923f40616eba610f4c3dc5385ae1。
SourceBlocks r1 は厳格22.058秒で停止。r2 の短くした版は
`cotypeBasicLift1444` の import 欠落を明示（90,000 heartbeats 診断、Kなし）。
r3 は定義元 `X2CotypeFullOutOrbit1444` を足した際、その既受理の推移
`X2CotypeTargetAction1419` の検索パスが欠落。r4 は r3 と同じ source SHA のまま
受理済み Target パスだけ追加、K未実施。証明範囲・資源上限は変更なし。

r4 の source を型検査できた段階で、一次独立仮定の
`cotypeBasicLift1444 WB` は codomain を持たず、非basic の型 T を推論
できないことを確認。r5 は同じ物理ラベル T を明示（新仮定なし）。
合成側も元 owner の同じ T、全 owner 側は元 `Q u ⊕ T u` を明示する。

SourceBlocks r5 許容3公理で受理。厳格4.213秒/2,416,860 KiB、
監査3.757秒/2,386,768 KiB、独立12.594秒/2,091,112 KiB。
olean SHA256 ed0eba05e4f2cd506ffa486563919d238493a4f0f0373ff69fd889485fcd17a1。
FixedSourceSlots の受理済み二部を渡す合成を単一キューへ投入。

FixedSourceSlots の合成受理済み。厳格4.736秒/2,419,400 KiB、
監査4.319秒/2,388,504 KiB、独立14.230秒/2,092,656 KiB、許容3公理。
olean SHA256 15329a58bc4ec8e503cdc918c9e8a44bc8b0936971f42bdfca918536c9299e3c。
同一の物理 t0 で det・実 W/Out 所属・全元座標を供給済み。
FixedOwner は同 t0 を変更せず target 係数だけ admission により供給する次の消費。

FixedOwnerSplit 受理済み。厳格5.337秒/2,437,068 KiB、監査4.291秒/2,397,352 KiB、
許容3公理、独立出口0。olean SHA256
e07c1814cb6d39b0033b8ac926a328ef7de5e0ab2c901e2031157936a54a9e5d。
既定 e と元物理 J を保持し、source 補完と真の ambient Next/Out/Own の
target 係数のみ選ぶ。全物理フィールドの投影も同じ。
次に FixedCommon を実消費として投入済み。全 Guard の非空は未達。

FixedCommon r1 は厳格22.086秒/2,809,748 KiB時間切れ、独立未実施。
非基本ラベル型を推論できない一次独立仮定に元の `E:=Q u⊕T u` を明示し、
`FixedMarkCoordinates` の一つの実証明で元 W の span から W′/WC
係数を構成する。実 W′ 列の同じ物理 zero-lift 読戻しもまとめる。
`FixedCommonR2` はこの係数を accepted FixedOwner に実消費する。
構成・元ラベル・元物理配置・Guard 条件を弱めない。r2 は叶の受理後に投入。

FixedMarkCoordinates は受理済み。厳格4.186秒/2,415,496 KiB、
独立13.008秒/2,091,744 KiB、許容3公理。olean SHA256
538bad92b07af2de8feecf6548ad152e0906c854c385ec2b7d3496242194d4ba。
FixedCommonR2 を投入（同一元記録の合成、まだ未受理）。

FixedCommonR2 は厳格5.727秒/2,441,900 KiB、Sigma raw 添字 q の型推論錯誤
のみで停止（Kなし）。Raw/Nxt/O/M を明示して t′ : Raw→K とした R3 は受理済み。
厳格5.780秒/2,460,616 KiB、監査4.561秒/2,401,908 KiB、
独立15.451秒/2,112,020 KiB、許容3公理。olean SHA256
14dab36ba028d02891298156fb50442564fe843628660791eedc7b8bb24cbd21。
`x2_cotype_fixed_common_seed1616` は、条件に載る同一実レコード A と x
に対し、同じ固定 raw 型で `t∘Sum.inl=x`、`chart(t)=encodeNative0245 A`、
真の `cotypeNativeGuard1444 … t` を同時に返す。全実入力なしで hG と数えない。

実入力の前段：`Retained77` の旧失敗は X2NearFirstFactorRoster1237 の
検索パス欠落のみ。元 (77) と同じ合格 Join の依存順を足した同一 source を
投入した。対称な `ThirdSeedR4` は元 g,p の zTop=id を、元第三基底の
`Pi.single` の有限和で証明する候補。合格済み NeighborQuot は同じ x に
対し `Pnext := fun x u => cotypeNeighborQuot1702 x (next u)` の
ker = original Next を供給可能。

hG にまだ必要な具体入力：
- 一つの原 (77) 証人の cotype x、元 y 全 owner table（補償保持）と
  実 W/Out 交差次元・disjoint。固定 `OC=Fin(dim Out−#WP)`、
  `EC=Fin(#F−#W−dim Out)`、固定 e の幅・各原ラベル照合。
- A の文字通りの W/W′ と、その (77) が返す WC の実基底・基本台。
  `Wspace=map basicLift(span(range A.w))`、同じ Next/Out への ker、
  元 Dstar·WP の同じ Out 所属と両元枠の一次独立。
- 同じ A の元 g の yTop、g,p の zTop 及び基本・追加の傾き/anchor ガード。
  所有者 (77) と別の H0 用実点をつなぐ場合も、固定 e の同じ原 raw 環上で
  非零評価を読み戻す。元標点を独立に貼って一つの A と呼ばない。
- 後段 H0/Hall の共通非零、真の M,d,L の h0/hRead、公式 GridSpan。

Retained77 は元 source 無変更で受理済み。厳格7.053秒/3,144,932 KiB、
監査5.327秒/3,102,060 KiB、独立14.385秒/2,708,460 KiB、
許容3公理。実 (77) の全 owner cotype x と literal y/補償を同時に
選び、全 U 次元・交差次元・同じ x での disjoint を保持。
上記 hG 残りの第1項の x/y/cotype 部分は解決。固定 raw complement 次元、
同じ W′/WC の basis、元 A と正規化 pivot の最終消費は未達。
ThirdSeed r4 は proof と標準3公理まで成立したが unused section Fintype J₀、
unused simp argument の二 lint で厳格停止（4.914秒、Kなし）。
r5 はその二点削除のみ。

Retained77 olean SHA256
9e5ed40b348d4ff735fb7011b01e71d502aab603ffd30bc19da1a3388e9678b3。
ThirdSeed r5 は定理本体まで成立、単一 goal の `<;> rfl` 2箇所の
style lint のみ（5.155秒、Kなし）。r6 は `rfl` を別行にしただけ。

次の直接実装（新規一般インターフェース不要）：
1. Retained77 の出力 `J_u=(U u).subtype.comp (F u)` と
   `nativeFullY0203 A.donor u` を同じ元 y の線形結合として同一化する。
   これで range と単射、元 Next/Out の ker を供給。Ospace はその Out ker
   そのもの、hDis は単射 J_u による同じ二交差の引戻し。
2. `finrank Ospace = m_u+m_out−b` は J_u が ker→U∩Out に制限同型
   となるため。これと `#WP≤dim Ospace` で固定 OC の dim を供給する。
   元 `WC=(77).WC` も `Wp⊔WC=W` と disjoint から固定次元
   `#W−#WP` の実基底で読む。EC/e は元 F の有限基数に沿って先に固定可能。
3. `SY` は g の同じ J_g と `cotypeNeighborQuot1702 x g` を
   既受理 `x2_actual_receiver_quot_read1521` へ渡す。
   SZ は元 g,p ラベルの第三座標を持つ直接 seed。全傾き/anchor を
   同じ表 A で供給して NativePivotGuard を構成。
4. 以上を accepted FixedCommonR3 に実消費する。部分証拠を集めただけでは
   hG の無条件非空も Generic guard も主張しない。

ThirdSeedR6 は厳格・監査・独立受理、許容3公理。厳格/監査 wall=4.418 peakKiB=2424540 exit=0、wall=3.937 peakKiB=2386548 exit=0、独立 wall=13.218 peakKiB=2092076 exit=0。
olean SHA256 7b7ecfc9cda8ed0347b3315dd89607d2572d8f9be73b5f95c341cb9314b4f793。元 g,p の初期 seed の zTop=id を供給し、同じ y と保護外 z を保持。
