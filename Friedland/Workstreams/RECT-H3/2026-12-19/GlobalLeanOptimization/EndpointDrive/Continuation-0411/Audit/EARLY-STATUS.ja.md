# Early / grouped 04:11 継続
基準P29: RectangularH3.Backwards107.official_after_active_shift_0338 : H3Exact ↔ Ends scopeAfterActiveShift0338。P29原本を変更せず、実際のgrouped gate と非重複証人を用いる。

## 無条件の一般分割配置
- RectangularH3.Backwards107.valid_active_grouped0411 : Valid activeGroupedHit0411
- RectangularH3.Backwards107.grid_of_grouped_budget0411 {a b c r n : ℕ} (ha : 3≤a) (M : Fin a→ℕ) (d : Fin a→Fin n) (A : Fin a→Fin a→ℕ) (h : GroupedBudget0411 b c r M d A) : GridSpan a b c r
- ActiveGroupedGate0411 a b c r := ∃ M : Fin a→ℕ, ∃ n : ℕ, ∃ d : Fin a→Fin n, ∃ A : Fin a→Fin a→ℕ, GroupedBudget0411 b c r M d A.
- 全row sum、元donorの実辺Aと合法性 (i≠g∧next i≠g)、非零辺の最小物理packetサイズd(i)+1、幅index、元ownerのroom/full、実class幅、同一widthに対するQの厳密和、activeなwidth size、全slot容量、weighted配送条件を保持。groupedQuota0411 d A j g := ∑ i, if d i=j then A i g else 0。同幅の二供与者を別slot容量で重複課金しない。既受理purePlans98_of_grouped_nextとgrid_of_canonical_pure_physical_plan_active2253を実消費。幾何学的追加仮定なし。
- RectangularH3.EarlyTransport46.grouped_hit_odd_t4_a7l10_0411 {m : ℕ} (hm : 27≤m) (hu : m≤32) : activeGroupedHit0411 7 (2*m+1) (2*m+10)。0338の六幅無条件GridSpanは再証明せず、新exact gateの算術所属だけを検証した。同じM−m=(-1,3,2,-1,4,1,2)、width=(1,4,0,2,4,2,0)、donor3はg1へ6/g6へm−7、donor5はg4へ3/g1へm−2、その他は一括配置。

## P29との非重複証明（現在の実候補 7,55,64;199）
親担当がP28への完全な祖先Scope/Cap、expected199、rank-high64 を実証明。P30の公式同値native/fresh同一SHA受理も親担当。P29非重複には旧active permutation gateの否定が必要。
- active_75564_forces_match0411 は旧ActivePermutationHitからD_i≤4、∑D_i=13、所有者countの完全一致、合法/幅/weighted配送を満たす有限matchingを強制。slot条件を落とすのは必要条件の拡大であり、否定が正当。D_i=M_i+M_next−55、sum13は元総点数199から。
- width_match_max_front0411 は実cycle rotationでmatchingを保持し、2≤D0≤4かつ全D_i≤D0に縮約。width_vector_complete0411 は先6幅とsum13から第7幅を復元、残る真の算術域を完全被覆。hall_certificate_no_match0411 による有限Hall障害の一般健全性を受理。
- cheap_owner_exact0411 より M_i=34−(D_{i+1}+D_{i+3}+D_{i+5})、隣接和=55+D_prev。cheap_edge_need0411 は真の辺⇒需要≤供与重み。しきい値Tの需要側件数が供与側より大ならmatching不能。thresholdFlat0411 は七つの同一式の直接Nat評価、threshold_flat_eq0411 は indexed実式とrfl一致。combined_no_match0411 により scalar threshold または例外二形状のfull Hall maskを実消費。
- 最大先頭幅2の1束、3の4束、4の5束、計10束の算術確認。元の全幅ベクトルの個別行列rankを検査していない。Boolean verifierは受理された健全性によりkernel decideで検証。packed codeに外部計算の無条件信頼なし。
- 診断: 625-domain直接Hallチェック5.829s/3,431,260KiB kernel OOM。Bool/full Hall版18.800s/3,453,456KiB kernel OOM。125-domain分割HallSplit4120411は4.460s/3,147,704KiBで受理。しきい値(indexed)625版12.277s/3,444,840KiB kernel OOM。直接スカラー版は625-domain HallFlatMax410411 strict2.413s/2,877,036KiBで受理。固定-M3350・22s・独立17sを維持し、失敗方式に戻らない。
- 13幅(m33..45)に対し別の同一affine割当候補を外部算術で確認: M−m=(5,0,2,2,0,4,-3)、D=(4,1,3,1,3,0,1)、非零A(i,g)=p*(m−33)+q: (0,6,1,38),(1,0,0,5),(1,3,1,21),(1,6,0,7),(2,0,1,4),(2,4,0,31),(3,2,0,26),(3,5,1,9),(4,0,0,14),(4,2,1,19),(5,2,1,37),(6,4,1,30)。全算術予算を確認、親の別票と重複するため新Lean実装せず送付。独立検証済みと数えない。

## Receipts

### 最終非重複出口
19:24:07 UTC all 10 flat shardと最終consumerが受理。RectangularH3.Backwards107.no_active_75564_0411 : ¬ activePermutationHit0338 7 55 64。親に即時通知。strict2.058s/2807800 KiB, audit1.762s/2772880, K2.798s/2464108、標準3公理。P30非空の最終組成は親担当。未起動旧cheap票は回避し撤回（新acceptedを再走しない）: early-Active75564NoMatchCheap0411-0411, early-HallCheapMax2All0411-0411, early-HallCheapMax300411-0411, early-HallCheapMax310411-0411, early-HallCheapMax320411-0411, early-HallCheapMax330411-0411, early-HallCheapMax400411-0411, early-HallCheapMax420411-0411, early-HallCheapMax430411-0411, early-HallCheapMax440411-0411

### Active75564NoMatchFlat0411
'RectangularH3.Backwards107.no_active_75564_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.058 peakKiB=2807800 exit=0
'RectangularH3.Backwards107.no_active_75564_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.762 peakKiB=2772880 exit=0
wall=2.798 peakKiB=2464108 exit=0
570b690e1c34950976c2aaa283ecafc057b7a270b15f98cf037f289a035b33c4  Active75564NoMatchFlat0411.lean
743b93ec9c1e6a604e9895816593b6b22a3b77ef64dc46a7f4cb05aab937228b  Active75564NoMatchFlat0411.olean
d71384aa0d36e13bd75d5a87549302bf0776ebd1117a2c3995bc4270c3c89199  Active75564NoMatchFlat0411.strict.log
67cc08910f976c4f938fbc3d1e0c1a3955845d8ecfce4ce5fb30c87f55b98960  Active75564NoMatchFlat0411.kernel.log


### ActiveWidthModel0411
'RectangularH3.Backwards107.active_75564_forces_match0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=6.049 peakKiB=2966108 exit=0
'RectangularH3.Backwards107.active_75564_forces_match0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.153 peakKiB=2770216 exit=0
wall=3.703 peakKiB=2463720 exit=0
1365c6e8f8525f10be17560e9f18941a1bb4b1c06aeb30fd8e6e9a9d37602004  ActiveWidthModel0411.lean
4673930b8d587fd342fda7303cbd2126e407c636e76954a8511441e13e85e4bc  ActiveWidthModel0411.olean
c8da5833674908313c9e9abe354644d2552906d8bf689a4eca4f60fe078a2399  ActiveWidthModel0411.strict.log
5b0ed3459770d8a274297a1c958f2cc0576b6c781c638dfca297dc65499accfe  ActiveWidthModel0411.kernel.log


### EarlyGroupedGate0411
'RectangularH3.Backwards107.grouped_quota_exact0411' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.grid_of_grouped_budget0411' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.valid_active_grouped0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.051 peakKiB=2786060 exit=0
'RectangularH3.Backwards107.valid_active_grouped0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.162 peakKiB=2757884 exit=0
wall=2.704 peakKiB=2448580 exit=0
b4586d14612e689a21a32a8dd6f518c12c7ea27378c9e4bf2b2f8463c84af7c3  EarlyGroupedGate0411.lean
c4ccc0ad4fd23dd0f13f33d9bbcb84b86a15da6a8f5e4dd7458646bc5396f19d  EarlyGroupedGate0411.olean
8f00fc48f057891314a6aeeb24d6441bc3eac7f922f0b9244ad81ceff15ad7e1  EarlyGroupedGate0411.strict.log
4534de789cd91fed6a776498f47d805041b2ea5b0567d3cc5b3a694ce4b6bf15  EarlyGroupedGate0411.kernel.log


### GroupedWindow0411
'RectangularH3.EarlyTransport46.grouped_hit_odd_t4_a7l10_0411' depends on axioms: [propext,
wall=2.794 peakKiB=2914036 exit=0
'RectangularH3.EarlyTransport46.grouped_hit_odd_t4_a7l10_0411' depends on axioms: [propext,
wall=1.873 peakKiB=2759620 exit=0
wall=3.585 peakKiB=2567624 exit=0
f2c4e5f0da3a6508c4e19bfae8d7884bd626921a08ae3ffef21169b0f4eb86b6  GroupedWindow0411.lean
0ea8899dba8577af26e024821291f0d3bd4fbcce4a230cfe060f0c469cfa298b  GroupedWindow0411.olean
2b1ea8976ee35af864b23e2f29542dc9691959bfe562f9c689f2e556d304956e  GroupedWindow0411.strict.log
34f289e5034c96770e7188242bf165d3a371fa80662950a3dbd68064fbe2e235  GroupedWindow0411.kernel.log


### HallBool0411
'RectangularH3.Backwards107.hall_prefix_check_sound0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.078 peakKiB=2796964 exit=0
'RectangularH3.Backwards107.hall_prefix_check_sound0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.822 peakKiB=2770500 exit=0
wall=3.219 peakKiB=2461252 exit=0
9f067e0fedd3cd4fbf695c2a1b73843c573302a470f6a80f6ce9626e49f6705d  HallBool0411.lean
eff62763f0ac8a76112e14a9f473e0633babd77000cc758f73e44bd6a0901284  HallBool0411.olean
1d9ab0b5a69b20e072f64522b0fd4eb4010b96a87c1765a301244f1ad73ab211  HallBool0411.strict.log
d99501983417e883e49dbaeacd1511962b7f645a0e73a961a6ff2e3ce4e4cd45  HallBool0411.kernel.log


### HallFlatMax2All0411
'RectangularH3.Backwards107.hall_max_2all_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.214 peakKiB=2824532 exit=0
'RectangularH3.Backwards107.hall_max_2all_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.836 peakKiB=2772332 exit=0
wall=2.987 peakKiB=2479996 exit=0
714c6b80dee474b0fdf6e44ee225c6853ac488162e092d3a258d6c9f99d4e2d2  HallFlatMax2All0411.lean
8f3fc685b4a9e9d1fbfe35f086686090cc4a6306d87819aee1f4c89f6290a1ad  HallFlatMax2All0411.olean
b52ae0b623e1c3f04293bd6f844064f23cc5223083c04430dbfaaa8f8bedcb8b  HallFlatMax2All0411.strict.log
cc25c2b4680549cefb62d3a96c8f0b54b0f0699b964baa42394c72dc54f5452a  HallFlatMax2All0411.kernel.log


### HallFlatMax300411
'RectangularH3.Backwards107.hall_max_30_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.151 peakKiB=2834876 exit=0
'RectangularH3.Backwards107.hall_max_30_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.806 peakKiB=2770560 exit=0
wall=3.262 peakKiB=2489948 exit=0
723cc5d07b1e6639fa67d1222273dd655cdacf703d323146e52032beb4a5c27d  HallFlatMax300411.lean
afb9e513a213577ae4cf097c758ab70be2130215710ab10ca2e8864ba69a3e5c  HallFlatMax300411.olean
b9d9fc9efd66e887709745e86827ad15868111d0bcb43eb4ac7ee24622b7e11b  HallFlatMax300411.strict.log
8a20e16ca7837fe2e6c1f4abb3d68793c2ed3efa761d536913a5dbfe04558d92  HallFlatMax300411.kernel.log


### HallFlatMax310411
'RectangularH3.Backwards107.hall_max_31_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.573 peakKiB=2841608 exit=0
'RectangularH3.Backwards107.hall_max_31_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.942 peakKiB=2770596 exit=0
wall=3.003 peakKiB=2496164 exit=0
3a0715370fb0952714d9b56fe3673b23c77613ad524e8406425c0e97710fd383  HallFlatMax310411.lean
fe8abbd2b4b9e31cd0ecf7702431c9569e3577353b80368a4b69cf78811ad2c0  HallFlatMax310411.olean
32bd002106b4589984d76b472c4fd7093988b1680df4ca51559cb6f5527a3576  HallFlatMax310411.strict.log
9da8d7638fb6b859be12ed66a808ccddeb1c7ab283ec9ad2ade2fd6b58a7fecd  HallFlatMax310411.kernel.log


### HallFlatMax320411
'RectangularH3.Backwards107.hall_max_32_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.304 peakKiB=2844676 exit=0
'RectangularH3.Backwards107.hall_max_32_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.963 peakKiB=2770596 exit=0
wall=2.955 peakKiB=2499476 exit=0
1712d2cce410375732024ebaf0bd5fc6cb9a98772f749082033c575cb237057e  HallFlatMax320411.lean
5e702b7eff5aa11e81ce5569a9a08e794ff254531443298b26a9eeb505b9c38f  HallFlatMax320411.olean
a6e5004e93afc1a7c16008c7de7a2d6cc9a7d06564be4e5dcc1c020ab158720f  HallFlatMax320411.strict.log
77e8dd81a78ad58be6e0a9170b7043d14586d9a4833bab77eeab8bb59f216890  HallFlatMax320411.kernel.log


### HallFlatMax330411
'RectangularH3.Backwards107.hall_max_33_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.409 peakKiB=2828096 exit=0
'RectangularH3.Backwards107.hall_max_33_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.966 peakKiB=2770684 exit=0
wall=2.879 peakKiB=2496172 exit=0
b71ee8efde288d6c58cc4387fe657317ffea8d0c3e634e4e2bd6efbd8e0bb331  HallFlatMax330411.lean
81490556235f46c61788a9f733c76985bfa082179238135efc601dffe94fe010  HallFlatMax330411.olean
1758c2ea57d759a2958e57c8ff56d524fdae7e57cb02ad06b5ec08b0091871cf  HallFlatMax330411.strict.log
805f2dda6086a13f78103ff6fbdb193b81cad3aaadf5c72cf735168a7bacae93  HallFlatMax330411.kernel.log


### HallFlatMax400411
'RectangularH3.Backwards107.hall_max_40_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.829 peakKiB=2894860 exit=0
'RectangularH3.Backwards107.hall_max_40_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.008 peakKiB=2772172 exit=0
wall=3.832 peakKiB=2551808 exit=0
ff68105535c3d0beb1e4d131196eeaec90819f0c0a6f14d77d2afded5bee8e51  HallFlatMax400411.lean
9bcaa9e86fa5fd2166e5dafe3da155455a08a675a0dd73e90ce977bf69ba4177  HallFlatMax400411.olean
958bc2d8fbbd7c2c4bdf6bf5310b21cdb8dc94ffb4fe2cb9ad4f5af1b96997dc  HallFlatMax400411.strict.log
8545d9e8d85905748454d881857c612f079de0fdd77cf18235c74bbd59d54a40  HallFlatMax400411.kernel.log


### HallFlatMax410411
'RectangularH3.Backwards107.hall_max_41_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.413 peakKiB=2877036 exit=0
'RectangularH3.Backwards107.hall_max_41_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.924 peakKiB=2771988 exit=0
wall=3.715 peakKiB=2537212 exit=0
22e16abf024a65844a9290471a912c3b002bf2fd431c7341f2d5643a88429470  HallFlatMax410411.lean
7556f37bd667c6ad036db1a3e1f3fbff7b69251db6c9d497c6b0346949e35b7f  HallFlatMax410411.olean
d945f508b99fa502823bd2de8586a75e6e710a80982f263b1a32f16f5f10e479  HallFlatMax410411.strict.log
84eef17d51a38e79ce9ec2fba7a505a2d2da26074ec7b45669a49aa012ad2fe2  HallFlatMax410411.kernel.log


### HallFlatMax420411
'RectangularH3.Backwards107.hall_max_42_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.555 peakKiB=2872848 exit=0
'RectangularH3.Backwards107.hall_max_42_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.813 peakKiB=2772236 exit=0
wall=3.212 peakKiB=2531264 exit=0
de81d651087af88c1312ff83eb8fddcbf7f7dcc34024062654abfbf243436d03  HallFlatMax420411.lean
ffa821e6b27754cfe9fb5861f49b28b84cd0c540b763ac5df842662bc3075b2d  HallFlatMax420411.olean
429041667fe4113fc1357d395eb384aea287e89c33763422d68551c002d46404  HallFlatMax420411.strict.log
a363e9bc01998c7579e14887200fca59ecfb620ac86b2f3d915412d4197df9b7  HallFlatMax420411.kernel.log


### HallFlatMax430411
'RectangularH3.Backwards107.hall_max_43_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.191 peakKiB=2855308 exit=0
'RectangularH3.Backwards107.hall_max_43_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.857 peakKiB=2772072 exit=0
wall=3.161 peakKiB=2512640 exit=0
075a62d7519781d7613dbac66e50d0bdda16ca03209d5dff2ad98768574f8ade  HallFlatMax430411.lean
7309e0faea4f331678479dbb0afcd8d5ccba46701be4c5ca0217c3228dd0193f  HallFlatMax430411.olean
fdda37ce2537b2dc1a46ee712af2e129582b88657095502e9e501979f11d441f  HallFlatMax430411.strict.log
e0f0c265cf5a648dcbb7a6422d5ca5e7d10e4f2d548a5356e5873f396ad1fd8a  HallFlatMax430411.kernel.log


### HallFlatMax440411
'RectangularH3.Backwards107.hall_max_44_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.216 peakKiB=2842788 exit=0
'RectangularH3.Backwards107.hall_max_44_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.142 peakKiB=2772096 exit=0
wall=3.120 peakKiB=2502308 exit=0
2161544371d51b190f830ec736408e221150c8d7f8570ca090467b44831cb178  HallFlatMax440411.lean
8e4c58b321933dfb9b29408ecf5cfe0544fae270f7253ec36987c345fcd64cf6  HallFlatMax440411.olean
5c0df6b2987f09d588a9a546061a55788740ae72862d901fa88bcf5bffadf7c7  HallFlatMax440411.strict.log
0f8e3b54496d292ae206456b92750d586eda6e34d2e242c3c25a11ae0c2e2cee  HallFlatMax440411.kernel.log


### HallMask0411
'RectangularH3.Backwards107.hall_certificate_no_match0411' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.width_vector_complete0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.329 peakKiB=2808028 exit=0
'RectangularH3.Backwards107.hall_certificate_no_match0411' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.width_vector_complete0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.800 peakKiB=2770484 exit=0
wall=2.804 peakKiB=2461508 exit=0
76cfe1526748586c6d77edd5c483023fa899346c2cf7b789b4690c7846b8af1c  HallMask0411.lean
e516f551c4af75e1c81a776ccaec6270a67234740eddcaa9c8a2664359689258  HallMask0411.olean
39424ed266cda9b6bc6b154b642bcd039e541251f2baddaf93aeee30156357a9  HallMask0411.strict.log
427c7551bddcaea5d1bb2954e1136361ad744c33e99b0d2af451af7ca52ff27a  HallMask0411.kernel.log


### HallRotation0411
'RectangularH3.Backwards107.width_match_max_front0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.360 peakKiB=2809956 exit=0
'RectangularH3.Backwards107.width_match_max_front0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.767 peakKiB=2770636 exit=0
wall=2.832 peakKiB=2461868 exit=0
1cfe39c9c8d5b041950bb907ba7e154f70e30b6442511da25f5a17b0381c3cc5  HallRotation0411.lean
a775e78c4dcf92932479c046677d7d5424fa55d9270c268c921d0bfd73c08ea7  HallRotation0411.olean
c981b92e300fbfc2bde6c65744c7d048b50fc52860e4563467a20186f0fbc7b0  HallRotation0411.strict.log
e63801a821558cc8be53952a44bc6c6ebcf07b4ee83a6232e064c13d90e14aa3  HallRotation0411.kernel.log


### HallSplit4120411
'RectangularH3.Backwards107.hall_split_412_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=4.460 peakKiB=3147704 exit=0
'RectangularH3.Backwards107.hall_split_412_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.848 peakKiB=2769064 exit=0
wall=4.544 peakKiB=2810000 exit=0
14c62afd39e1f2872a44740eed21e355b0f819b0d58897f178a8ba18a1f09598  HallSplit4120411.lean
fb433ae9bf25a06fda6e0873af0289043d5e95f930664e254358210998e8804a  HallSplit4120411.olean
7691ebf7fbc7e723aaed4c0b4cf8e6ba1d7aa962ac2fb6a1b6b75c53388012c0  HallSplit4120411.strict.log
72dbc1f5a8ecc0630b28d06e8ebcd1455384d19a2c6cd8b83075ac3efaf2c627  HallSplit4120411.kernel.log


### HallThreshold0411
'RectangularH3.Backwards107.combined_no_match0411' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.combined_prefix_check_sound0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=4.922 peakKiB=2864992 exit=0
'RectangularH3.Backwards107.combined_no_match0411' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.combined_prefix_check_sound0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.790 peakKiB=2771908 exit=0
wall=3.729 peakKiB=2465488 exit=0
be0aac6e19183f73f0efbf13dce029773ee39710910d1c85189ba6a4103fc67d  HallThreshold0411.lean
d0c8f712ce233d475c75393abef4cae907a0762b22313b40e295a57bb6af2b80  HallThreshold0411.olean
38d6ea29feeff3dc03d0b8f78f713b955b2f8cbac4dfbe2f3c6c576e0b09cb1a  HallThreshold0411.strict.log
c7b0ffa771a377cb73fff393213c76589cebc19721bbae8f06b8ac0de8afee8c  HallThreshold0411.kernel.log


### HallThresholdFlat0411
'RectangularH3.Backwards107.flat_prefix_sound0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.410 peakKiB=2800628 exit=0
'RectangularH3.Backwards107.flat_prefix_sound0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.205 peakKiB=2772052 exit=0
wall=2.656 peakKiB=2462564 exit=0
06ef7061e10b25dfcf8f869406552b595a904176e20bfb755bfabe21cbbb6c9c  HallThresholdFlat0411.lean
1f4b2813664ec7363e2263cbe50ce260e833dd6be4d302e126a46f9a1caa605f  HallThresholdFlat0411.olean
9cb1cef23983715acb1644b15e3dacf2b7aa3d20b02ea9a41d14003cba17bba3  HallThresholdFlat0411.strict.log
6219bd0329da8bafa06d06af96742af9e677e804846d5a74c53836efc953a349  HallThresholdFlat0411.kernel.log


## P30実非空・追加短幅
親より P30NonemptyCut0411 のstrict/audit/K完了を確認。真のP29残存 (7,55,64;199) を同一rank-topと新GroupedHitで切断。公式根・完全manifest・fresh replayは親担当。今回の非重複は旧active gateの否定を数学的に証明した上で成立し、外部候補だけの主張ではない。
次短幅は親の承認でpriority -1200。m=3..5は小さな割当表、6..12は同一アフィンM−m=(2,1,2,1,2,1,0), D=(2,2,2,2,2,0,1), g=(6,3,0,2,6,1,5) を用い全donorを一括配分。同じg6への幅2はQで合算。全10幅の算術のみを共有実構成のgateに供給する候補。個別行列証明なし。GroupedShortA7T40411は受付済み・未検証として記録（結果追記予定）。実残存所属の全件確定とは別。

### 短幅再試行の訂正（19:29 UTC）
上記短幅の旧m≥6割当はstrictのkernel decideが偽を検出（m3..5は正しい）。旧外部affine探索コードで k の変数shadowingによりdeliveryの計算が誤っていた。条件は変更せず、M−m=(1,2,1,2,1,2,0)、D=(2,2,2,2,2,1,0) と13合法辺の新共通affine分割割当へ置換。新ソースのM,D,A式を再読取り、expected rank、row、全辺、class幅、room、slot、deliveryを全10幅で独立算術確認済み。r2を受付。旧不合格のsource/logをDiagnosticsへ保存し、成功と数えない。

### 短幅最終受理
r2 GroupedShortA7T40411 が strict/audit/独立K 全合格。RectangularH3.EarlyTransport46.grouped_hit_odd_t4_a7_short0411 {m : ℕ} (hm : 3≤m) (hu : m≤12) : activeGroupedHit0411 7 (2*m+1) (2*m+10) と grid_odd_t4_a7_short0411 の無条件GridSpan。新しい10幅のgate算術所属を共有物理証人で成立させた。実際に新規だった端点数は未計数（旧除外と重複あり）。
'RectangularH3.EarlyTransport46.grouped_hit_odd_t4_a7_short0411' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RectangularH3.EarlyTransport46.grid_odd_t4_a7_short0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=3.718 peakKiB=3003584 exit=0
'RectangularH3.EarlyTransport46.grouped_hit_odd_t4_a7_short0411' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RectangularH3.EarlyTransport46.grid_odd_t4_a7_short0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.861 peakKiB=2769536 exit=0
replaying GroupedShortA7T40411
wall=4.320 peakKiB=2665276 exit=0
d638709f9d6de019a509248379cdb45482e3b3f5065d94100b3c82cd8939c8bf  GroupedShortA7T40411.lean
93994683e5244fce9768ef3015208cbc15d77a81062130d9436f5cd47873dfce  GroupedShortA7T40411.olean
66633ab8cc8959c73eb06bfeefa450ba3fe4fde97470092fb5d9e3ab6759cb61  GroupedShortA7T40411.strict.log
054ee8f751667d879b9475d070c9a65b4749ca484f556d30f49ebbf965bdb457  GroupedShortA7T40411.kernel.log

## P30全域空性の無条件受理（19:31:42 UTC）
RectangularH3.Backwards107.no_odd_seven_t4_p30_0411 {m : ℕ} (hm : 3≤m) : ¬ scopeAfterGroupedShift0411 7 (2*m+1) (2*m+10).
RectangularH3.Backwards107.no_odd_seven_t4_shape_p30_0411 {b c : ℕ} (hs : Strict 7 b c) (hb : b%2=1) (hc : c=b+9) : ¬ scopeAfterGroupedShift0411 7 b c.
実P30から、3..12はGroupedShort、13..26は旧activePermutation、27..45はGroupedAffine33450411、46以上はP30→P29→P28→P27→P26→P25→P24→P23→P22の正確な祖先cutを消費。全無限枝のScope空性であり、個別端点の幾何再計算ではない。Cap追加仮定不要。旧祖先除外も全て保持。strict/audit/独立K・標準3公理受理。
'RectangularH3.Backwards107.no_odd_seven_t4_p30_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.no_odd_seven_t4_shape_p30_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=3.397 peakKiB=3432964 exit=0
'RectangularH3.Backwards107.no_odd_seven_t4_p30_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.no_odd_seven_t4_shape_p30_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.776 peakKiB=3391992 exit=0
replaying EmptyA7OddT4P300411
wall=4.101 peakKiB=3074564 exit=0
f38c47ac046dcef5de884701061e90d20e075166df97c2ff72b2c4157b559415  EmptyA7OddT4P300411.lean
59bba6185fddb26be18cb02444b1fac31550eed797cfd834688ab7c769cfee49  EmptyA7OddT4P300411.olean
a72471edb9f79b1d4d453d5415a6261c64fefac52458ae9dad78301b14473af4  EmptyA7OddT4P300411.strict.log
eb11aed742c01e3a3d8518401e2a250611adf6db6bbee615ecd5747661ed458f  EmptyA7OddT4P300411.kernel.log

## 最新P31にも全域空性を実適用（19:31:54 UTC）
RectangularH3.Backwards107.no_odd_seven_t4_shape_p31_0411 {b c : ℕ} (hs : Strict 7 b c) (hb : b%2=1) (hc : c=b+9) : ¬ scopeAfterOddFiveBottom0411 7 b c。
最新P31はP30の真の部分Scopeなので、P31の実祖先射影を用いて受理済みP30空性を消費。P31 fresh closureを実使用し strict/audit/K合格・標準3公理。a7の当該枝を今後再研究不要。P31の別領域証明は親担当。
'RectangularH3.Backwards107.no_odd_seven_t4_shape_p31_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.402 peakKiB=3431216 exit=0
'RectangularH3.Backwards107.no_odd_seven_t4_shape_p31_0411' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.549 peakKiB=3397680 exit=0
replaying EmptyA7OddT4P310411
wall=4.246 peakKiB=3080460 exit=0
152dcdbed497a6f22d76ea94c0dc9377d8af06f55a866668e4f78a0e7fd7ac0f  EmptyA7OddT4P310411.lean
5e71be4079d3cd9b6d80deb3bae235d8bce4a6569b5d4ece83c46f264127c6b9  EmptyA7OddT4P310411.olean
80c59599d83f9348c6c465e942f1e9eee7a6f92a9745daf8d165e3d2a13ad108  EmptyA7OddT4P310411.strict.log
4d5f687da809bd5bd200ac9477c75496ea234c1d8bbf889df5649aa8fcf45134  EmptyA7OddT4P310411.kernel.log

Freeze 19:31:55 UTC。新規dispatch終了。受理証跡 23 件。未起動ticket: []。
