# P35の実Scope直接消費（0711）
P35原本 be9ad65037648c77a67474fe308ed0892cefe93b1d47072a47dfcaebf60b08d2 をハッシュ照合。Strict/Cap/expected/Upperは変更せず、全98祖先の一覧正規化を避ける。
- ScopeRankTopGuard0711 P a b c := P a b c ∧ c=smallRankHigh0225 a b (expected a b c)
- ScopeRankTopInputs0711 P := ∀ a b c, Strict a b c → ScopeRankTopGuard0711 P a b c → Goal a b c
- scope_rank_top_guard_after_hit0711: Strict下で ScopeRankTopGuard0711 (afterHit P hit) a b c ↔ ScopeRankTopGuard0711 P a b c ∧ ¬hit a b c。真右端の rank_top_cap_any0225 によってのみ祖先Capを供給。一般cでCapを落とさない。
- ends_iff_scope_rank_top0711 (hrec:RankStepRecovery0225 P): Ends P ↔ ScopeRankTopInputs0711 P。
- scope_rank_top_inputs_after_hit0711 (hv:Valid hit): ScopeRankTopInputs0711 P ↔ ScopeRankTopInputs0711 (afterHit P hit)。hit側に実Valid、非hit側に残存仮定を供給。今後の追加cutはリスト再展開不要。
- rank_step_recovery_p35_thin0711 : RankStepRecovery0225 scopeAfterGapTwoEven0615。既受理98個のValidを正準Scopeに順序通り直接適用。旧幾何証明の再検証なし、リストmembership/length/readbackの中間宣言は輸入しない。
- official_p35_iff_direct_rank_tops0711 : H3Exact ↔ ScopeRankTopInputs0711 scopeAfterGapTwoEven0615。strict 2.317s RSS3439992 KiB、audit2.092s RSS3405812、K2.542s RSS3089012。source 96e4969b62e4cd04bc157d1d3a090e6a8a449daaa4ef8b272b934dd2507cd58b、object51be628e7fa1df37d3624a20ff2b9503be92570cb97a565da5f9cde7106b0336。
- official_p35_iff_direct_unbounded_and_boxes0711 : H3Exact ↔ DirectUnboundedInputs0711 P35DirectGuard0711 ∧ DirectFiniteRankBoxInputs0711 scopeAfterGapTwoEven0615。無限6葉+有限3真rank箱。strict2.597s RSS3439552、audit2.646s RSS3405488、K3.364s RSS3090160。source0c730054253053faedb86e1a66e0d9755cd455bfea7f8695cdd5ec4b9747cbfb、object8ed088217a5db73d5ad71eb61c5c411ccc352b66be77ed2bda1cf4291eed3afc。
- p35_direct_wide_gap_free0711: Strict∧P35DirectGuard の下で L≤c, 6≤t, 2t+1≤a ⇒ deficit≠t(L−t+1)。実祖先P32の既受理余剰定理とP34の全剰余切断を消費。source e4491bf900f55a5a2379868255378cb5183dfa0ae72eab40739450a790617f1f、object d623cc3aa7ea64af130b343860f89fcbf588862ccc39158a50a63b8937a30fa1。
- 実ヘッダ監査:旧失敗P35GlobalRankTop0615の輸入閉包7026 mains（自身未受理なので除外）；新実consumer自身を含め7013 mains/11715 companions。新消費のimportは7012、旧比14名削減。原P35との差は8名（旧FirstSixRoute0013/ReducedLeafInputs0013、今回6名）。実バイナリheader照合、全SHA、frontier0。静的容量とRSSは同一視しない。アーカイブ P35-DIRECT-CONSUMER-MANIFEST.tar.gz SHA bc25a8096707db11a7a7a8e9ede402259ee05d438494f5700422d235b1e5dd72。
- 旧P34の厳密smallDeficit interiorは固定。新P35 exact guard上にexplicit interior集約を追加した P35DirectInterior0711 の二構成はメモリ停止（3432804/3431952 KiB）。gap-freeを直結したP35GapClosedDirectConsumer0711も3438000 KiBで停止。K未実施。**新しい全称入口の実合格**とexplicit追加制約の合成未受理を分離。E95後に既受理P32 arithmeticを直接消費する案を未起動で保存。これ以上同一OOM構成を繰り返さない。
- これらは最終の全称義務の必要十分型であって、それぞれの無条件GridSpan供給ではない。全域13葉閉鎖数を増やさない。
