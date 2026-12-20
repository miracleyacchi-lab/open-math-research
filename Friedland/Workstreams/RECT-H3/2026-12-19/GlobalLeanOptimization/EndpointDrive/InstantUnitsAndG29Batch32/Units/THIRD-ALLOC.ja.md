# THIRD-ALLOC — 既に合格した割当だけを既存幾何へ渡す

**K**: allocReceiptNextは ThirdNumericAllocationPilotNext.lean。合格済みThirdAllocA*は各ファイル末尾の allocationsA* _receipt を消費する。所有者数の総和に allocOwnerPrefixSum_next、実巡回とその逆に allocRotateValue_next / allocRotatePrevValue_next（ThirdAllocationArithmeticBridgeNext）。archiveカタログとWingで除いた後の383は歴史的有限負枝候補で、公式根の正確な残数ではない。

**I**: 実装先 ThirdFiniteAllocationGridAcceptedANext.lean。認証済みバッチだけをimportする。算術を再生しない。長さや円順は幾何で使うので順序を変更しない。入力 d=隣接所有者数の合計−b、A=実割当、小パケット数Q=同じdに属する列合計を固定し、次の段で入力化済みの grid_of_allocReceipt_next を使う。

    import ThirdAllocationPacketDispatchNext
    -- 加えて、その時点で厳格/独立を通過した正確なバッチモジュールのみ
    -- namespace RectangularH3.EarlyTransport46
    -- p : ThirdVerifiedAllocationPack
    -- p.domain : 3≤p.a, p.sound : ∀ x∈p.rows, allocReceiptNext p.a x.1 x.2.1 x.2.2
    theorem third_finite_grid_accepteda_next {a b : ℕ}
        (h : ∃ p ∈ thirdAllocationPacksAcceptedANext, p.hit a b) :
        GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
      grid_of_verified_alloc_packs_next thirdAllocationPacksAcceptedANext h

完全な接続手順:
1. 証明書1バッチにつき ⟨a, checkedRows, by decide, fun x hx => receipt hx⟩ を構築する。既存4既証明点も同じpack識別子で一度だけ登録する。
2. hitは実際のa,bとテーブル要素の存在を要求する。exact shapeを弱めたり、他の場の配分を証人にしない。
3. ThirdGridReceiptBridgeNextの grid_of_allocReceipt_next {a b r} {arr} (ha : 3≤a) (rec : allocReceiptNext a b r arr) : GridSpan a b (a+b+1) (expected a b (a+b+1)) を共通消費。rの公式ceilの等式、ΣM、受信別各色のΣA、禁止隣接の否定、巡回 predecessor と幅、hs/hK/需要をrecとchecked bridgeから順次渡す。
4. 実装済み入力を再利用し、後で合格したモジュールを追記して全バッチへ。実装経路は ThirdPhysicalPacketPlanCore96、geometry101 の同じ定義が読み込めるまで **B**。独立カーネルに通るまで上のGridSpanをKとしない。
5. 公式接続は ThirdOfficialResidualNext の exact_parent_after_checked_third_next。**R** は薄枝と未被覆の負枝が残ること、全域の外側からテーブルhitになること。Wing・Archive・matching の既存定理の正確な条件を保つ。Instantにこれらの未照合数学は割り当てない。

    lake env lean -j1 -M3350 -DwarningAsError=true -R src -o obj/ThirdFiniteAllocationGridAcceptedANext.olean src/ThirdFiniteAllocationGridAcceptedANext.lean
    lake env leanchecker -v ThirdFiniteAllocationGridAcceptedANext

### 実装上の必須条件

既存の Hall 経由 grid_of_pure_numeric_transport102 は各クラスに4所有者以上を要求するため使わない。本候補では空クラスがあり、(9,10;49) はクラス数 (1,8,0)。空クラスも Fintype.equivFin を通して Plan96 に入れる。classSourceRelabel96 の通り src/route を実所有者の添字へ戻し、Packet/sz/dst/start/addr はそのまま保持する。重み0のクラスを「配送0だから」と捨てない。

hX の符号: T=r−M_g−M_prev（Nat）。r≤T+M_g+M_prev は飽和していても真。証明書の K_g e_g+M_g+M_prev ≤ r+delivery にこの上界を適用し、同じ M_g+M_prev を消し、キャストして既存終端の符号付き条件を得る。Natの飽和減算をℤの減算と同一視しない。
