# 0857 中央X.2：原Ui読戻し・(77)同一点・例外基本バンク

- 既受理の実77/78と短枝商は再検証しなかった。旧未受理 X2LiteralLeadOntoAllBranches0330 を警告修正だけで二相受理し、物理的に同じ第三商・同じslope/speed/zを保って一次D.yを元の固定Uiの線形同型から読めることを実装した。
- `RectangularH3.X2.primary_physical_owner0857`：実射影 `P.comp Ui.subtype` の全射性、`finrank Ui = finrank (B ⊕ (Q ⊕ T) → k)`、既構成の `hLead` から、元Uiの同型Fiと `D'.y = (P.comp (Ui.subtype.comp Fi.toLinearMap)) ∘ literalCoordinate0330`、同じslope/speed/z、保持されたhLeadを同時供給。
- `RectangularH3.X2.short_on_original_owner0857`：短枝予算 `card B + card T + card U ≤ card J`、元速度ラベル単射、ゼロ和係数Wの独立性、`1 + card W ≤ finrank (I → k)`、元Ui射影の全射と寸法から、上の物理D.yと削除第三列の独立・消滅・hLeadを一つのDel.mkQで実現。長枝には適用不可。
- `RectangularH3.X2.selected_physical_stripes_and_basic0857`：選択核の有限族に同じBasicを追加し、二次の通常・星ストライプの独立と `finrank (Basic.map (P.comp J)) + finrank S = finrank Basic` を同じJで供給する（`S ≤ Basic` と `finrank Basic ≤ finrank S + finrank V` が必要）。別に取った良い射影のrankを混ぜていない。
- 以上3宣言とlift_literal_leading_onto_0330のソース/olean/strict・名前公理監査/Kは `X2Roster0857-0001.tar.gz` に固定。
- 未完：厳密な全ロスターの容量/寸法・ペア座標割当、同じ元UiのW/星切断に必要な実W選択、長枝hLead（局所回転の核履歴から全階数への読戻し）、実全ラベルのhBoxとHall、全受信先の同じ物理点での(71)(72)全係数・特殊点小行列非零（hRead/h0）、実点への戻し・GridSpan。短枝の削除点・一次D.yと二次フレームの局所入力は強化したが、旧端点との交差を閉じたとは扱わない。
- 新規無条件GridSpan 0、公式除外0。
- `RectangularH3.X2.hEx_of_full_owner_budget0857`：実のcore/freeBasicYから作る厳密なrank差を返す。唯一の該当部分集合は元rosterのowner=j全体。そのB′余次元、(78)のδ、箱予算一式を用い、literal_X2_envelope0331のhExに必要な全称を満たす。hBox自体、全jロスター・物理hBの一致は残る。厳格2.177秒、監査1.937秒、独立4.425秒。
- `RectangularH3.X2.actual_horner_physical_table0857`：原基本点に制限した任意の実投影表Yについて、同じd・原sの基底逆表示から(71) hY を供給。出力 `∃ coeff : ℕ → V, ∀ j, Y j = ∑ i : Fin (card B), basicHorner0203 d (card B) i (s j) • coeff i.val`。この展開だけでは任意に指定した長枝のnear-bank係数との一致やh0は従わない。厳格2.556秒、監査2.115秒、独立4.424秒。
- 上記二宣言の同一証跡は `X2Roster0857-0002.tar.gz`。
- `RectangularH3.X2.quartic_owner_compensator0857`：原の物理Fによるyの座標読戻し、`ker (Next.mkQ.comp F)=W`、実pnラベルがNextを張ること、原重み座標和がWに属することから、同じpn上の係数vを構成し、全物理座標lで `(∑ j, w j * y (p j) l) + (∑ j, v j * y (pn j) l) = 0` を証明。受信先射影で零というだけでなく元の全空間におけるhCancel。長枝near-bankの原選択重みのW所属はまだ適用が必要。厳格2.137秒、監査1.930秒、独立4.420秒。証跡 `X2Roster0857-0003.tar.gz`。
- `RectangularH3.X2.primary_with_owner_incidence0857`：既受理の有限族交差延長を消費し、固定Ui上の一次元所有者基底Fi、同じD′.y・第三商のhLead、二つの実延長部分空間Next/Outを同時に構成する。出力に原座標強制の `Next ⊓ Ui = Wbasis.map F`、`Out ⊓ Ui = Kill.map F`、`ker (Next.mkQ.comp F) = Wbasis`、`ker (Out.mkQ.comp F) = Kill` を含む。規定寸法と元のWbasis/Killの実選択が必要。厳格3.670、監査1.970、独立4.577秒。
- `X2PhysicalBasicRead0857` の三宣言：文字通りの元基本座標のspanの階数card C、元追加単位列がそのspan外であること、同じYで写した基本空間と元D′.yのspanの等号。厳格2.430、監査2.280、独立4.736秒。
- 上記2モジュールは `X2Roster0857-0004.tar.gz`。いずれも標準3公理。
