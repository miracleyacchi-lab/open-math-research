# 次の外部AI向け候補: SIX_ONE で ownerQ の核を実際の所有方向から供給

入力は既存 `05_FIRSTAXES.txt`。EARLY Gap2の受信先0、WIDTHFREE_SECOND、HIGHER、OUTER近側、G29は別担当。本単位ではそれらに触れない。

`SixOneReceiverToGrid145.grid_of_common_receiver_reduction` の引数のうち、`howner` だけを対象にする。正確な目標形は、同資料内の定理のものを変えず、
`∀ ε, ε ≠ 0 → ∀ T, ownerQ T = 0 → ∃ w, ((M ε).map (evalRingHom 0)).mulVec w = T`。
ただし `ownerQ` と `M` を任意のものとして仮定する課題ではない。原証明の座標選択に従い、所有ラベルを明示して同一の `base, v, y, z` から具体化する。まず一つの所有ブロックを対象とし、核の成分を所有腕の実列で復元する。使用列が `M ε` のどの列か対応表を出す。`true_full_partial_normalization` は既存であり書き直さない。`howner` 自体、全射性、実列との同一性の仮定を新設して済ませない。供給できない実列があれば型を明記して残す。最初から全域 `GridSpan`、他の `hthird/hreceiver`、共通開条件を扱わない。

これは候補の引継ぎであり、外部への送信・担当変更・新規定理の合格ではない。
