# UPPER47-LATE — 既存合併をLateの局所文脈で呼ぶ

**K**: RectangularH3.Upper47Union.verified_union。import Upper47Union（元モジュールのimportは BoundaryPlateau、CenteredDivisibleIntervalEndpoint）。source SHA-256 dc44fbe59d4f26041a817c7c69a3dce0d0953b0392a93ba8446ec0b9dda5f96d。Strict a b c、25≤a、2*L a b≤c+5、deficit a b c≤L a b ∨ a∣deficit a b c ∨ b∣deficit a b c から GridSpan a b c (expected a b c)。終端板は strict_terminal_grid、残りはL≤cとR≤abを示しEの整除をRの整除に翻訳して grid_without_masks_if_divisible。

**I**: InstantUpper47LateConsumer.lean に以下を置く。入力は同じLateと非整除の枝の証人。合併が真ならh.toNeed.strictを使いverified_unionを直接適用。偽なら3つの否定を取り、Nat.lt_of_not_geでL<EにしてHを呼ぶ。全域Remainへ不必要に一般化しない。

    import Upper47Union
    import ActualNarrowChild
    namespace RectangularH3.Backwards107.Parametric
    theorem instant_upper47_late_of_nondivisible {tail : ℕ → ℕ → Prop} {P : Scope}
        (H : ∀ {a b c : ℕ}, Late tail P a b c → 25≤a → a≤47 → b<4*a →
          2*L a b≤c+5 → L a b<deficit a b c → ¬ a∣deficit a b c → ¬ b∣deficit a b c → Goal a b c)
        {a b c : ℕ} (h : Late tail P a b c) (ha : 25≤a) (ha' : a≤47)
        (hb : b<4*a) (hc : 2*L a b≤c+5) : Goal a b c := by
      by_cases hu : deficit a b c≤L a b ∨ a∣deficit a b c ∨ b∣deficit a b c
      · exact RectangularH3.Upper47Union.verified_union h.toNeed.strict ha hc hu
      have h1 : L a b<deficit a b c := Nat.lt_of_not_ge (fun he => hu (.inl he))
      exact H h ha ha' hb hc h1 (fun he => hu (.inr (.inl he))) (fun he => hu (.inr (.inr he)))
    end RectangularH3.Backwards107.Parametric

**R**: Hは非整除の同一実配置の証明であり、省略不可。他の上側構成と被覆を照合してから供給。Hを受け取ったら PaperRows.upper47 欄にこのwrapperを使う。数値集合列挙不要。

    lake env lean -j1 -M3350 -DwarningAsError=true -R src -o obj/InstantUpper47LateConsumer.olean src/InstantUpper47LateConsumer.lean
    lake env leanchecker -v InstantUpper47LateConsumer
