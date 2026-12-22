# BAND91、独立ブロック2–4（1949）
受理済みの原 raw91seed1 / 対35自由係数、Band91CoeffSystem1858 の初期腕と物理ドナー方程式、実 lag0 support、band91_block_coeff_system1858 を再利用する。W5–10は別担当であり、W11の前提にしない。本レーンの候補生成もカーネル計算の代用にしない。
- 旧O=0のReset W11/22/33 はそれぞれ最初のfresh labels [24,25,26], [48,49,50], [72,73,74]。帯外をゼロにした真の単一ブロック解を受け取り、旧係数空間を Fin 0 として初期化する。便宜上 old label 0 の項を既受理連続支持補題に渡すが、同一原第三座標からその重みは実際に0、帯外z0も実際に0。前ブロックのcarryや核零を使わない。
- W11: 実腕24/25/26の各H:35×11の復元、ドナー102の実24×35読戻し、33係数の重み付きV、24×33のC、正規化とFin9の残自由を使用。出口は bandCarry1818 z 26 27 band91W11Post1858。元のmod1009と同一物理配列のみ。
- W12〜21、W23〜32、W34〜41 は前窓の同一原ラベル読み戻しから稼働。W21/32 は24列→0、W41は24実行×17入力で正規化左作用17×24を用いる。24個独立行や上23ウィンドウの別証明は仮定しない。末尾はFin0からband_terminal_onesided1818を消費する。
- stage-fast-arm.py は新stage内だけで生成。gen_regular_window.pyは実腕および前carryの厳格・独立SHA receipt の存在・一致を確認し、実係数のスケジュールを解放する。
- W11物理の本体が受理されるまでW22/W33はユーザー指示通り実再走しない。合格数はCarryの有効なpaired receiptでのみ数える。

再開コマンド（作業ルートから。Leanや独立Kを直起動しない）：
  python h3-link-1949/FastArms/stage-fast-arm.py 24 25 26 102
  python h3-link-1949/Windows/gen_regular_window.py 11
  python h3-link-1949/priority-w11.py
  python h3-link-1949/Windows/watch-w11.py
W11生成済み状態で再開するなら同一SHA照合のみ。guardは h3-dispatch-1949 の同じ単一共有ロック・strict -j1 -M3350 -DwarningAsError=true 22秒、独立K17秒・4450000KiB床。VBaseの外部ゲートは3腕の復元とドナー102の実物理。前窓は参照しない。status-w11.pyは実受理票と実測を区別して一覧を更新する。
W11後のブロック2再開はW12：古い実ラベル26の35×9読出しをH26とW11のBの最終腕11行から構成し、fresh 27,28・ドナー103を接続する。同一 W11Post を読戻す。W22は48,49,50と113、W33は72,73,74と124の独立リセット。これら未着手の検証は自動投入しない。

## 実受理：W11（独立な第2ブロック初期化）
`RectangularH3.LowDeficit.BAND.band91_window11_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (outside : ∀ k : Fin 91, k.val / 24 ≠ 1 → z k = 0) : bandCarry1818 z 26 27 band91W11Post1858`。
原mod1009の実Cを消費した定理。Strict 2.004秒/2,629,084 KiB、独立K 3.153秒/2,323,540 KiB、標準3公理のみ。初回は不要な `<;>` の linter 警告で不合格（数学的失敗ではない）、二回目同じ定理型で受理。待ち8.125秒、ロック外待ち0.005秒、保持7.555秒。受理票でsource/objectと両ログのSHAを固定。
既存のW0–7とW11の実carry計9/42（連続は8）。W8–10とW12–41、各ブロック末尾、元のGridSpan、公式切断は別義務。W12/22/33以降のキューは投入せず保留。
