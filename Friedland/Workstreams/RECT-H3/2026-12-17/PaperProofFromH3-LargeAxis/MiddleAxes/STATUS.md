# 長方形 H3 の逆向き紙面監査：BRAID_WINDOW / UPPER47

| 連結 | 今回の監査結果 | 固定入力・再証明していない範囲 |
|---|---|---|
| Main §5 第9行 → BRAID_WINDOW | **M**：同じ生パラメータで共有・駐車・全受信先階数 open の交差、共通実標点。**C**：補集合の整数区間ゲートを独立再実行。 | FIRST_GAP の実接行消去、CUBEROOT の元の階数補題、HALL_WINDOW・SIX_GATES の既存幾何。 |
| Main §5 第12行 → UPPER47 | **M**：一定 R の射影、全標識記録微分、HIGHER 実右核ファイバーと同一の CROSS_COST。**C**：区間ゲートと有限体順序系を独立再実行。 | CONTACT_FLAG/CONTACT_REFINEMENTS の実接触恒等式、THIRD、CROSS_COST/CROSS_LIFTS の入射費用、CONCENTRATION・INTEGER_CONTACT・HIGHER の各幾何本体。 |

**未判定（O）**：この二葉の引用補題を一つずつ証明し直したという主張、他葉および H3 全体の閉鎖、Lean または公式の合格。本文で使う $$C_*$$ の下界は実右核束から得られるので、仮定された抽象接触配置の稠密性は用いていない。

## 固定入力の再取得と有限部分の再生

既存ローカル Git オブジェクトからのみ読む。補証ファイルは新規であり、既存資料を修正しない。次のパスはリポジトリルートから。

- BRAID とそのログ・スクリプト、UPPER47 とそのログ・スクリプト、CONCENTRATION、CROSS_COST、CROSS_LIFTS、INTEGER_CONTACT：
  `fc29f194675232a073a87817aef5ecbf99bffc40:Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/`。
- FIRST_GAP、THIRD、MARKED：
  `e4a9da0519249347ba7059daf27d2121e06b2634:Friedland/Workstreams/RECT-H3/2026-12-16/first-gap-and-widthfree-third/`。
  HIGHER は同コミットの `five-rows-and-third-width/`。
  CUBEROOT は同コミットの `interior-switches-and-wide-diagonal/`。
- MARKED_FAN：
  `1660eff1a996e3ec08a68beabc19a621409667b0:Friedland/Workstreams/RECT-H3/2026-12-16/twelve-sixtyfive-and-seam-atlas/`。
- HALL_WINDOW、NARROW_WINDOW、CENTERED：
  `58927f725f961e631b70391e5c009c50cb93fe14:Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/`。
- SIX_GATES：
  `770ee67351d44ac9d36489d8f7579c205863e9e1:Friedland/Workstreams/RECT-H3/2026-12-16/six-row-closure/`。
- HIGHER-actual-fibre：
  `6c6971e637e7ccc61339e0b47ff33a7be96c4865:Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3/HigherFibre/`。
- SIXTYFIVE、BALANCED_HESSIAN：上記 fc29f194 の `2026-12-16/twelve-sixtyfive-and-seam-atlas/`、
  `2026-12-16/balanced-hessian-and-third-gap/`。

固定入力を `refs/` に抜き出した上で以下を実行。前者は整数ゲートのみ、後者は整数ゲートと有限体の消去。再生の実測 wall は前者 6.100 s、後者 13.254 s（ピークメモリは未計測）。両ログは固定のファイルとバイト一致。

```sh
sha256sum -c PINNED-SHA256SUMS
python3 -B refs/braid_window.py > braid_window.replay.log
cmp refs/braid_window.log braid_window.replay.log
node refs/upper47.mjs > upper47.replay.log
cmp refs/upper47.log upper47.replay.log
```
