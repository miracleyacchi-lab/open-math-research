# X.2 / 1616 固定補完ラベルでの実拘束点

既合格 1521 の Origin-facing P/R 読戻しと実列の補完、1444 の hInv 等は凍結。
この回は 1521 の「証人ごとに OC, EC, e を存在で選ぶ」構成を、
**先に固定した同じ OC, EC, e** の下で実 Out 補完と元 J を再構成する
具体的な経路に変更。未受理 source と合格 receipt は分離する。

- FixedBasisR3: `x2_cotype_fixed_source_completion1616`。
  固定 e と `card WP + card OC = finrank Ospace` から、同じ実 W0 と
  cleared D*W′ を残して Out 補完と全体の残りを選ぶ。Out基底は実 Out のもの、
  最後の正方行列は元 e で列を戻して det≠0。下流の複数の証人は同じ ring
  に属するためにこの固定ラベル版を使う。r1 は有限型のインスタンスの
  影響を除いた r2 に未起動のまま差替え。r2 は証明本体・許容3公理まで進んだが、
  外側の letI 2件の lint が strict 失敗（5.117秒、2,340,252 KiB）、K未実施。
  r3 はその2件だけを let に変更し、strict 4.326秒 / 2,353,556 KiB、
  監査 4.332秒 / 2,318,776 KiB、独立 13.123秒 / 2,028,664 KiB、標準3公理で受理。
  olean SHA256: 22c8313abb40937cf159abff9cfcad216c3a5e18e812ac2a4834835f1a7aa13e。
- FixedMarked / FixedOwner: 同じ星点の reciprocal（basicのみ、非basicは1）
  と同じ分母払いを上記へ供給し、実 Out 補完を構成。受理済み
  `x2_cotype_owner_raw_admission1444` により実 J を元 Next/Out/Own
  の係数から文字通り再構成。補完型・e・slope/speed/z/anchor・W/W′/WC
  を証人ごとに交換しない。依存待ち。
- FixedCommon: 上記を一つの ambient x の全 owner に適用し、
  `t∘inl=x`、元レコード `encodeNative0245 A`、同じ固定 e の Guard を
  返す実組立候補。実 W′/WC の座標を W の元 span 所属から解き、実 W′ 列に戻す。NativeKernelCondition は新仮定にせず、実 (77)
  の元 incoming kernel = W と Pnext の literal Next kernel により導く。
  `queue_ready.sh` は未受理の次段を、前段の shared acceptance がある時
  のみ投稿する（Lean は起動しない）。

Retained (77) の受理待ちは root の既存リプレイ資産を指す。今回の重複チケットは未起動のまま撤回。
未供給：実 (77) と cotype の一つの x の各 owner の次元・Out/Next 幾何、
実 W′ 選択と WC の係数、同じ元 g,p の第三全標点・分母・pivot、
同じ ring 上の実 H0/Hall rank-open への戻し、元 M,d,L の h0/hRead。
この source 群だけで hG・無条件 GridSpan・公式除外を主張しない。

H0 の個別非零評価について Hall 担当と依存を確認。選択した core 列の
`nativeProfileMatrix0245` は i,j の実列と g の y-pivot、g,p の z-pivot にだけ
依存。これらを同じ固定 e の raw に戻せば、他 owner で必要な
NativePivotGuard の slope/anchor 条件は元有限ラベルに単射を割り当てればよい。
その個別非零評価では、inactive owner の全 source det/NativeKernelCondition
を仮定する必要はない。全 owner の真の Guard principal-open は別途一つの
実 (77) seed で証明し、**同じ raw 環**上で H0/Hall の多項式と積を取る。
これにより inactive owner の cotype chart を局所 H0 点で別々に貼ることは不要。
この読み戻し・同時化の実装と検証は未達。
