# G9 Step B 0857 — 同じ元ロスターでの配分

純特殊受信先（橋なし）の補集合では全 t-donor の全元ラベルが残る。
g9_stepB_special_pure_small_pay0857 は t=4,5 に対し抽象的 eligible injection なしで、
この補集合の実 chronological slot を hPay へ渡す。次元・予算と実占有行列の仮定を保持する。
g9_complete_stars_split0857 は完全整数区間を持つ元ラベル集合を、
予約除去後、二つの互いに素な正確な H/H 部分集合へ分割する。
十分大きい untouched donor の部分集合から全 bin の完全性への接続は
g9_complete_stars_of_seed0857。これらは新規証拠だが「G9全域」ではない。

次の未供給入力は、特別受信先へ割当済みの元星を除いた各 donor の全ラベルを
順序に沿って累積区間へ割当て、普通受信先、橋つき pair、最後の混合 pair に対する
recv : Fin c → T と star : Fin R → Option T を有限集合の実証人として出すもの。
各 paired bin に予約に使う全 donor（重複なし）と、その予約を外しても通常半需要を
埋める complete seed が必要。最終混合 pair には未削減の先頭 donor を循環で渡し、
特別 donor は最初の bin に留める。例外 t=4 donor を境界で分割しない。
奇数 u=2 では s=2 の唯一の特別 donor の星を一度だけ予約する別枝が必要。
局所 ledger の rank・cost と実ブロックの同時成立はこの配分と独立に残る。

Step C は各 bin について
  ∃ p : G9SameOriginalRaw0412 a b r → ℂ,
    Function.Surjective ((g9OriginalRawBlock0453 group extra l k rev (D t) (sel t)).map (eval p)).mulVec
を実際に供給する型。固定 t=4 mixed / t=4,5 pure の特殊 hPay や座標支持だけから
この rank は推論しない。無条件 GridSpan・公式切断は 0 件。

追加受理（第2封印）：
- g9_stepB_donor_budget0857 : 正確な臨界質量、元ロスターと等式層から
  u*L ≤ t*c ∧ (L-t+1)/2 ≤ v ∧ t-q+3 ≤ R。後二者を純特殊 hPay の
  hv/hN に渡せる。hCL は hL : L+2=a+b、a≤b<c から得る。
- g9_literal_bin_hsel0857 : 選択元列 q の文字通りの extra 支持が同じ bin D に入る。
  g9_literal_bin_hcover0857 : 全受信軸は自らの bin に入る。
  g9_literal_bin_unique0857 : 同じ元列は異なる二つの bin に属さない。
  recv/star に基づくこれらの証人を g9_same_original_raw_literal_dual0412
  の hsel/hcover に直接渡す。異なる行列の局所証人の混用はしない。
  ただし必要な階数を実現する具体的 star 及び hLocal は未供給。

第1・第2封印の実測（厳格/監査/K 秒、厳格ピークKiB）：
  PureRoster 5.662/2.130/5.168、2531032
  CompleteSums 2.421/2.120/5.380、2521732
  DonorBudget 3.474/2.103/5.132、2540072
  LiteralBins 3.373/2.821/5.681、3045520
ロック待機は各 module の .guard.tsv に別記録。合格済み旧モジュール再走なし。

第3封印：
- g9_stepB_special_mixed_wide_pay0857 は 6≤t・奇数需要の特殊受信先用。
  同じ元ロスターから i,β,k を除去し、橋ドナーを丸ごと除いた実 t-owner
  の幅を臨界質量と奇数余裕から証明した。元の4本の正規化橋条件と
  実 rank ledger を保持して r≥2 の消費へ接続。r=1 排除を代用しない。
- g9_odd_native_bin_eq0857 は元 singleton を連続二組にし、u 奇数時
  の最終 singleton と特殊側を同じ bin に置き、全 t-owner を単独分離する。
  g9_odd_bridge_source_injective0857 と g9_odd_bridge_source_other0857
  の循環予約を元の最後の2標識に適用すると、
  g9_odd_bridge_clean_terminal0857 が二受信先の実 owner と通常 bin の
  いずれにも橋標識が属さないことを返す。仮定 whole（予約 donor の
  通常利用は予約元 bin に限定）はまだ実 bin 選択から証明していない。
実測（厳格/監査/K秒、厳格ピークKiB）：
  MixedWide 3.369/2.091/5.622、2538248
  OddBins 2.876/2.167/5.494、2525912

第4封印で確定した純特殊・非例外 donor：
- g9_stepB_special_pure_wide_pay0857 は 6≤t の純特殊受信先に対し
  実補集合から元 t-owner をすべて確保し、臨界質量から実星の
  ceil(D_s/2) を供給。既受理の正規化実 chart に対する全正階数 hPay を返す。
  残る hRank/actual G2 とは別。
- g9_trimmed_donor_complete0857 は 1,…,w から k≥3 の一星を除く
  非例外 donor の全整数半重量区間を証明。k>w は無削減。
  同じ donor の星順序で元ラベルに輸送してから実 bin 境界に使う。
実測（厳格/監査/K秒、厳格ピークKiB）：
  PureWide 4.217/2.257/5.932、2571844
  TrimmedDonor 2.595/2.107/5.305、2525228

実配分からの最後の型（Step B）：
  recv : Fin c → T
  star : Fin R → Option T
  target : Fin R → Finset (Fin c)
  htarget : ∀ i j, j ∈ target i → star i = some (recv j)
受信先実集合 D t は Finset.univ.filter (fun j => recv j = t)。
通常星の target は元の単一軸、共有橋だけが2軸。
ペア bin の全軸をすべての普通星へ一律に加えるのは誤りである。
旧 unmasked g9LiteralBinExtra0857 は Singleton bin と全軸共有橋の
支持 surface に限る。現行 masked 版の定義は
  g9LiteralMaskedExtra0857 target i j = if j ∈ target i then 1 else 0
で、元物理摂動は target 上の軸の和。
実 ordinary 半需要 D/2・(D−1)/2、特殊の ceil(D_s/2) または (D_s−1)/2、
各予約元が全部含まれることと上記 whole を同一 schedule で証明する。
これらの実供給と Step C の全 hLocal が残る。第2段階側は未だ新規公式除外なし。

第5封印の masked 版は厳格/監査/K とも合格。
RectangularH3.ThirdG9.g9_literal_masked_bin_hsel0857 は htarget を直接消費して
同じ元列の bin 支持を返す。g9_literal_masked_extra_read0857 は明示 target 上の
物理軸ベクトル和との点ごとの等号。厳格3.230秒（3,044,932 KiB）、
監査2.640秒、独立5.981秒（2,631,004 KiB）、共有ロック待機37.574秒。
単一・対の実 target 配分及びその hLocal は未供給のまま。公式切断0。
