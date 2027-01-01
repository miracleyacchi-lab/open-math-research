# Erdős 1052　2027 年 1 月 1 日の研究記録

**未解決。** ユニタリ完全数そのものの有限性・無限性、K の絶対上界はいずれも証明していない。今回の部分結果は紙上の証明で、第三者査読・形式検証は未実施。

* [安定無限積と付値の近似解](stable.md)　12 月 30 日の stable.md が残した極限集合の存在について、無限指数を許す必要条件を実現。実際の完全数列への持ち上げは未解決。
* [共通行の重み付き密度](density.md) と [平均相対誤差](mean.md)　尾が消えない場合の同時供給。前者はより大きな組を許し、後者は行数を漸近評価する。
* [小規模検査](check.py)　Python と SymPy。j=5,...,10 の 6 件、異なる素数集合は 2 通り。いずれも assert 通過。j=7 では $m=7000000000000$, $r=2536624999999999$、$\sigma^*(mr)=20297954428843546000000000000$。近似列の証明はこの検査に依存しない。

## 文献の照合

[OpenAI math PR 12](https://github.com/openai/math/pull/12) の作成側コミット c2ab1aacf3956511db957253dc2a81f987ce529a は日本時間 07:12:31、main 統合 a2bbc6fd79ca59f967fa6599169d1e688ca75185 は 07:34:17。午前 7 時台の分まで含めた。次の PDF は統合版に固定した。

1. Primitive roots for every admissible integer base, Theorem 1.1 と pp. 7–8。底 2 で $\gg X/\log^2 X$。前回の導出については、$p\le L/2$ の原始根素数の積 M で $\log M\gg L/\log L$、[鎖の補題 B](../grh-chebotarev-20261230/chains.md) で尾は $\exp(-cL/\log L)$ 以下。分母対数の漸化式 $h'\le C(h+\log(2i)+1)\log(h+\log(2i)+2)$ から $\log(2\ell_{(i)})=O(i\log(2i))$。実際 $u=\log(h+\log(2i)+3)$ の増分が $O(1+\log u)$ なので i 回後に $u=O(i\log(2i))$。$L=\lceil\exp(C'i\log(2i))\rceil$ として $C'$ を十分大きく取れば未処理の長い鎖と偶数成分の対数和は常に $e^{-h}/16$ 以下。短い鎖が i 本未満なら部分積が 2 未満で分母 $\le e^h$ なので短い鎖がさらに必要となる。最小先頭 x はその残差と各寄与 $\le2/(x-1)$ より $x\le1+8ie^h$。従って上の漸化式が適用できる。この応用は引用定理を入力とする。
2. The extended Riemann hypothesis for Dedekind zeta functions, Theorem 1.1。末尾の証明は Lemma 3.3 と Theorems 5.5, 5.6 の同一族に対する上下界の矛盾を使う。これを採用すれば Hooley に必要な全ての Kummer 体の GRH が含まれる。
3. The arithmetic tensor curve VII, Theorem 1.1、§2.1、Theorems 1.3 and 1.1 の証明。階数 1 の自明指標を選べる。**独立な再証明として二重に数えない**。guide の冒頭と Paper I の [60, Theorem 1.1] の使用箇所では Dedekind の結果が入力になっている。
4. 以上の GRH を採用した場合は [既存の強い評価](../chain-heights-20261230/growth.md) が優先される。$K\ll_\eta(3.09204+\eta)^b$ の b は極大鎖の本数であり、この右辺は絶対定数ではない。新しい三証明は上記プレプリントを使わない。
5. [lania980 の有界 defect](https://gist.github.com/lania980/9a48976afd8a1b3933863102d2422960)、[bounded-box reductions](https://arxiv.org/abs/2605.20475)、[Hooley の定理の記述](https://arxiv.org/abs/2505.05601)。固定パラメータでの有限性から全体の有限性は出ない。

### 調査範囲

本文抽出と全文キーワード検索、関連する定理・証明箇所の照合を区別する。下表のページ数は pdfinfo と抽出ページ区切りが一致。英語の unitary perfect number または Erdős と 1052 の近接検索で直接の一致はなかった。これは関連手法がないことの証明ではない。全論証の逐行検証や Lean ビルドは行っていない。算術テンソル曲線の XXI, XXII, XXV, XXVI, XXVIII は GitHub 転送エラーで本文未取得。旧研究全体の網羅も主張しない。

|PDF|頁|Git blob|
|---|---:|---|
|[art](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf)|92|dc2342d776f280e81d73ffa5a8eaf7b8f51745df|
|[ded](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf)|145|6d405a2fb3399f6a47c2b7ce703a712a78b405cd|
|[guide](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/guide/guide.pdf)|36|b760b7db251b8a0df1c07495f1adbe984229efe5|
|[I](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.pdf)|410|ffd96f4f9600c87a8381763351bfec38b36e9598|
|[II](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/II/paper.pdf)|291|4794abd3c43de98a79d6a02ee30ca55ca0e99cfa|
|[III](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/III/paper.pdf)|207|ea1fcb975f5dd360c9d5e99e64275f9d3e184504|
|[IV](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/paper.pdf)|159|1d9f14f9701bf51999c819dd8e0ff9c4e0d35f86|
|[V](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/V/paper.pdf)|522|a74ab479d9ed5d0f4427e524beacb89e3d609048|
|[VI](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VI/paper.pdf)|850|c3d3434bcde850ef4c29696e58029912adbdcf45|
|[VII.A](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.pdf)|434|9868aded774788eece0534df65db60f75f306215|
|[VII.B](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/paper.pdf)|542|f15e5e76ab6d07b1e2661abe794dd5bc68b90abe|
|[VII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.pdf)|218|58eff27cacc58b5120ef6e0831872c821a3fa088|
|[VIII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VIII/paper.pdf)|74|cdf90da8ebabe439d58313c79b6268db46252ceb|
|[IX](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/IX/paper.pdf)|57|be34535d60a2e84300c76c27419ed5491c80acd0|
|[X.A](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X.A/paper.pdf)|244|6d46112fe17111617dc0af47a1cfa0645a081fe2|
|[X](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.pdf)|56|eb81ac0d47de18c1e49ee00eba66cf6887f88f29|
|[XI](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XI/paper.pdf)|436|f7c627c7c281eb6b822262a9a880b9bf93565230|
|[XII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XII/paper.pdf)|330|fb757ab433a612e7597bfcbf5f7021766d0c4cab|
|[XIII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIII/paper.pdf)|456|7f2df3fc1bb594b7f27cff674bcb1c5a87f03295|
|[XIV](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/paper.pdf)|294|ce6d7c9838babcdb55572536b69f73ba0da2918e|
|[XV](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XV/paper.pdf)|65|dbdbc65a30da58bb678d1b69397a4bdb037638c9|
|[XV.A](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.A/paper.pdf)|651|2d91c9ad0e274683dbeff3bc25d0649a42c2586f|
|[XV.B](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.B/paper.pdf)|382|c9704acc36018f2048a54985e89d06865d722066|
|[XVI](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI/paper.pdf)|217|7c053b7ac8d40c68148d80923641736ad779771a|
|[XVI.A](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.A/paper.pdf)|80|eab676229c5d7579b51ff178b6cd7f95424ec2ab|
|[XVI.B](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.B/paper.pdf)|148|766809222fede462e67bae71f761f94b3a38e6b5|
|[XVI.C](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.C/paper.pdf)|198|cbc1d2b54f01109f82c5ea7d2e5c387e3a17d6f2|
|[XVI.D](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.D/paper.pdf)|39|6513fe7ce6062718596d7547baf7fe2b63f5756a|
|[XVII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVII/paper.pdf)|267|dad76a3315f44b20ce4bf3c23d23db47ddb7c69a|
|[XVIII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.pdf)|66|8af3c08e1eebb65110298676e885b69c69f99a95|
|[XIX](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.pdf)|386|f8768c166f75919aa91f79a10c924b99ab3518b0|
|[XX](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.pdf)|92|ecb67d91f123da31b1e6951e4efb99cab7cf782f|
|[XXIII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIII/paper.pdf)|354|3e35122ece9c6983bb5bdf44001d90e0361149f1|
|[XXIV](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIV/paper.pdf)|34|346b0ca0d701f0073abe4b53cb5ed3de61df7005|
|[XXVI.A](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI.A/paper.pdf)|976|4ca1444869b52cd055fcae7d972921fc127c7ce1|
|[XXVII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVII/paper.pdf)|117|dd19ad0c22cff5a3f7da798551e033e27d039490|
|[XXIX](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/paper.pdf)|850|0dac33a69538580753a953e5dca3ce8b7e30d961|

### 以前の研究で本文を取得した関連資料（抜粋）

- [chain-heights-20261230/README.md](../chain-heights-20261230/README.md)
- [short-chains-20261230/README.md](../short-chains-20261230/README.md)
- [common-parents-20261230/README.md](../common-parents-20261230/README.md)
- [common-parents-20261230/growth.md](../common-parents-20261230/growth.md)
- [chain-heights-20261230/growth.md](../chain-heights-20261230/growth.md)
- [common-parents-20261230/concentration.md](../common-parents-20261230/concentration.md)
- [common-parents-20261230/stable.md](../common-parents-20261230/stable.md)
- [chain-heights-20261230/supply.md](../chain-heights-20261230/supply.md)
- [grh-chebotarev-20261230/transfer.md](../grh-chebotarev-20261230/transfer.md)
- [grh-chebotarev-20261230/chains.md](../grh-chebotarev-20261230/chains.md)
- [common-parents-20261230/escape.md](../common-parents-20261230/escape.md)
- [short-chains-20261230/progressions.md](../short-chains-20261230/progressions.md)
- [short-chains-20261230/supply.md](../short-chains-20261230/supply.md)
- [absolute-k-20261230/README.md](../absolute-k-20261230/README.md)
- [grh-chebotarev-20261230/README.md](../grh-chebotarev-20261230/README.md)
- [chain-heights-20261230/tail.md](../chain-heights-20261230/tail.md)
- [short-chains-20261230/finite.md](../short-chains-20261230/finite.md)
- [short-chains-20261230/singletons.md](../short-chains-20261230/singletons.md)
- [chain-heights-20261230/search.md](../chain-heights-20261230/search.md)
- [short-chains-20261230/common.md](../short-chains-20261230/common.md)
- [absolute-k-20261230/new/ordinary.md](../absolute-k-20261230/new/ordinary.md)
- [absolute-k-20261230/new/two-paths.md](../absolute-k-20261230/new/two-paths.md)
- [grh-chebotarev-20261230/binary/README.md](../grh-chebotarev-20261230/binary/README.md)
- [absolute-k-20261230/new/search.md](../absolute-k-20261230/new/search.md)
