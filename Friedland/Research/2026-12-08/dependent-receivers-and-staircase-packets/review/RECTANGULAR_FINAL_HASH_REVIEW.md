# Rectangular extension: 独立レビュー

日付: 2026-12-08 JST。担当: literature agent。

## 固定対象

- 対象: `/workspace/scratch/811277683bbe/dependent_marked_continuation/RECTANGULAR_EXTENSION.md`
- SHA-256: `d88cd414271a184b0e2635f40a0539bc067a63b50a75fa6a64895f5b45d1f4e4`。
- 依存主証明 SHA-256: `1cc899ed7bbe1113495752bbd4b002c856eec0aa8eed1ee3d060b4799e128806`。

**判定: 主証明の独立レビューを前提に、全 c≥1 への記述された直接拡張に欠落を認めない。** 原稿・repository は変更せず、新規テストも行っていない。

主張は b=2s+3、t=3s+3、h=s+2 に対する

\[
f_3(b,c,t,E)=[3h(c-b+1)-3E]_+
=[3bc-t(b+c+1)-3E]_+.
\]

二つの右辺の一致は 3b−t=3h と t(b+1)=3h(b−1) による。unmarked generic rank だけから marked-arm statement を推定していない。

## 1. 依存域 b−1≤c≤t

r₀=t−c、k₀=c−b+1 は非負で r₀+k₀=s+1、2r₀+3k₀=c。t=3(s+1) labels を r₀ 個の three-label/two-dimensional packets と k₀ 個の three-label/three-dimensional blocks に分けられる。

各 packet は主 theorem の Nᵢ⊕Nⱼ⊕Nₖ=L により kernel が零。残る 3k₀ singleton normals は direct sum であり、own conormal の dimension は 3k₀h。各 surviving C³ block 上では、その三 labels が full tangents、他の t−3=3s labels が actual third-only arms を課すので、主証明 Lemma 2 が正確に当てはまる。

relabel された各 block の full-rank open と normal direct-sum opens は、同じ unrestricted pair variables と separate supported probe variables の product 上で非空である。従って一つの共通 pair tuple で全 blocks を処理できる。E₀=k₀h probes による evaluation map は 3k₀h 次元の conormal と同じ次元の target を結ぶ isomorphism なので、任意 prefix も optimal rank となる。k₀=0 の境界は own tangents のみで既に full span である。

## 2. 独立域 c≥t

t 個の marked columns を coordinate vectors とすると、own conormal は t 個の Nᵢ と c−t 個の L の direct sum である。marked columns を三つずつ分けた s+1 blocks は前節と同じ mixed-arm lemma で処理できる。

free column の L を h 個の actual evaluations で消す別の非空 open も正しい。固定した h-dimensional Y⊂B に対し dim(B/Y)=s+1 で、t=3(s+1) 個の products が A⊗(B/Y) の basis を成す actual coordinate witness が存在する。この条件は pair variables 上の非零 determinant であり、他の opens と同時に成立する。Y の basis y₁,…,y_h で評価して零となる L の元は (P+A⊗Y)⊥ の元なので零である。

総 probe 数 h((s+1)+(c−t))=h(c−b+1) と、own conormal dimension th+3h(c−t)=3h(c−b+1) が一致し、同じ prefix argument が適用できる。既存 intermediate triple theorem と重なる独立域を新たな original-format coverage として数えていない。

## 3. c<b−1 への射影

c=b−1 では全 labels を two-dimensional packets に入れられ、own full tangents が既に全空間を張る。第三因子の surjection π を取ると、各 tangent の三 arms は projected rank-one factors の三 arms に一致する。特に third-arm variations は小さい第三因子全体へ写るので、tangent span の image は ambient space 全体となる。

π は finitely many marked z vectors を零にしない一般の surjection として選べる。任意の射影で一部が零になった場合も、原稿が述べる polynomial minor の perturbation で非零 factors へ移せる。従って actual generic conormal は零であり、positive-part formula と整合する。

## 範囲

c=b は主 odd-square receiver、c=b−1 は familiar full-tangent count の actual witness に戻る。pair parameters を b>2s+3 に変えた場合の正の packet kernels は、この c-extension によって消したことにはならない。全 global allocations 又は元予想全体を解いたとの主張もない。
