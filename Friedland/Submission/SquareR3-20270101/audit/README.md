# 正方 H2 の提出記録（2027-01-01）

[PR #296080](https://github.com/lefttosolve2/open-math-agents/pull/296080) の [提出時点](https://github.com/miracleyacchi-lab/open-math-agents/tree/e15879751494e216edcbb50f045dcb34c48e9c2a)。既存の5ファイルを除き、今回の追加は縮約 16 本、証明 39 本。正方 H2 全体の完了や上流へのマージを意味しない。

Lean 4.33.1、[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) と [公式チェッカー](https://github.com/lefttosolve2/open-math-agents/blob/625f40beb5d1e1f3ac06961835f9d9b20c05d59a/tools/check.sh) を固定した。各ファイルの親縮約を配置し、OMA_LINT_MERGED=1 で個別検査した。ジョブに複数のファイルが含まれる場合、後続検査の停止と先行ファイルの合否を区別した。提出したのは verdict が accepted かつ ok が true のものだけ。検査結果は [verdicts.json](verdicts.json) に収録。提出時点のフォーク直下でこのディレクトリの SHA256SUMS を指定して sha256sum -c で照合できる。

## R3 以下の範囲

H3.R1.H1 の40組、H3.R1.H2 の46組、H4.R1.H1 の21組、H4.R1.H2 から分けた9組の計116組中、73 組を提出。これに加え H4.R1.H2.R1.H4 の一般部分も提出した。子がすべて揃った縮約の対象は H3.R1.H1.R1.H3、H3.R1.H2.R1.H1、H3.R1.H2.R1.H2.R1.H1、H3.R1.H2.R1.H2.R1.H2、H3.R1.H2.R1.H2.R1.H3、H3.R1.H2.R1.H2.R1.H4.R1.H4、H3.R1.H2.R1.H2.R1.H4、H3.R1.H2.R1.H2、H3.R1.H2、H4.R1.H2。

## 未提出の末端と (a,m)

- H3.R1.H1.R1.H4.R1.H4.R1.H1  (13,27)
- H3.R1.H1.R1.H4.R1.H4.R1.H2  (11,31)
- H3.R1.H1.R1.H4.R1.H4.R1.H3  (13,30)
- H3.R1.H1.R1.H4.R1.H4.R1.H4  (9,41) (9,70) (10,36) (10,37) (10,76) (10,77) (11,45) (11,60) (11,85) (11,144) (12,33) (12,34) (12,45) (12,46) (12,70) (12,71) (12,145) (12,146) (13,33) (13,36) (13,41) (13,48) (13,66) (13,83) (13,108) (13,153) (13,258)
- H4.R1.H1.R1.H4.R1.H3  (15,26)
- H4.R1.H1.R1.H4.R1.H4.R1.H1  (19,23)
- H4.R1.H1.R1.H4.R1.H4.R1.H2  (21,23)
- H4.R1.H1.R1.H4.R1.H4.R1.H3  (23,23)
- H4.R1.H1.R1.H4.R1.H4.R1.H4  (17,35) (18,26) (18,28) (20,34) (21,26) (22,25) (22,26) (23,24) (23,26)

## 検証記録

|ファイル（R3 以下）|検査ログ|
|---|---|
|H3.R1.H2.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53077601541/job/164359558997)|
|H3.R1.H2.R1.H1.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53081256971/job/164371290950)|
|H3.R1.H2.R1.H1.R1.H3.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53081256971/job/164371290628)|
|H3.R1.H2.R1.H1.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53081256971/job/164371290799)|
|H3.R1.H2.R1.H1.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53081256971/job/164371290804)|
|H3.R1.H2.R1.H1.R1.H4.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53081256971/job/164371290950)|
|H3.R1.H2.R1.H2.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53083101356/job/164377207031)|
|H3.R1.H2.R1.H2.R1.H4.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53083283017/job/164377801969)|
|H4.R1.H2.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53083727363/job/164379183045)|
|H4.R1.H1.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53083327485/job/164377939678)|
|H3.R1.H1.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53083377128/job/164378099990)|
|H4.R1.H2.R1.H4.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53083788288/job/164379376225)|
|H3.R1.H2.R1.H2.R1.H2.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53084886744/job/164382865031)|
|H3.R1.H2.R1.H2.R1.H2.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53084886744/job/164382865031)|
|H3.R1.H2.R1.H2.R1.H4.R1.H4.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53084983782/job/164383179704)|
|H3.R1.H2.R1.H2.R1.H4.R1.H4.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53084983782/job/164383179697)|
|H3.R1.H2.R1.H2.R1.H1.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53084886744/job/164382864779)|
|H3.R1.H2.R1.H2.R1.H1.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53084886744/job/164382864779)|
|H3.R1.H2.R1.H2.R1.H3.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53084886744/job/164382865108)|
|H3.R1.H2.R1.H2.R1.H3.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53084886744/job/164382865108)|
|H3.R1.H2.R1.H2.R1.H3.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53084886744/job/164382865108)|
|H3.R1.H2.R1.H2.R1.H2.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089058105/job/164396111420)|
|H3.R1.H2.R1.H2.R1.H1.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089058105/job/164396111677)|
|H3.R1.H2.R1.H2.R1.H4.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089058105/job/164396111621)|
|H3.R1.H2.R1.H2.R1.H2.R1.H4.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089158681/job/164396426083)|
|H3.R1.H2.R1.H2.R1.H3.R1.H3.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089158681/job/164396426083)|
|H3.R1.H2.R1.H2.R1.H3.R1.H4.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089158681/job/164396426083)|
|H3.R1.H2.R1.H2.R1.H1.R1.H3.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089158681/job/164396426419)|
|H3.R1.H2.R1.H2.R1.H1.R1.H4.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089158681/job/164396426419)|
|H3.R1.H2.R1.H2.R1.H2.R1.H3.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089158681/job/164396426419)|
|H4.R1.H2.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53089058105/job/164396111662)|
|H4.R1.H2.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53090408825/job/164400387701)|
|H3.R1.H2.R1.H2.R1.H4.R1.H3.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53090408825/job/164400387895)|
|H3.R1.H2.R1.H2.R1.H4.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53090408825/job/164400387802)|
|H4.R1.H2.R1.H3.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53090408825/job/164400387894)|
|H3.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53092446926/job/164406862055)|
|H3.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095441896/job/164416263577)|
|H3.R1.H2.R1.H2.R1.H4.R1.H4.R1.H3.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095441896/job/164416263320)|
|H3.R1.H1.R1.H4.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095617843/job/164416812944)|
|H4.R1.H1.R1.H4.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095740725/job/164417204325)|
|H4.R1.H1.R1.H3.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095251916/job/164415676197)|
|H3.R1.H1.R1.H4.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095617843/job/164416812921)|
|H3.R1.H1.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095251916/job/164415676213)|
|H3.R1.H1.R1.H4.R1.H3.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095617843/job/164416812894)|
|H3.R1.H1.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095251916/job/164415675831)|
|H4.R1.H1.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095251916/job/164415676138)|
|H4.R1.H1.R1.H4.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095740725/job/164417204013)|
|H4.R1.H1.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095251916/job/164415676111)|
|H3.R1.H1.R1.H4.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095617843/job/164416812642)|
|H3.R1.H1.R1.H3.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53097444436/job/164422529647)|
|H4.R1.H1.R1.H4.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53095740725/job/164417204339)|
|H3.R1.H1.R1.H4.R1.H4.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53098262531/job/164425095144)|
|H3.R1.H1.R1.H3.R1.H1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53097444436/job/164422529894)|
|H4.R1.H1.R1.H4.R1.H4.R1.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53098262531/job/164425095335)|
|H3.R1.H1.R1.H3.R1.H2.lean|[accepted](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53097444436/job/164422529918)|
