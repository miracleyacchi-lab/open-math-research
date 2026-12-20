from pathlib import Path
from hashlib import sha256
import re

r=Path.cwd()
o=r/'h3-implementation-first/compact-handoff'
p=r/'h3-recovered-dec19/Friedland/Workstreams/RECT-H3'
k=Path('/tmp/h3-external-spec/package')
s=r/'h3-implementation-first/endpoint-sprint'
f=r/'h3-implementation-first/endpoint-followup'
low=r/'h3-implementation-first/lowdeficit-third'
def emit(name, introduction, items):
    entries={key:source.read_bytes() for key,source in items}
    assert len(entries)==len(items)
    parts=[introduction.encode('utf8')]
    for key,b in entries.items():
        b.decode('utf8')
        parts.extend((f'\n=== BEGIN {key} bytes={len(b)} sha256={sha256(b).hexdigest()} ===\n'.encode(),b,
                    f'\n=== END {key} ===\n'.encode()))
    raw=b''.join(parts);(o/name).write_bytes(raw)
    extracted={}
    for m in re.finditer(rb'^=== BEGIN (.+) bytes=(\d+) sha256=([a-f0-9]{64}) ===\n',raw,re.M):
        data=raw[m.end():m.end()+int(m[2])]
        assert sha256(data).hexdigest()==m[3].decode()
        extracted[m[1].decode()]=data
    assert extracted==entries
    print(name,len(entries),len(raw),sha256(raw).hexdigest())
row2=p/'2026-12-17/PaperProofFromH3-Integrated/Axes/PROOF.md'
a=p/'2026-12-17/PaperProofFromH3-LeanRound127/Axes'
geometry=[
 ('INTEGER_CENTRED.md','core-seam-and-repeated-eigenslot'),
 ('SIX_ONE.md','core-seam-and-repeated-eigenslot'),
 ('SEVEN_EIGHT.md','seven-eight-closure'),
 ('FLANK9.md','nine-ten-and-core-fans'),('FLANK10.md','nine-ten-and-core-fans'),
 ('ELEVEN.md','eleven-hundred-and-fourth-gap'),('TWELVE.md','twelve-sixtyfive-and-seam-atlas')]
first=[('MASTER-ROW2-ORIGINAL.md',row2),('FIRSTAXES-BACKWARD-ORIGINAL.md',p/'2026-12-17/PaperProofFromH3-BackwardLedger/FirstAxes/PROOF.md')]
first.extend((name,p/'2026-12-16'/d/name) for name,d in geometry)
first+= [(n,a/n) for n in ('FirstAxesTerminal127.lean','BoundaryPlateau.lean','INPUT_SHA256')]
first+= [(q.name,q) for q in sorted((k/'FIRST-SIX/src').glob('*.lean'))]
first+= [('FIRST-SIX-SOURCE-PINS.tsv',k/'FIRST-SIX/SOURCE-PINS.tsv'),('FIRST-SIX-BUILD-ORDER.txt',k/'FIRST-SIX/BUILD-ORDER.txt'),('lean-toolchain',k/'BASE/lean-toolchain'),('official-root-types.log',Path('/tmp/h3-conn/logs/H3ReoptRootAudit.log'))]
emit('Gemini-FIRSTAXES-原証明.txt','''FIRSTAXES 独立引き継ぎ（第4版・UTF-8、巨大ログなし）

対象は厳密な公式区間、4≤a≤12、c≥L+5、L=a+b−2。統合証明の行2原文を全文収録し、逆算原資料、主要な実幾何原文、SIX_ONE型のLean閉包、実終端127、および最新の公式型を添付した。原文が参照する巨大な有限証明書や全ての引用元は含めない。その枝の入力が足りないときは R と明記し、数値件数や引用を精密なLean証明として置き換えない。

原文の固定パスは d367950139538e540e52769a5f49dd9bf3ef0db7 の PaperProofFromH3-Integrated/Axes と、行2原文内の各参照コミット。Leanは4.33.1、mathlib 0df444a360eaa60ab8c11dca51a86af692955474。原文では 127 は旧非パラメトリック Scope を使う。最新の PaperRows.firstAxes は tail をもつので exact 型は official-root-types.log を優先し、旧型をそのまま import で代用しない。

着手順：Strict＋E≤Lは既存の実終端。区間の整除は既存の実格子定理へ。6行長軸のSIX_ONEは同じ所有腕・外側枠・受信先を固定し、ActualGrid143/ReceiverToGrid145の各仮定に実際の構成を供給する。独立に選んだ配置を結合しない。a=7〜12の各幅は原文の別ケースをそのまま辿る。巨大全域がこの資料の時点でKになったものではない。上位枝や出典を利用する際も正しい幅・欠損・低側区間の仮定を確認する。公式提出なし。
''',first)
third=p/'2026-12-17/PaperProofFromH3-ThirdAndSmallAxes'
band=[('BAND-IMPLEMENTATION.ja.md',s/'BAND/BAND-IMPLEMENTATION.ja.md')]
band+=[(n,third/'Third'/n) for n in ('THIRD.md','BRIDGE.md','third.py','quick.cpp','REPLAY.log','SHA256SUMS')]
band+=[(n,third/'Main'/n) for n in ('BAND-LIFT.ja.md','live_manifest.py')]
band+=[('BAND.md',p/'2026-12-16/seven-eight-closure/BAND.md'),('select980.py',low/'select980.py'),
       ('BandEndpointInput.lean',s/'BAND/BandEndpointInput.lean'),('emit_descriptors.py',s/'BAND/emit_descriptors.py')]
band+=[(n,f/'BAND'/n) for n in ('BandExactKernelStep.lean','BandPivotKernelBasis.lean','BandConormalTransport.lean','BandRawCoordinates.lean','BandLiteralConormal.lean')]
band=[(n,(o/'BAND'/n) if n in ('BandRawCoordinates.lean','BandLiteralConormal.lean') else q) for n,q in band]
band+=[(n,k/'LOWD-PLATEAU/src'/n) for n in ('ModularLift.lean','ProjectedTangent.lean','LowDeficitLift127.lean')]
emit('Gemini-BAND-生成規則と接続.txt','''LOWDEFICIT 内 THIRD / BAND（UTF-8、巨大数値ログなし）
第三ギャップ c=L+3 とは別。生成規則・元の証明・Lean接続だけを収録。端点表980件とthird.tsvは先に渡した数値パックで別管理する。このテキストからthird.py、quick.cppを取り出し再生できる。選別の正本：third.tsv SHA256 7462636b627642e25ea980349382034ea4e4f50bf059f6e67d27816ba9ff11d6。BAND-980.in 39124d88bc71aa5e6093a5f2f211a8b7333ee9ae3e02cf29609919a955ef9578。BAND-980.log 99bc14e8eb9d0e7be4d2bce4dfeb8b42c08756dc5ae54d61b1ebab019d7682ba。

最初の実端点は (13,13,95;135)、L=24,E=34,f=10, seed=1,lag=0,40窓。全窓の核が載る前に端点証明だと言わない。ExactKernelStep・PivotKernelBasis・BandConormalTransportは両検証済み；RawCoordinatesとLiteralConormalは実装中。現物の X,Y,Z と各窓の厳密な可逆消去を結び、核の包含だけでなく全体を覆うことを検査。既存の標数0への輸送は字面の元の整数接行列を使う。BANDが成立した同じRの最大c以下への射影のみ。638 reduced tailは別の実証人。
''',band)
