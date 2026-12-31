from pathlib import Path
from hashlib import sha256
W=Path(__file__).resolve().parent
I=W.parent/'h3-dot-integration-verified'
def H(p): return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert H(p)==h,(p,H(p),h)
    return p.read_text()
def once(s,a,b):
    assert s.count(a)==1,(a,s.count(a))
    return s.replace(a,b,1)
s=pin(W/'FASelected1320HighRankBandAV1_2039.lean','a078dd72839cce06c6ae59e47dcb2ab0ecc5a25ed3f9a8bf8b15846dc78af23d')
t=pin(W/'FASelected1320HighRankBandAV1_2039Type.lean','eba53abf5bf1868ffd7cb54a7300adc62a26849c99f4ba6e8a7b022c363f4c4b')
v=pin(W/'run_fa1313low95_1320high_v1_2039.sh','b4648d64eee5fbb0b054fc1d2196d29040ea140ade222267f2380621eddef72a')
pin(I/'former-bank-2039-v1'/'FORMER-BANK-ACCEPTED.sha256','5870fbf9bd10aab7bbc1186169494b2205473a7e2ca975f0c58c574ee5b5244f')
f=W.parent/'h3-dot-fa-window'/'FA-census-arithmetic-v2.tsv'
a=pin(f,'c3cbd2cced5560c1524f07713cf827ee2908850075422cf3fda175ab4d4ecf1b')
for row in ['13\t13\t64\t123\t46\t24\t63\t1\tdone1161_acceptsV\tj=3,t=1','13\t13\t66\t124\t45\t24\t65\t1\tdone1161_acceptsV\tj=3,t=1']:
    assert row in a.splitlines()
M='FASelected1313Bank123124RankBandV1_2039'
N='FA1313Bank123124RankBand2039'
s=once(s,'import FBFormerRidgeScanBridge2039\nimport QRW13SmallBankPostDPFARecord2039\n','import FBFormerBankBridge2039\nimport FinitePostDPGridPaidChecksOr2039\n')
s=once(s,'decide (x.a=13 ∧ x.b=20 ∧ (165 ≤ x.r ∧ x.r ≤ 174))','decide (x.a=13 ∧ x.b=13 ∧ (123 ≤ x.r ∧ x.r ≤ 124))')
i=s.index('def ridgeCheck2039');j=s.index('def more2039')
s=s[:i]+s[j:]
s=once(s,'[⟨bankCheck2039,bankSound2039⟩,⟨ridgeCheck2039,ridgeSound2039⟩]','[⟨bankCheck2039,bankSound2039⟩]')
s=once(s,'noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := [W13SmallBankPaid2039.common25PaidRecord]','def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := []')
s=once(s,'#print axioms ridgeSound2039\n','')
s=s.replace('FA1320HighRankBandA2039',N).replace('13 20 164 180','13 13 123 124').replace(' 13 20 :=',' 13 13 :=').replace('164 ≤ r → r ≤ 180','123 ≤ r → r ≤ 124').replace('⟨13,20,r⟩','⟨13,13,r⟩')
assert '13 20' not in s and '164' not in s and '180' not in s and 'ridgeCheck2039' not in s and 'ridgeSound2039' not in s and 'QRW13' not in s
t=t.replace('FASelected1320HighRankBandAV1_2039',M).replace('FA1320HighRankBandA2039',N).replace(' 13 20 :=',' 13 13 :=').replace('164 ≤ r → r ≤ 180','123 ≤ r → r ≤ 124').replace('⟨13,20,r⟩','⟨13,13,r⟩')
t=once(t,'#print axioms ridgeSound2039\n','')
v=once(v,'FASelected1313Low9597RankBandV1_2039|FASelected1320HighRankBandAV1_2039|FASelected1320HighRankBandBV1_2039) ;;',M+') ;;')
v=once(v,'NEXTSOURCES\n)\n',sha256(s.encode()).hexdigest()+'  '+M+'.lean\n'+sha256(t.encode()).hexdigest()+'  '+M+'Type.lean\nNEXTSOURCES\n)\n')
out={M+'.lean':s,M+'Type.lean':t,'run_fa1313bank123124_v1_2039.sh':v}
for n,p in out.items():assert not (W/n).exists(),n
for n,p in out.items():
    f=W/n
    with f.open('x',encoding='utf-8') as h:h.write(p)
    print(n,H(f))

