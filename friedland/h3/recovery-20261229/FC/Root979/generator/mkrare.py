S=['import Details960',open('head').read(),'open FCCheck']
Z=[]
for i,t in enumerate(open('late')):
 a,b,c,r,l,e,d,s=map(int,t.split())
 v=open('after').read().splitlines()[i].split()
 assert v[:3]==list(map(str,(a,b,c)))
 if (a,b,c)==(27,193,433):
  Z.append('last')
  continue
 Z.append(f'pt{i}')
 S.append(f'theorem pt{i} (h:Need {a} {b} {c}) : False := by')
 if d<20:
  S.append('  apply twoReject h\n  unfold TwoLite40.accept u5OriginalRealTwoPacketSeatsDec26\n  dsimp only\n  decide +kernel')
 elif v[3]=='range10':
  S.append('  exact singleBill (j:=10) h (by decide +kernel) (by decide)')
 else:
  S.append('  apply nineReject h <;> decide +kernel')
S.append('theorem resolveAll (last : Need 27 193 433 → False) (v:ℕ×ℕ×ℕ) (listed:v∈FCCheck.extra) : ¬Need v.1 v.2.1 v.2.2 := by\n  simp only [FCCheck.extra,List.mem_cons,List.not_mem_nil,or_false] at listed\n  rcases listed with '+'|'.join('rfl' for _ in Z))
S.extend('  · exact '+z for z in Z)
S.extend(['#print axioms resolveAll','end RectangularH3.Upper.Ridge.FC'])
open('Rare962.lean','w').write('\n'.join(S)+'\n')
