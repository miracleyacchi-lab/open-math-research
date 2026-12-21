from pathlib import Path
import re,numpy as np
dst=Path(__file__).resolve().parent
src=Path('h3-publish-1522/Mixed')
x=np.load(src/'BAND-large-donor-eliminated.npz')
a=np.load('h3-publish-1445/CoordinateCandidate/BAND-coordinate-seed1.npz')
st=(src/'BandMixedFoldedData1522.lean').read_text()
se=(src/'BandMixedFoldedEntry1522.lean').read_text()
def pack(a,n): return hex(sum(int(x)<<(i*n) for i,x in enumerate(a)))
def mk(start,end,tstart,tend):
 s=st.replace('namespace RectangularH3.BandCoordinate.Mixed1522','namespace RectangularH3.BandCoordinate.Mixed1522').replace('noncomputable section','namespace R'+str(start)+'T'+str(tstart)+'\nnoncomputable section')
 s=s.replace('end RectangularH3.BandCoordinate.Mixed1522','end R'+str(start)+'T'+str(tstart)+'\nend RectangularH3.BandCoordinate.Mixed1522')
 c=end-start
 U=x['I'][start:end].reshape(c,5,24); H=a['local_H']; L=a['L']; pi=x['picks']; eta=x['rest']
 V=np.array([[(-u[j]@H[j,eta[j]])%1009 for j in range(5)] for u in U])
 Q=[]
 for row,u,v in zip(range(start,end),U,V):
  for t in range(12):
   w=L[:,5+t]
   mass=sum((w[j]*u[j]%1009)@H[5+t,eta[j]]+(w[j]*v[j]%1009)@H[5+t,pi[j]] for j in range(5))
   assert list(mass%1009)==[int(row==10*t+k) for k in range(10)]
   Q.extend(mass//1009)
 assert max(Q)<2**18
 for name,num in [('u',pack(U.flatten(),10)),('v',pack(V.flatten(),10)),('q',pack(Q,18))]:
  s=re.sub(rf'(def {name}Tape : Nat := )\S+',rf'\g<1>{num}',s)
 s=s.replace('def leftRow (i','def leftRow (r : Fin '+str(c)+') (i').replace('(24*i.1.val+i.2.val)','(120*r.val+24*i.1.val+i.2.val)')
 s=s.replace('def vWeight (d','def vWeight (r : Fin '+str(c)+') (d').replace('(10*d.val+g.val)','(50*r.val+10*d.val+g.val)')
 s=s.replace('def target (t','def target (r : Fin '+str(c)+') (t').replace('t = 0 ∧ k=0','10*t.val+k.val = '+str(start)+'+r.val')
 s=s.replace('def quotient (t','def quotient (r : Fin '+str(c)+') (t').replace('(10*t.val+k.val)','(120*r.val+10*t.val+k.val)')
 s=s.replace('def aNat (t','def aNat (r : Fin '+str(c)+') (t')
 for name,old in [('leftRow','('),('vWeight','d'),('vWeight','i.1'),('vWeight','_'),('target','t'),('quotient','t'),('aNat','t')]:
  # all references
  for o in {old}:
   s=s.replace(name+' '+o,name+' r '+o)
 s=s.replace('theorem vCast : ∀ d g','theorem vCast : ∀ (r : Fin '+str(c)+') d g')
 s=s.replace('theorem aCast (d','theorem aCast (r : Fin '+str(c)+') (d')
 s=s.replace('∀ b : Fin 2','∀ (b : Fin 2)').replace('(b : Fin 2)','(r : Fin '+str(c)+') (b : Fin '+str(tend-tstart)+')')
 s=s.replace('Fin.castLE (by decide : 2≤12) b',f'⟨{tstart}+b.val, by omega⟩')
 s=s.replace('(packedD0 b)','(packedD0 r b)')
 name=f'BandFolded{start}To{end}Mark{tstart}To{tend}1552'
 s=s.replace('def leftRow r (r','def leftRow (r').replace('import BandMixedData1522','import BandMixedFoldedData1522').replace('theorem lPos : ∀ (d : Dt) (t : Ot), 0 ≤ L d (.inr t) := by decide +kernel','')
 (dst/f'{name}.lean').write_text(s)
 # Tiled (no pack): use same folded weights and calculate exact modular scalar sums.
 tile=s[:s.index('theorem packedD0')]+s[s.index('theorem folded_matches_target1522'):s.index('\n  let t : Ot :=',s.index('theorem folded_matches_target1522'))]+ '  := by\n  decide +kernel\n#print axioms folded_matches_target1522\nend\nend R'+str(start)+'T'+str(tstart)+'\nend RectangularH3.BandCoordinate.Mixed1522\n'
 tile=tile.replace('theorem folded_matches_target1522 (r : Fin '+str(c)+') (b : Fin '+str(tend-tstart)+') (k : Gt) :','theorem folded_matches_target1522 : ∀ (r : Fin '+str(c)+') (b : Fin '+str(tend-tstart)+') (k : Gt),')
 (dst/f'{name}Tile.lean').write_text(tile)
if __name__=="__main__":
 import sys
 if len(sys.argv)>1:
  mk(*(int(x) for x in sys.argv[1:]))
 else:
  mk(1,2,0,2)
  mk(0,1,2,12)
