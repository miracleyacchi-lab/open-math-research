from pathlib import Path as P
import csv,sys
from extracases import rank
done={tuple(map(int,row[:3])) for row in list(csv.reader(open('cases5823.csv')))[1:]}
rows=sorted([tuple(map(int,row[:3])) for row in csv.reader(open('base/allbounds/complete.csv')) if tuple(map(int,row[:3])) not in done],key=lambda t:t[0]*t[1]*t[2])
entries=[]; src=[]; new=[]
for a,b,c in rows[:14]:
 base=f'{a}_{b}_{c}'
 is2=P('seeds/'+base).exists()
 mod='U2'+('T' if is2 else 'V')+base
 if not P('work/'+mod+'.check').is_file() or 'replaying '+mod not in P('work/'+mod+'.check').read_text():break
 entries.append((a,b,c))
 src.append('import '+mod+'\n')
 new.append('  · exact '+('Binary' if is2 else 'Double')+f'.trimmed_grid (a:={a}) (b:={b}) (c:={c}) (r:={rank(a,b,c)}) (by decide) Trim.pass{base}\n')
n=len(new); assert n==14
limit=min(a*b*c for a,b,c in rows[n:])
print('new',n,'limit',limit)
a=P('fabproof/PlusAdvance.lean').read_text()
s="import Frontier78\n"+''.join(src)+"""
namespace RectangularH3.U2Jan.Tables79
open RankTable MultiLedger Endpoint CertificateScope
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65000
variable {a b c:ℕ}
"""
s+=f'def fresh : List Triple := '+str(entries).replace(' ','')+'\n'
s+=a[a.index('theorem admitted :'):a.index('  rcases List.mem_append.mp h with')].replace('certified','fresh')
s+='  simp only [fresh,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h\n'
s+='  rcases h with '+' | '.join(['⟨rfl,rfl,rfl⟩']*n)+'\n'+''.join(new)
s+=f"""
theorem separate : Disjoint MultiFinite157.paid fresh.toFinset := by
  have eq:fresh.all (fun t => !MultiLedger.hit t && decide (t∉Advance157.certified))=true:=by decide +kernel
  apply Finset.disjoint_left.mpr
  intro t old now
  have ne:=List.all_eq_true.mp eq _ (List.mem_toFinset.mp now)
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ne
  rcases Finset.mem_union.mp old with h|h
  · have e:=List.all_eq_true.mp all_tests.2 _ (List.mem_toFinset.mp h)
    exact Bool.noConfusion (e.symm.trans ne.1)
  exact ne.2 (List.mem_filter.mp (List.mem_toFinset.mp h)).1

def paid:=MultiFinite157.paid ∪ fresh.toFinset
def left:=whole \\ paid
theorem count:paid.card={5823+n} := by
  rw [paid,Finset.card_union_of_disjoint separate,MultiFinite157.count]
  have h:fresh.Nodup:=by decide +kernel
  rw [List.toFinset_card_of_nodup h]
  decide +kernel

theorem covered (h:(a,b,c)∈paid) :
    (a,b,c)∈whole ∧ GridSpan a b c (expected a b c) := by
  rcases Finset.mem_union.mp h with m|m
  · exact MultiFinite157.proved m
  have t:=List.mem_toFinset.mp m
  exact ⟨RankTable.mem.mpr (valid t),proved t⟩

theorem exact_count:left.card={50195-n} := by
  have sub:paid ⊆ whole:=by rintro ⟨a,b,c⟩ h;exact (covered h).1
  rw [left,Finset.card_sdiff_of_subset sub,RankTable.exact_count,count]

"""
s0=P('fabproof/PlusFinite.lean').read_text()
s+=s0[s0.index('theorem finite_iff'):s0.index('#print axioms count')].replace('(proved e)','(covered e)')
s1=P('fabproof/PlusBand.lean').read_text()
h=s1[s1.index('open Row in'):s1.index('theorem prev')].replace('2080','2125').replace('2124',str(limit-1)).replace('∈Advance157.certified','∈(fresh ++ Advance157.certified)').replace(') 17) 17',') 18) 18').replace('b<17','b<18').replace('n:=17','n:=18').replace('25≤c','26≤c')
s+=h+f"""
theorem below (f:finite a b c) (v:a*b*c<{limit}) :
    GridSpan a b c (expected a b c) := by
  by_cases h:a*b*c<2125
  · exact PlusBand.below f h
  rcases small f (by omega) (by omega) with yes|yes
  · exact PlusPlane.sound yes
  exact (List.mem_append.mp yes).elim proved Advance157.proved

#print axioms count
#print axioms proved
#print axioms covered
#print axioms exact_count
#print axioms finite_iff
#print axioms below
end RectangularH3.U2Jan.Tables79
"""
P('fabproof/Tables79.lean').write_text(s)
P('added79.csv').write_text('a,b,c,r,volume\n'+''.join(f'{a},{b},{c},{rank(a,b,c)},{a*b*c}\n' for a,b,c in entries))



