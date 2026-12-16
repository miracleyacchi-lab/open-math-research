from scope import *
import subprocess as sp,sys,os
def compileA(a,subs,tag,extra):
    sh=[f'{a}-{b}-{b+d}' for b,d in subs]+extra
    key='AopRoute'+tag
    proc=sp.run(['python3','routegen.py',*sh],capture_output=True,text=True,check=True)
    print(tag,proc.stdout.strip(),flush=True);assert 'NO DERIV' not in proc.stdout
    f=Path('AopRoute11.lean'); assert not Path(key+'.olean').exists()
    f.rename(key+'.lean')
    return key
def result(a):
    allkeys=[(b,d) for b,d in roster(a) if passed(a,b,d)]
    missing=[(b,d) for b,d in roster(a) if not passed(a,b,d)]
    aa=str(a)+'W27'
    first= a==10
    adds=['7-70-72','7-39-40'] if first else []
    names=([compileA(a,allkeys,aa,adds)] if first else
         [compileA(a,allkeys[i:i+20],aa+str(i//20),[]) for i in range(0,len(allkeys),20)])
    grid='AopGrid'+aa
    prefix='ten' if first else 'twelve'
    text=''.join(f'import {m}\n' for m in names)+'''import SplitFin26
import SplitGridBridge26
import SplitLeaf26

namespace RectangularH3.SubmissionWave27
open Split26 SplitRoute26
set_option maxRecDepth 4096
set_option maxHeartbeats 64000000

'''
    for g,b,c in [(a,b,b+d) for b,d in allkeys]+[tuple(map(int,t.split('-'))) for t in adds]:
        r=(g*b*c+g+b+c-3)//(g+b+c-2)
        text+=f'''theorem grid_{g}_{b}_{c} : GridSpan {g} {b} {c} {r} :=
  grid_of_realized (route_sound small_realized route_{g}_{b}_{c})

'''
    gate=prefix+'Checked27'
    text+=f'def {gate} : List (ℕ × ℕ) := '+str(allkeys)+'\n'
    text+=f'''theorem {prefix}_checked27 (b d : ℕ) (h : (b,d) ∈ {gate}) :
    GridSpan {a} b (b+d) (expected {a} b (b+d)) := by
  simp only [{gate}, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with '''+' | '.join('⟨rfl,rfl⟩' for _ in allkeys)+'\n'
    for b,d in allkeys:text+=f'  · exact grid_{a}_{b}_{b+d}\n'
    text+='\n'
    if first:text+='#print axioms grid_7_70_72\n#print axioms grid_7_39_40\n'
    text+=f'#print axioms {prefix}_checked27\nend RectangularH3.SubmissionWave27\n'
    Path(grid+'.lean').write_text(text)
    rost='AopRoster'+aa
    base='dropKey after_10_10_1_3_4_and_11_6 29 6' if first else 'after_12_12_3_6'
    dep='TenRoster23' if first else 'TwelveEvenSixRoute23'
    text=f'''import {grid}
import {dep}

namespace RectangularH3.SubmissionWave27
open SubmissionWave21 SubmissionWave23

abbrev {prefix}Old27 := {base}

def {prefix}Remainder27 : List (ℕ × ℕ) :=
  {prefix}Old27.filter (fun j => decide (j ∉ {gate}))

theorem {prefix}_roster_iff27 :
    (∀ b d, (b,d) ∈ {prefix}Old27 → GridSpan {a} b (b+d) (expected {a} b (b+d))) ↔
    (∀ b d, (b,d) ∈ {prefix}Remainder27 → GridSpan {a} b (b+d) (expected {a} b (b+d))) := by
  constructor
  · intro h b d hd
    exact h b d (List.mem_filter.mp hd).1
  · intro h b d hd
    by_cases hk : (b,d) ∈ {gate}
    · exact {prefix}_checked27 b d hk
    · exact h b d (List.mem_filter.mpr ⟨hd,decide_eq_true hk⟩)

theorem {prefix}_old_size27 : {prefix}Old27.length = {len(roster(a))} := by decide +kernel

theorem {prefix}_remainder_exact27 :
    {prefix}Remainder27 = {str(missing)} := by decide +kernel

#print axioms {prefix}_roster_iff27
#print axioms {prefix}_remainder_exact27
end RectangularH3.SubmissionWave27
'''
    Path(rost+'.lean').write_text(text)
    Path(f'{a}.order').write_text('\n'.join([*names,grid,rost])+'\n')
for a in (10,12):result(a)
