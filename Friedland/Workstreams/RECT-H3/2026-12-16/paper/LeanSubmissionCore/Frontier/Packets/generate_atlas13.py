#!/usr/bin/env python3
"""Build exact arithmetic shards from the Wave5 searcher's --all-plans output.

No Python result enters the proof as an assumption: each width is checked
independently by the Lean kernel and the count covers the same bit masks.
"""
import sys
from pathlib import Path
plans={}
for line in Path(sys.argv[1]).read_text().splitlines():
    a,b,c,code=map(int,line.split())
    if a!=13:
        continue
    assert (b,c) not in plans
    plans[b,c]=code
masks={}
def rank(b,c):
    return (13*b*c+11+b+c-1)//(11+b+c)
for b in range(13,65):
    masks[b]=sum(1<<j for j in range(b+1)
        if rank(b,b+16+j)%13!=0 and (b,b+16+j) not in plans)
ns='RectangularH3.Packet.Thirteen'
def dump(module,src):
    Path(module+'.lean').write_text(src+'\nend '+ns+'\n')
src='import PacketAtlas13\n\nnamespace '+ns+'\n\n'
src+='def mask : Nat → Nat\n'
for b,m in masks.items():
    src+=f'  | {b} => {m}\n'
src+='  | _ => 0\n'
src+='''
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + total f n

def census (p : Nat → Nat → Bool) : Nat :=
  total (fun i => let b := 13+i; total (fun j => if p b j then 1 else 0) (b+1)) 52

def divisible (b j : Nat) : Bool := Atlas.rank 13 b (b+16+j) % 13 == 0
def skipped (b j : Nat) : Bool := (mask b).testBit j

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

theorem total_keys : census (fun _ _ => true) = 2054 := by decide +kernel
theorem total_uniform : census divisible = 173 := by decide +kernel
theorem total_shifted : census (fun b j => !skipped b j && !divisible b j) = 1244 := by
  decide +kernel
theorem total_omitted : census skipped = 637 := by decide +kernel

#print axioms total_keys
#print axioms total_uniform
#print axioms total_shifted
#print axioms total_omitted
'''
dump('PacketAtlas13Mask',src)
shards=[(13,32),(33,43),(44,54),(55,64)]
for lo,hi in shards:
    src='import PacketAtlas13Mask\n\nnamespace '+ns+'\n\n'
    src+='set_option maxRecDepth 3000\nset_option maxHeartbeats 3000000\n\n'
    for b in range(lo,hi+1):
        src+=f'def data{b} : List Nat := [\n'
        src+=',\n'.join('  '+str(plans.get((b,b+16+j),0)) for j in range(b+1))+']\n\n'
        src+=f'theorem checked{b} : certified {b} (mask {b}) data{b} := by\n  unfold certified\n  decide +kernel\n\n'
    src+=f'theorem section{lo} (b : Nat) (hl : {lo}≤b) (hu : b≤{hi}) :\n'
    src+='    ∃ data, certified b (mask b) data := by\n'
    src+='  have h : '+' ∨ '.join(f'b={b}' for b in range(lo,hi+1))+' := by omega\n'
    src+='  rcases h with '+' | '.join('rfl' for _ in range(lo,hi+1))+'\n'
    for b in range(lo,hi+1):
        src+=f'  · exact ⟨_,checked{b}⟩\n'
    src+=f'\n#print axioms section{lo}\n'
    dump(f'PacketAtlas13B{lo}',src)
