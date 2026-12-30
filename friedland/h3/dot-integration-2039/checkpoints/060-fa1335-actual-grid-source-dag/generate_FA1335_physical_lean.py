import json,hashlib
from pathlib import Path
W=Path(__file__).resolve().parent
raw=(W/'FA-PhysicalPlan-13-13-35-101.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='0684c871103632af45fa88960396a17d9878a6ac605efbbe437337c26ad25add'
P=json.loads(raw);L=P['labels'];T=P['transfers']; A=P['a'];b=P['b'];r=P['r']; C=P['c']; t=len(T); ng=len(P['groups'])
def array(xs): return '#['+','.join(str(x) for x in xs)+']'
def mk(name,typ,values,idx='i.val',argtype='Fin r'):
 ar=name+'Data'
 return f'def {ar} : Array ({typ}) := {array(values)}\ndef {name} (i : {argtype}) : {typ} := {ar}[{idx}]!\n'
out=['import FAV24CycleOrder2039','import FAV24CommonGrid2039','import FAV24LeadingModes2039','namespace RectangularH3.FAActual13352039','open RectangularH3.FA2039S Matrix','set_option maxRecDepth 10000','set_option maxHeartbeats 12000000','abbrev a := 13','abbrev b := 13','abbrev c := 35','abbrev r := 101','abbrev ntr := 258','abbrev ngroup := 18']
out += [mk('owner','Fin a',[x['owner'] for x in L]),mk('group','Fin ngroup',[x['group'] for x in L]),
 mk('dir','Fin a',[x['direction'] for x in L]),mk('alpha','ℕ',[x['alpha'] for x in L]),mk('beta','ℕ',[x['beta'] for x in L]),
 mk('isMain','Bool',['true' if x['main'] else 'false' for x in L]),mk('source','Fin r',[x['source'] for x in T],argtype='Fin ntr'),
 mk('evalMark','Fin r',[x['eval'] for x in T],argtype='Fin ntr'),mk('dest','Fin a',[x['dest'] for x in T],argtype='Fin ntr'),
 mk('Aexp','ℕ',[x['A'] for x in T],argtype='Fin ntr'),mk('Bexp','ℕ',[x['B'] for x in T],argtype='Fin ntr'),
 mk('kind','Bool',['true' if x['combo'] else 'false' for x in T],argtype='Fin ntr'),
 mk('sgn','ℤ',[x['sign'] for x in T],argtype='Fin ntr'),
 mk('sel','ℕ',[x['sel'] for x in T],argtype='Fin ntr'),
 mk('srcCount','ℕ',[sum(x['src']) for x in T],argtype='Fin ntr')]
# nested actual basis labels
out += ['def basisData : Array (Array (Fin r)) := #['+','.join(array(x['basis']) for x in T)+']',
 'def basis (p : Fin ntr) (i : Fin b) : Fin r := (basisData[p.val]!)[i.val]!',
 'def src (p : Fin ntr) (i : Fin b) : Bool := decide (i.val<srcCount p)',
 'def inSourceMask (p : Fin ntr) (j : Fin r) : Bool := if kind p then decide (group j=group (evalMark p)) && isMain j else decide (j=source p)',
 'def next (i : Fin a) := nextOwner2039 i',
 'def G : ℕ := 40',
 # comparison code only over finite integer arrays, no complex rank
 'def leadCode (p : Fin ntr) (j : Fin r) (i : Fin a) : ℤ :=\n  if j=evalMark p ∨ i=owner j ∨ i=next (owner j) ∨ group j≠group (evalMark p) then 0\n  else if Aexp p+min (beta j) (beta (evalMark p))=Bexp p+min (alpha j) (alpha (evalMark p)) then\n    if alpha j<alpha (evalMark p) then\n      if i=dir j then (if beta j<beta (evalMark p) then 1 else -1) else 0\n    else if i=dir (evalMark p) then (if beta j<beta (evalMark p) then -1 else 1) else 0\n  else 0',
 'def expectedCode (p : Fin ntr) (j : Fin r) (i : Fin a) : ℤ :=\n  if i=dest p ∧ inSourceMask p j=true then sgn p else 0',
 'def orderOK (p : Fin ntr) (j : Fin r) : Prop :=\n  (j≠evalMark p → group j=group (evalMark p) →\n     Aexp p+min (beta j) (beta (evalMark p))≤Bexp p+min (alpha j) (alpha (evalMark p))) ∧\n  (group j≠group (evalMark p) → Aexp p<Bexp p+G+min (alpha j) (alpha (evalMark p)))',
 'instance orderOKDecidable (p : Fin ntr) (j : Fin r) : Decidable (orderOK p j) := by\n  unfold orderOK\n  infer_instance',
 'def v (j : Fin r) (i : Fin a) : ℂ := if i=dir j then 1 else 0',
 'def center (j : Fin ngroup) : ℂ := j.val',
 'end RectangularH3.FAActual13352039']
(W/'FA1335PhysicalData2039.lean').write_text('\n'.join(out)+'\n')
