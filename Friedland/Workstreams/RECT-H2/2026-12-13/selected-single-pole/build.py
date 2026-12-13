"""Apply the original one-pole construction on a selected subrectangle."""
import hashlib, re
from pathlib import Path
BASE_HASH = '71e00b8ce22200d549d804f7db55f90f952477507351d717ce3b0d38a4798525'
def project(base,rank,endpoint):
    if hashlib.sha256(base.encode()).hexdigest()!=BASE_HASH:
        raise ValueError("rect-repair has changed. Review the extension before applying.")
    def block(left,right):
        start=base.index(left)
        return base[start:base.index(right,start)]
    def selected(src):
        names='''{F E : Type} [Fintype F] [Fintype E]
    (f : G → A) (l : F → G) (r : E → B) (h : E → D)
    (hf : Function.Injective (f ∘ l)) (hr : Function.Injective r)
    (hh : Function.Injective h)'''
        src,n=re.subn(r'\(f : G → A\) \(h : B → D\) \(hf : Function.Injective f\)\s+\(hh : Function.Injective h\)',names,src)
        assert n==1
        return (src.replace('D-Fintype.card G*Fintype.card B≤','D-Fintype.card F*Fintype.card E≤')
            .replace('aligned_repair_rank_witness f h hf hh','restricted_pole f l r h hf hr hh')
            .replace('aligned_actual_scalar_tests f h hf hh','selected_actual_scalar_tests f l r h hf hr hh')
            .replace('theorem aligned_actual_scalar_tests','theorem selected_actual_scalar_tests')
            .replace('theorem spans_of_aligned_chart','theorem spans_of_selected_chart')
            .replace('    rw [hdim]\n    exact hbudget','    exact hdim.trans hbudget'))
    scalar=selected(block('theorem aligned_actual_scalar_tests','end AlignedActual'))
    spans=selected(block('theorem spans_of_aligned_chart','end CommonAlignedChart'))
    original=block('theorem binary_aligned_witness','theorem aligned_gate')
    spec=original.replace('binary_aligned_witness','binary_selected_witness').replace(
        '(hga : g≤a) (hud : u≤d)','(hpos : 0<a ∨ g=0)').replace(
        'a*d-g*u≤p','a*d-min g a*min u d≤p')
    spec=spec[:spec.index('  let f : Fin g')] + '''  let f : Fin g → Fin a := fun i => if hi : i.val<a then ⟨i.val,hi⟩ else ⟨0,by omega⟩
  let l : Fin (min g a) → Fin g := Fin.castLE (min_le_left _ _)
  let r : Fin (min u d) → Fin u := Fin.castLE (min_le_left _ _)
  let h : Fin (min u d) → Fin d := Fin.castLE (min_le_right _ _)
  have hf : Function.Injective (f ∘ l) := by
    intro i j he
    have hi : (l i).val<a := i.isLt.trans_le (min_le_right _ _)
    have hj : (l j).val<a := j.isLt.trans_le (min_le_right _ _)
    simp only [Function.comp_apply,f,dif_pos hi,dif_pos hj] at he
    exact Fin.ext (congrArg (fun k : Fin a => k.val) he)
  have hr : Function.Injective r := fun i j he => Fin.ext
    (congrArg (fun k : Fin u => k.val) he)
  have hh : Function.Injective h := fun i j he => Fin.ext
    (congrArg (fun k : Fin d => k.val) he)
''' + spec[spec.index('  have hc : Fintype.card'):]
    spec=spec.replace('Fintype.card (Fin g)*Fintype.card (Fin u)≤','Fintype.card (Fin (min g a))*Fintype.card (Fin (min u d))≤')
    spec=spec.replace('spans_of_aligned_chart f h hf hh','spans_of_selected_chart f l r h hf hr hh')
    wrapper=original[:original.index('  classical')] + '''  apply binary_selected_witness a g u d b T q p (by omega) hpq hq hb hp hT
  simpa only [min_eq_left hga,min_eq_left hud] using hbudget
'''
    rank=rank[rank.index('theorem restricted_pole'):rank.index('#print axioms')]
    rank=rank.replace('theorem restricted_pole','theorem restricted_pole {F E : Type} [Fintype F] [Fintype E]')
    for short,args in [('s','(A:=A) (G:=G)'),('t','(A:=B) (G:=D)')]:
        rank=re.sub(r'\b'+short+r'\b','(binaryLength '+args+')',rank)
    endpoint=endpoint[endpoint.index('namespace ResearchVerification'):].split('#print axioms')[0].strip()+'\n'
    result=base.replace(block('theorem aligned_repair_rank_witness','end AlignedActual'),rank+scalar)
    result=result.replace(block('theorem spans_of_aligned_chart','end CommonAlignedChart'),spans)
    result=result.replace(original,spec+wrapper)+endpoint
    return result


def main():
    import argparse
    import subprocess
    import sys
    import tempfile

    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--geometry', action='store_true',
                        help='write RectGeometry.lean for importing from SelectedPole.lean')
    args = parser.parse_args()
    if 'proofs' in args.output.resolve().parts or args.output.suffix != '.lean':
        parser.error('write a fresh local .lean outside proofs/')
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / 'Base.lean'
        subprocess.run([sys.executable, 'scripts/friedland_compact_body.py',
                        'rect-repair', str(source)], check=True)
        base = source.read_text(encoding='utf-8')
    rank = (here/'RestrictedPole.lean').read_text(encoding='utf-8')
    endpoint = (here/'SelectedPole.lean').read_text(encoding='utf-8')
    result = project(base, rank, endpoint)
    if args.geometry:
        if args.output.name != 'RectGeometry.lean':
            parser.error('use RectGeometry.lean as the output name with --geometry')
        result = result[:result.index('namespace ResearchVerification.Friedland.RectH2.SelectedPole')]
    data = result.encode('utf-8')
    if len(data)>524288 or 'theorem OMA.solution' in result:
        raise ValueError('unsafe output size or unexpected official claim')
    with args.output.open('xb') as f:
        f.write(data)
    print(len(data), hashlib.sha256(data).hexdigest(), 'conditional research body')


if __name__ == '__main__':
    main()
