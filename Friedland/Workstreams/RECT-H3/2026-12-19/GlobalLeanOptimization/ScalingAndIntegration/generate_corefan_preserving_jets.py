from pathlib import Path
import sys
src=Path(sys.argv[1])
out=Path(sys.argv[2])
out.mkdir(exist_ok=True,parents=True)
s=(src/'CoreFanAssembleNestedJets620.lean').read_text().replace('assemble_nested_matrix_jets620','assemble_nested_matrix_jets_with_residual_scratch')
s=s.replace('    (outer : ∀ i','    (R : I → (ℂ → Q → ℂ) → (Q → ℂ) → Prop)\n    (outer : ∀ i')
s=s.replace('∧ ∀ᶠ t in 𝓝 (0:ℂ), f t∈Z t)','∧ (∀ᶠ t in 𝓝 (0:ℂ), f t∈Z t) ∧ R i f df)')
s=s.replace('      ∀ k, π*dH k=(π*dF)*B k := by','      (∀ i, R i (fun t => (F t).col i) (dF.col i)) ∧\n      ∀ k, π*dH k=(π*dF)*B k := by')
s=s.replace('choose f df hf₀ hfD hfM using outer','choose f df hf₀ hfD hfM hfR using outer')
s=s.replace('fun k q j => hhD k j q,?_,?_⟩','fun k q j => hhD k j q,?_,fun i => hfR i,?_⟩')
assert '(:= by)' not in s
(out/'CoreFanNestedJetsResidual620Probe.lean').write_text(s)
s=(src/'CoreFanSameGramOwnedPhysicalSections629.lean').read_text().replace('same_gram_owned_physical_sections629','same_gram_owned_physical_sections_topology_scratch')
s=s.replace('noncomputable section','open scoped Topology\nnoncomputable section',1)
s=s.replace('        x 0=x₀ ∧ ∀ (z : Z)',"""        x 0=x₀ ∧ ContinuousAt x 0 ∧
        (∀ᶠ t in 𝓝 (0:ℂ),
          (∀ i j, literalMarkPack294 m (i,.inl j) = (x t ∘ Sum.inl) (i,.inl j)) ∧
          (∀ i j, literalMarkPack294 m (i,.inr (.inl j)) = (x t ∘ Sum.inl) (i,.inr (.inl j)))) ∧
        ∀ (z : Z)""")
s=s.replace('⟨F,_,den,guard,x,_,_,hg,_,hx,_,hF,_,hF₁,_,hSection,hPath⟩','⟨F,_,den,guard,x,p,q,hg,_,hx,hq,hF,_,hF₁,_,hSection,hPath⟩')
s=s.replace('  refine ⟨x,hx,?_⟩',"""  have hGuard : ∀ᶠ t in 𝓝 (0:ℂ), guard.eval t ≠ 0 :=
    (guard.hasDerivAt 0).continuousAt.eventually_ne hg
  have hCont : ContinuousAt x 0 := by
    apply continuousAt_pi.2
    intro j
    have hRat : ContinuousAt (fun t : ℂ => (p j).eval t / (q j).eval t) 0 :=
      ((p j).hasDerivAt 0).continuousAt.div ((q j).hasDerivAt 0).continuousAt (hq j)
    refine hRat.congr_of_eventuallyEq ?_
    filter_upwards [hGuard,((q j).hasDerivAt 0).continuousAt.eventually_ne (hq j)] with t ht hd
    exact (eq_div_iff hd).2 (by rw [mul_comm]; exact (hPath t ht).2.2.2.2.2.2.2 j)
  have hPairs : ∀ᶠ t in 𝓝 (0:ℂ),
      (∀ i j, literalMarkPack294 m (i,.inl j) = (x t ∘ Sum.inl) (i,.inl j)) ∧
      (∀ i j, literalMarkPack294 m (i,.inr (.inl j)) = (x t ∘ Sum.inl) (i,.inr (.inl j))) :=
    hGuard.mono fun t ht => ⟨(hPath t ht).2.2.1,(hPath t ht).2.2.2.1⟩
  refine ⟨x,hx,hCont,hPairs,?_⟩""")
assert 'hCont' in s and 'hPath t ht' in s
(out/'CoreFanOwnedSectionsTopology629Probe.lean').write_text(s)
