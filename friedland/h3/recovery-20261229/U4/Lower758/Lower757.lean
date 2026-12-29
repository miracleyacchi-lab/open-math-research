import Finite756
import Checked459
import CircularBridge
import Ports360
import Cases376
import Final378
import Pass368
import Pay370

namespace RectangularH3.Upper.Ridge
open Broad331 Backwards107 Backwards107.YearEnd
set_option Elab.async false
set_option maxHeartbeats 17000000
set_option maxRecDepth 145000
variable {a b c:ℕ}

/-- All lower formats. No ticket, hit or phase hypothesis. -/
theorem lower757 (ha:48≤a)(ab:a≤b)(lo:L a b+5≤c)(hi:c+54≤2*L a b):
    GridSpan a b c (expected a b c) := by
  by_contra bad
  have slim:=old741 ha ab lo hi bad
  have small : ¬solved a b c:=fun h=>bad (solvedGrid ha ab lo h)
  obtain ⟨u,_,_,_,later,_⟩:=reduceLower hi slim small
  have tick:=Tickets355.every ha u ab slim (by unfold L at later;omega : a+b-2+32≤c) hi
  apply bad
  rcases allocate ha ab lo (by omega) slim tick with e|e|e|e|f
  · exact e
  · obtain ⟨t,m,d,σ,A,S,g,v,h⟩:=e
    obtain ⟨ha0,hb,hc,hm,hd,hs,hS,hA,cap,ed,gs,room,pos,quot,bulk,extra,long,cash⟩:=h
    exact V24Central.grid (a:=a) (b:=b) (c:=c) (t:=t) (m:=m) (D:=d) (sig:=σ) (A:=A)
      (S:=S) (g:=g) (w:=0) (v:=v) rfl
      ⟨ha0,hb,hc,hm,hd,hs,hS,hA,.inl cap,ed,gs,room,pos,quot,bulk,extra,long,cash⟩
  · exact H3Split28.grid e (largeGap ha ab (by omega) (by omega))
  · exact V24Central.initial4 (by omega) e.1 lo (.inr e.2)
  rcases Wave458.paid Complete377.complete f with e|⟨s,z,e⟩|e
  · exact full75Grid193 (a:=a) (b:=b) (c:=c) (Actual363.toExpected ha ab (by omega) e)
  · rw [ticketRank ha ab (by omega)] at e
    exact CircularBridge.fromCheck e
  exact Deliver370.grid ha ab (by omega) e
#print axioms lower757
end RectangularH3.Upper.Ridge
