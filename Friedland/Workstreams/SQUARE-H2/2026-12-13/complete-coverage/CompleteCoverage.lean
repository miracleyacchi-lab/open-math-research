import ResearchVerification.Friedland.H2AnchorEquivalence

/-! Exhaustive exact *arithmetic* coverage of the entire official
square H2. This module contains no finite tensor certificate imports.
The 535 scheduled cases, 107 literal cases, and uniform region
are explicit proof inputs; no such input is asserted as an axiom. -/
namespace ResearchVerification.Friedland.SquareH2.CompleteCoverage

open SquareWidthAnchors
open scoped Nat

def scheduled : Array (ℕ × ℕ) := #[(8,8),(10,11),(10,12),(10,13),(12,13),(12,15),(12,18),(12,20),(12,21),(14,27),(14,30),(14,31),(14,36),(14,37),(14,45),(14,46),(14,57),(14,58),(14,78),(14,79),(14,120),(14,121),(14,246),(14,247),(15,16),(15,18),(15,19),(15,20),(15,21),(15,22),(15,23),(15,24),(15,25),(15,29),(15,30),(15,33),(15,36),(15,39),(15,42),(15,45),(15,50),(15,55),(15,62),(15,69),(15,78),(15,91),(15,110),(15,135),(15,176),(15,247),(15,416),(15,1261),(16,16),(16,17),(16,18),(16,19),(16,21),(16,22),(16,24),(16,25),(16,26),(16,27),(16,29),(16,30),(16,33),(16,34),(16,37),(16,38),(16,42),(16,43),(16,49),(16,50),(16,59),(16,60),(16,72),(16,73),(16,91),(16,92),(16,124),(16,125),(16,189),(16,190),(17,17),(17,19),(17,20),(17,21),(17,22),(17,23),(17,24),(17,25),(17,26),(17,27),(17,28),(17,29),(17,30),(17,33),(17,34),(17,38),(17,41),(17,42),(17,45),(17,48),(17,51),(17,56),(17,59),(17,64),(17,69),(17,76),(17,85),(17,94),(17,105),(17,120),(17,141),(17,168),(17,205),(17,266),(17,375),(17,630),(17,1905),(18,18),(18,19),(18,20),(18,22),(18,23),(18,24),(18,25),(18,27),(18,29),(18,31),(18,32),(18,34),(18,35),(18,37),(18,38),(18,40),(18,41),(18,45),(18,46),(18,50),(18,51),(18,56),(18,57),(18,64),(18,65),(18,75),(18,76),(19,19),(19,20),(19,21),(19,22),(19,24),(19,25),(19,26),(19,27),(19,28),(19,29),(19,30),(19,31),(19,32),(19,33),(19,34),(19,35),(19,36),(19,37),(19,40),(19,41),(19,42),(19,45),(19,46),(19,49),(19,50),(19,53),(19,56),(19,59),(19,62),(19,67),(19,70),(19,75),(19,82),(19,87),(19,94),(19,103),(19,112),(19,123),(19,136),(19,153),(19,176),(19,203),(19,242),(19,297),(19,384),(19,541),(19,908),(19,2737),(20,22),(20,23),(20,24),(20,25),(20,26),(20,27),(20,28),(20,29),(20,30),(20,31),(20,32),(20,33),(20,35),(20,36),(20,37),(20,39),(20,40),(20,42),(20,43),(20,45),(20,46),(20,49),(20,50),(21,21),(21,22),(21,24),(21,25),(21,27),(21,28),(21,29),(21,30),(21,31),(21,32),(21,33),(21,34),(21,35),(21,36),(21,37),(21,38),(21,39),(21,40),(21,41),(22,22),(22,23),(22,24),(22,27),(22,28),(22,29),(22,30),(22,31),(22,32),(22,33),(22,34),(22,35),(22,36),(22,37),(22,38),(22,39),(22,40),(22,41),(22,42),(22,43),(23,25),(23,27),(23,28),(23,29),(23,30),(23,31),(23,32),(23,33),(23,34),(23,35),(23,36),(23,37),(23,38),(23,39),(23,40),(23,41),(23,42),(23,43),(23,44),(23,45),(24,24),(24,25),(24,26),(24,27),(24,28),(24,29),(24,30),(24,31),(24,32),(24,33),(24,34),(24,35),(24,36),(24,37),(24,38),(24,39),(24,40),(24,41),(24,42),(24,43),(24,44),(24,45),(24,46),(24,47),(25,25),(25,26),(25,27),(25,28),(25,29),(25,30),(25,31),(25,32),(25,33),(25,34),(25,35),(25,36),(25,37),(25,38),(25,39),(25,40),(25,41),(25,42),(25,43),(25,44),(25,45),(25,46),(25,47),(25,49),(26,26),(26,27),(26,28),(26,29),(26,30),(26,31),(26,32),(26,33),(26,34),(26,35),(26,36),(26,37),(26,38),(26,39),(26,40),(26,41),(26,42),(26,43),(26,44),(26,45),(26,46),(26,47),(26,48),(26,49),(26,50),(26,51),(27,27),(27,28),(27,29),(27,30),(27,31),(27,32),(27,33),(27,34),(27,35),(27,36),(27,37),(27,38),(27,39),(27,40),(27,41),(27,42),(27,43),(27,44),(27,45),(27,46),(27,47),(27,48),(27,49),(27,50),(27,51),(27,52),(27,53),(28,28),(28,29),(28,30),(28,31),(28,32),(28,33),(28,34),(28,35),(28,36),(28,37),(28,38),(28,39),(28,40),(28,41),(28,42),(28,43),(28,44),(28,45),(28,46),(28,47),(28,48),(28,49),(28,50),(28,51),(28,52),(28,53),(28,54),(28,55),(29,29),(29,30),(29,31),(29,32),(29,33),(29,34),(29,35),(29,36),(29,37),(29,38),(29,39),(29,40),(29,41),(29,42),(29,43),(29,44),(29,45),(29,46),(29,47),(29,48),(29,49),(29,50),(29,51),(29,52),(29,53),(29,54),(29,55),(29,56),(29,57),(30,30),(30,31),(30,32),(30,33),(30,34),(30,35),(30,36),(30,37),(30,38),(30,39),(30,40),(30,41),(30,42),(30,43),(30,44),(30,45),(30,46),(30,47),(30,48),(30,49),(30,50),(30,51),(30,52),(30,53),(30,54),(30,55),(30,56),(30,57),(30,58),(30,59),(31,31),(31,32),(31,33),(31,34),(31,35),(31,36),(31,37),(31,38),(31,39),(31,40),(31,41),(31,42),(31,43),(31,44),(31,45),(31,46),(31,47),(31,48),(31,49),(31,50),(31,51),(31,52),(31,53),(31,54),(31,55),(31,56),(31,57),(31,58),(31,59),(31,60),(31,61)]

def middle : Array (ℕ × ℕ) := #[(16,385),(16,386),(18,88),(18,89),(18,108),(18,109),(18,136),(18,137),(18,184),(18,185),(18,280),(18,281),(18,568),(18,569),(20,54),(20,55),(20,59),(20,60),(20,65),(20,66),(20,72),(20,73),(20,81),(20,82),(20,93),(20,94),(20,107),(20,108),(20,126),(20,127),(20,153),(20,154),(20,194),(20,195),(20,261),(20,262),(20,396),(20,397),(20,801),(20,802)]

def literal : Array (ℕ × ℕ) := #[(23,26),(21,23),(23,24),(21,26),(22,25),(18,26),(23,23),(15,26),(20,21),(18,21),(18,28),(17,35),(19,23),(22,26),(20,20),(20,34),(14,22),(12,71),(17,18),(14,15),(12,45),(14,17),(15,15),(15,17),(12,46),(14,18),(14,20),(14,21),(12,12),(14,23),(12,14),(12,70),(14,26),(12,33),(10,76),(12,25),(12,26),(16,20),(10,36),(10,77),(14,14),(10,16),(10,37),(12,146),(14,16),(10,24),(10,23),(12,17),(12,34),(8,15),(10,10),(12,145),(8,34),(10,17),(8,16),(8,9),(8,10),(8,33),(9,10),(9,12),(9,18),(9,41),(9,217),(11,11),(11,15),(11,17),(11,23),(11,31),(11,60),(11,144),(13,13),(13,15),(13,17),(13,18),(13,20),(13,24),(13,30),(13,36),(13,48),(13,83),(13,153),(13,781),(9,9),(9,11),(9,15),(9,21),(9,28),(9,70),(11,12),(11,16),(11,20),(11,26),(11,36),(11,45),(11,85),(11,441),(13,14),(13,16),(13,19),(13,23),(13,27),(13,33),(13,41),(13,55),(13,66),(13,108),(13,258)]

def caseAt (i : ℕ) : ℕ × ℕ :=
  if i<495 then scheduled[i]?.getD (0,0)
  else if i<535 then middle[i-495]?.getD (0,0)
  else literal[i-535]?.getD (0,0)

def references : ℕ → List (ℕ × ℕ)
  | 8 => [(8,0),(9,590),(10,591),(15,584),(16,589),(33,592),(34,587)]
  | 9 => [(9,617),(10,593),(11,618),(12,594),(15,619),(18,595),(21,620),(28,621),(41,596),(70,622),(217,597)]
  | 10 => [(10,585),(11,1),(12,2),(13,3),(16,576),(17,588),(23,581),(24,580),(36,573),(37,577),(76,569),(77,574)]
  | 11 => [(11,598),(12,623),(15,599),(16,624),(17,600),(20,625),(23,601),(26,626),(31,602),(36,627),(45,628),(60,603),(85,629),(144,604),(441,630)]
  | 12 => [(12,563),(13,4),(14,565),(15,5),(17,582),(18,6),(20,7),(21,8),(25,570),(26,571),(33,568),(34,583),(45,555),(46,559),(70,566),(71,552),(145,586),(146,578)]
  | 13 => [(13,605),(14,631),(15,606),(16,632),(17,607),(18,608),(19,633),(20,609),(23,634),(24,610),(27,635),(30,611),(33,636),(36,612),(41,637),(48,613),(55,638),(66,639),(83,614),(108,640),(153,615),(258,641),(781,616)]
  | 14 => [(14,575),(15,554),(16,579),(17,556),(18,560),(20,561),(21,562),(22,551),(23,564),(26,567),(27,9),(30,10),(31,11),(36,12),(37,13),(45,14),(46,15),(57,16),(58,17),(78,18),(79,19),(120,20),(121,21),(246,22),(247,23)]
  | 15 => [(15,557),(16,24),(17,558),(18,25),(19,26),(20,27),(21,28),(22,29),(23,30),(24,31),(25,32),(26,542),(29,33),(30,34),(33,35),(36,36),(39,37),(42,38),(45,39),(50,40),(55,41),(62,42),(69,43),(78,44),(91,45),(110,46),(135,47),(176,48),(247,49),(416,50),(1261,51)]
  | 16 => [(16,52),(17,53),(18,54),(19,55),(20,572),(21,56),(22,57),(24,58),(25,59),(26,60),(27,61),(29,62),(30,63),(33,64),(34,65),(37,66),(38,67),(42,68),(43,69),(49,70),(50,71),(59,72),(60,73),(72,74),(73,75),(91,76),(92,77),(124,78),(125,79),(189,80),(190,81),(385,495),(386,496)]
  | 17 => [(17,82),(18,553),(19,83),(20,84),(21,85),(22,86),(23,87),(24,88),(25,89),(26,90),(27,91),(28,92),(29,93),(30,94),(33,95),(34,96),(35,546),(38,97),(41,98),(42,99),(45,100),(48,101),(51,102),(56,103),(59,104),(64,105),(69,106),(76,107),(85,108),(94,109),(105,110),(120,111),(141,112),(168,113),(205,114),(266,115),(375,116),(630,117),(1905,118)]
  | 18 => [(18,119),(19,120),(20,121),(21,544),(22,122),(23,123),(24,124),(25,125),(26,540),(27,126),(28,545),(29,127),(31,128),(32,129),(34,130),(35,131),(37,132),(38,133),(40,134),(41,135),(45,136),(46,137),(50,138),(51,139),(56,140),(57,141),(64,142),(65,143),(75,144),(76,145),(88,497),(89,498),(108,499),(109,500),(136,501),(137,502),(184,503),(185,504),(280,505),(281,506),(568,507),(569,508)]
  | 19 => [(19,146),(20,147),(21,148),(22,149),(23,547),(24,150),(25,151),(26,152),(27,153),(28,154),(29,155),(30,156),(31,157),(32,158),(33,159),(34,160),(35,161),(36,162),(37,163),(40,164),(41,165),(42,166),(45,167),(46,168),(49,169),(50,170),(53,171),(56,172),(59,173),(62,174),(67,175),(70,176),(75,177),(82,178),(87,179),(94,180),(103,181),(112,182),(123,183),(136,184),(153,185),(176,186),(203,187),(242,188),(297,189),(384,190),(541,191),(908,192),(2737,193)]
  | 20 => [(20,549),(21,543),(22,194),(23,195),(24,196),(25,197),(26,198),(27,199),(28,200),(29,201),(30,202),(31,203),(32,204),(33,205),(34,550),(35,206),(36,207),(37,208),(39,209),(40,210),(42,211),(43,212),(45,213),(46,214),(49,215),(50,216),(54,509),(55,510),(59,511),(60,512),(65,513),(66,514),(72,515),(73,516),(81,517),(82,518),(93,519),(94,520),(107,521),(108,522),(126,523),(127,524),(153,525),(154,526),(194,527),(195,528),(261,529),(262,530),(396,531),(397,532),(801,533),(802,534)]
  | 21 => [(21,217),(22,218),(23,536),(24,219),(25,220),(26,538),(27,221),(28,222),(29,223),(30,224),(31,225),(32,226),(33,227),(34,228),(35,229),(36,230),(37,231),(38,232),(39,233),(40,234),(41,235)]
  | 22 => [(22,236),(23,237),(24,238),(25,539),(26,548),(27,239),(28,240),(29,241),(30,242),(31,243),(32,244),(33,245),(34,246),(35,247),(36,248),(37,249),(38,250),(39,251),(40,252),(41,253),(43,255)]
  | 23 => [(23,541),(24,537),(25,256),(26,535),(27,257),(28,258),(29,259),(30,260),(31,261),(32,262),(33,263),(34,264),(35,265),(36,266),(37,267),(38,268),(39,269),(40,270),(41,271),(42,272),(43,273),(44,274),(45,275)]
  | 24 => [(24,276),(25,277),(26,278),(27,279),(28,280),(29,281),(30,282),(31,283),(32,284),(33,285),(34,286),(35,287),(36,288),(37,289),(38,290),(39,291),(40,292),(41,293),(42,294),(43,295),(44,296),(45,297),(46,298)]
  | 25 => [(25,300),(26,301),(27,302),(28,303),(29,304),(30,305),(31,306),(32,307),(33,308),(34,309),(35,310),(36,311),(37,312),(38,313),(39,314),(40,315),(41,316),(42,317),(43,318),(44,319),(45,320),(46,321),(47,322),(49,323)]
  | 26 => [(26,324),(27,325),(28,326),(29,327),(30,328),(31,329),(32,330),(33,331),(34,332),(35,333),(36,334),(37,335),(38,336),(39,337),(40,338),(41,339),(42,340),(43,341),(44,342),(45,343),(46,344),(47,345),(48,346),(49,347),(50,348),(51,349)]
  | 27 => [(27,350),(28,351),(29,352),(30,353),(31,354),(32,355),(33,356),(34,357),(35,358),(36,359),(37,360),(38,361),(39,362),(40,363),(41,364),(42,365),(43,366),(44,367),(45,368),(46,369),(47,370),(48,371),(49,372),(50,373),(51,374),(52,375),(53,376)]
  | 28 => [(28,377),(29,378),(30,379),(31,380),(32,381),(33,382),(34,383),(35,384),(36,385),(37,386),(38,387),(39,388),(40,389),(41,390),(42,391),(43,392),(44,393),(45,394),(46,395),(47,396),(48,397),(49,398),(50,399),(51,400),(52,401),(53,402),(54,403),(55,404)]
  | 29 => [(29,405),(30,406),(31,407),(32,408),(33,409),(34,410),(35,411),(36,412),(37,413),(38,414),(39,415),(40,416),(41,417),(42,418),(43,419),(44,420),(45,421),(46,422),(47,423),(48,424),(49,425),(50,426),(51,427),(52,428),(53,429),(54,430),(55,431),(56,432),(57,433)]
  | 30 => [(30,434),(31,435),(32,436),(33,437),(34,438),(35,439),(36,440),(37,441),(38,442),(39,443),(40,444),(41,445),(42,446),(43,447),(44,448),(45,449),(46,450),(47,451),(48,452),(49,453),(50,454),(51,455),(52,456),(53,457),(54,458),(55,459),(56,460),(57,461),(58,462),(59,463)]
  | 31 => [(31,464),(32,465),(33,466),(34,467),(35,468),(36,469),(37,470),(38,471),(39,472),(40,473),(41,474),(42,475),(43,476),(44,477),(45,478),(46,479),(47,480),(48,481),(49,482),(50,483),(51,484),(52,485),(53,486),(54,487),(55,488),(56,489),(57,490),(58,491),(59,492),(60,493),(61,494)]
  | _ => []

def widths (a : ℕ) : List ℕ := (references a).map Prod.fst

def referencesOK (a : ℕ) : Bool :=
  (references a).all (fun p => decide (p.2 < 642 ∧ caseAt p.2=(a,p.1)))

def coversAt (a m : ℕ) : Bool :=
  decide (m < a) || (decide (a+2 ≤ m) &&
    decide (expected a (m-2) + a ≤ expected a m)) || decide (m ∈ widths a)

def scan (a : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => coversAt a m && scan a m

theorem sound_scan (a n : ℕ) (ok : scan a n = true) :
    ∀ w : Fin n, a ≤ w.val →
      (w.val < a+2 ∨ expected a w.val < expected a (w.val-2)+a) →
      w.val ∈ widths a := by
  intro w
  obtain ⟨m,hm⟩ := w
  change a ≤ m → (m < a+2 ∨ expected a m < expected a (m-2)+a) → m ∈ widths a
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at ok
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h|rfl
    · exact ih ok.2 h
    · have hh := ok.1
      simp only [coversAt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
      intro h1 h2
      rcases hh with (hlt|hle)|hmem
      · omega
      · omega
      · exact hmem

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover8 : ∀ w : Fin 298,
    8 ≤ w.val →
      (w.val < 8+2 ∨ expected 8 w.val < expected 8 (w.val-2)+8) →
    w.val ∈ widths 8 := by
  exact sound_scan 8 298 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs8 : referencesOK 8=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover9 : ∀ w : Fin 452,
    9 ≤ w.val →
      (w.val < 9+2 ∨ expected 9 w.val < expected 9 (w.val-2)+9) →
    w.val ∈ widths 9 := by
  exact sound_scan 9 452 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs9 : referencesOK 9=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover10 : ∀ w : Fin 652,
    10 ≤ w.val →
      (w.val < 10+2 ∨ expected 10 w.val < expected 10 (w.val-2)+10) →
    w.val ∈ widths 10 := by
  exact sound_scan 10 652 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs10 : referencesOK 10=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover11 : ∀ w : Fin 904,
    11 ≤ w.val →
      (w.val < 11+2 ∨ expected 11 w.val < expected 11 (w.val-2)+11) →
    w.val ∈ widths 11 := by
  exact sound_scan 11 904 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs11 : referencesOK 11=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover12 : ∀ w : Fin 1214,
    12 ≤ w.val →
      (w.val < 12+2 ∨ expected 12 w.val < expected 12 (w.val-2)+12) →
    w.val ∈ widths 12 := by
  exact sound_scan 12 1214 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs12 : referencesOK 12=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover13 : ∀ w : Fin 1588,
    13 ≤ w.val →
      (w.val < 13+2 ∨ expected 13 w.val < expected 13 (w.val-2)+13) →
    w.val ∈ widths 13 := by
  exact sound_scan 13 1588 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs13 : referencesOK 13=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover14 : ∀ w : Fin 2032,
    14 ≤ w.val →
      (w.val < 14+2 ∨ expected 14 w.val < expected 14 (w.val-2)+14) →
    w.val ∈ widths 14 := by
  exact sound_scan 14 2032 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs14 : referencesOK 14=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover15 : ∀ w : Fin 2552,
    15 ≤ w.val →
      (w.val < 15+2 ∨ expected 15 w.val < expected 15 (w.val-2)+15) →
    w.val ∈ widths 15 := by
  exact sound_scan 15 2552 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs15 : referencesOK 15=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover16 : ∀ w : Fin 3154,
    16 ≤ w.val →
      (w.val < 16+2 ∨ expected 16 w.val < expected 16 (w.val-2)+16) →
    w.val ∈ widths 16 := by
  exact sound_scan 16 3154 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs16 : referencesOK 16=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover17 : ∀ w : Fin 3844,
    17 ≤ w.val →
      (w.val < 17+2 ∨ expected 17 w.val < expected 17 (w.val-2)+17) →
    w.val ∈ widths 17 := by
  exact sound_scan 17 3844 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs17 : referencesOK 17=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover18 : ∀ w : Fin 4628,
    18 ≤ w.val →
      (w.val < 18+2 ∨ expected 18 w.val < expected 18 (w.val-2)+18) →
    w.val ∈ widths 18 := by
  exact sound_scan 18 4628 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs18 : referencesOK 18=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover19 : ∀ w : Fin 5512,
    19 ≤ w.val →
      (w.val < 19+2 ∨ expected 19 w.val < expected 19 (w.val-2)+19) →
    w.val ∈ widths 19 := by
  exact sound_scan 19 5512 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs19 : referencesOK 19=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover20 : ∀ w : Fin 6502,
    20 ≤ w.val →
      (w.val < 20+2 ∨ expected 20 w.val < expected 20 (w.val-2)+20) →
    w.val ∈ widths 20 := by
  exact sound_scan 20 6502 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs20 : referencesOK 20=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover21 : ∀ w : Fin 42,
    21 ≤ w.val →
      (w.val < 21+2 ∨ expected 21 w.val < expected 21 (w.val-2)+21) →
    w.val ∈ widths 21 := by
  exact sound_scan 21 42 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs21 : referencesOK 21=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover22 : ∀ w : Fin 44,
    22 ≤ w.val →
      (w.val < 22+2 ∨ expected 22 w.val < expected 22 (w.val-2)+22) →
    w.val ∈ widths 22 := by
  exact sound_scan 22 44 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs22 : referencesOK 22=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover23 : ∀ w : Fin 46,
    23 ≤ w.val →
      (w.val < 23+2 ∨ expected 23 w.val < expected 23 (w.val-2)+23) →
    w.val ∈ widths 23 := by
  exact sound_scan 23 46 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs23 : referencesOK 23=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover24 : ∀ w : Fin 48,
    24 ≤ w.val →
      (w.val < 24+2 ∨ expected 24 w.val < expected 24 (w.val-2)+24) →
    w.val ∈ widths 24 := by
  exact sound_scan 24 48 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs24 : referencesOK 24=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover25 : ∀ w : Fin 50,
    25 ≤ w.val →
      (w.val < 25+2 ∨ expected 25 w.val < expected 25 (w.val-2)+25) →
    w.val ∈ widths 25 := by
  exact sound_scan 25 50 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs25 : referencesOK 25=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover26 : ∀ w : Fin 52,
    26 ≤ w.val →
      (w.val < 26+2 ∨ expected 26 w.val < expected 26 (w.val-2)+26) →
    w.val ∈ widths 26 := by
  exact sound_scan 26 52 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs26 : referencesOK 26=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover27 : ∀ w : Fin 54,
    27 ≤ w.val →
      (w.val < 27+2 ∨ expected 27 w.val < expected 27 (w.val-2)+27) →
    w.val ∈ widths 27 := by
  exact sound_scan 27 54 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs27 : referencesOK 27=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover28 : ∀ w : Fin 56,
    28 ≤ w.val →
      (w.val < 28+2 ∨ expected 28 w.val < expected 28 (w.val-2)+28) →
    w.val ∈ widths 28 := by
  exact sound_scan 28 56 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs28 : referencesOK 28=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover29 : ∀ w : Fin 58,
    29 ≤ w.val →
      (w.val < 29+2 ∨ expected 29 w.val < expected 29 (w.val-2)+29) →
    w.val ∈ widths 29 := by
  exact sound_scan 29 58 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs29 : referencesOK 29=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover30 : ∀ w : Fin 60,
    30 ≤ w.val →
      (w.val < 30+2 ∨ expected 30 w.val < expected 30 (w.val-2)+30) →
    w.val ∈ widths 30 := by
  exact sound_scan 30 60 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs30 : referencesOK 30=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover31 : ∀ w : Fin 62,
    31 ≤ w.val →
      (w.val < 31+2 ∨ expected 31 w.val < expected 31 (w.val-2)+31) →
    w.val ∈ widths 31 := by
  exact sound_scan 31 62 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs31 : referencesOK 31=true := by
  decide +kernel

theorem lookup (a m : ℕ) (h : referencesOK a=true) (hm : m∈widths a) :
    ∃ i : Fin 642,caseAt i.val=(a,m) := by
  obtain ⟨p,hp,hpm⟩ := List.mem_map.mp hm
  have J := of_decide_eq_true (List.all_eq_true.mp h p hp)
  exact ⟨⟨p.2,J.1⟩,by rw [J.2,hpm]⟩

def FiniteInputs : Prop :=
  ∀ i : Fin 642,BoundedSquare (caseAt i.val).1 (caseAt i.val).2

def UniformInput : Prop :=
  ∀ a m : ℕ,8 ≤ a → a ≤ m →
    (32 ≤ a ∨ (21 ≤ a ∧ 2*a ≤ m)) → BoundedSquare a m

theorem finite_anchor (hf : FiniteInputs) (a m : ℕ)
    (ha : 8 ≤ a) (ha' : a < 32) (h : Anchor a m)
    (hcap : m ≤ a+a*(a-2)*(a-2)+1)
    (hn : a < 21 ∨ m < 2*a) : BoundedSquare a m := by
  have H : a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 ∨ a=30 ∨ a=31 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hlim : m < 298 := by omega
    obtain ⟨i,hi⟩ := lookup 8 m refs8
      (cover8 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 452 := by omega
    obtain ⟨i,hi⟩ := lookup 9 m refs9
      (cover9 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 652 := by omega
    obtain ⟨i,hi⟩ := lookup 10 m refs10
      (cover10 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 904 := by omega
    obtain ⟨i,hi⟩ := lookup 11 m refs11
      (cover11 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 1214 := by omega
    obtain ⟨i,hi⟩ := lookup 12 m refs12
      (cover12 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 1588 := by omega
    obtain ⟨i,hi⟩ := lookup 13 m refs13
      (cover13 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 2032 := by omega
    obtain ⟨i,hi⟩ := lookup 14 m refs14
      (cover14 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 2552 := by omega
    obtain ⟨i,hi⟩ := lookup 15 m refs15
      (cover15 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 3154 := by omega
    obtain ⟨i,hi⟩ := lookup 16 m refs16
      (cover16 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 3844 := by omega
    obtain ⟨i,hi⟩ := lookup 17 m refs17
      (cover17 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 4628 := by omega
    obtain ⟨i,hi⟩ := lookup 18 m refs18
      (cover18 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 5512 := by omega
    obtain ⟨i,hi⟩ := lookup 19 m refs19
      (cover19 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 6502 := by omega
    obtain ⟨i,hi⟩ := lookup 20 m refs20
      (cover20 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 42 := by omega
    obtain ⟨i,hi⟩ := lookup 21 m refs21
      (cover21 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 44 := by omega
    obtain ⟨i,hi⟩ := lookup 22 m refs22
      (cover22 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 46 := by omega
    obtain ⟨i,hi⟩ := lookup 23 m refs23
      (cover23 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 48 := by omega
    obtain ⟨i,hi⟩ := lookup 24 m refs24
      (cover24 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 50 := by omega
    obtain ⟨i,hi⟩ := lookup 25 m refs25
      (cover25 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 52 := by omega
    obtain ⟨i,hi⟩ := lookup 26 m refs26
      (cover26 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 54 := by omega
    obtain ⟨i,hi⟩ := lookup 27 m refs27
      (cover27 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 56 := by omega
    obtain ⟨i,hi⟩ := lookup 28 m refs28
      (cover28 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 58 := by omega
    obtain ⟨i,hi⟩ := lookup 29 m refs29
      (cover29 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 60 := by omega
    obtain ⟨i,hi⟩ := lookup 30 m refs30
      (cover30 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 62 := by omega
    obtain ⟨i,hi⟩ := lookup 31 m refs31
      (cover31 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J

/-- This is the literal official H2, with its exact integer grid
and quantifier order, once the explicit finite and uniform inputs
have been supplied. No old finite geometry is hidden in the import. -/
theorem exact_of_inputs (hf : FiniteInputs) (hu : UniformInput) :
    H2AnchorEquivalence.H2Exact := by
  apply H2AnchorEquivalence.exact_equivalence.mpr
  intro a m ha h hcap
  by_cases H : 32 ≤ a ∨ (21 ≤ a ∧ 2*a ≤ m)
  · exact hu a m ha h.1 H
  · exact finite_anchor hf a m ha (by omega) h hcap (by omega)

#print axioms finite_anchor
#print axioms exact_of_inputs
end ResearchVerification.Friedland.SquareH2.CompleteCoverage
