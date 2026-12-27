import Poly.RedRunRows

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

def skips3 (H : MGraph) : List Trio := Weave.trials (List.range (H.edges.length + 1))

def cut3 (H : MGraph) (s : Trio) : MGraph :=
  ⟨H.verts,H.edges.filter fun e =>
    let i := H.edges.idxOf e
    i != s.1 && i != s.2.1 && i != s.2.2⟩

def restore3 (H J : MGraph) (x : List ℕ) := H.edges.map fun e =>
  if J.edges.contains e then x.getD (J.edges.idxOf e) 0 else 0

def table3 (H : MGraph) (t s : Trio) : Rows :=
  let J := cut3 H s
  (tables ((J,t),(0,0),[])).map (restore3 H J)

def extra3 (H : MGraph) : Rows :=
  (Weave.trials H.verts).flatMap fun t => (skips3 H).flatMap fun s => table3 H t s

def redStation3 (p : Layout.Input) (w : Solution) (i : ℕ) : Station :=
  let u := redStation p w i
  (u.1,u.2.1,u.2.2 ++ extra3 u.1.1)

theorem cut3_time : ComputableInPolyTime (fun q : MGraph × Trio => cut3 q.1 q.2)
    (encPair encMGraph ETrio) encMGraph := by
  unfold cut3 ETrio
  apply GraphicTSP.Matching.mk' <;> fun_prop

theorem restore3_time : ComputableInPolyTime
    (fun q : MGraph × MGraph × List ℕ => restore3 q.1 q.2.1 q.2.2)
    (encPair encMGraph (encPair encMGraph EL)) EL := by
  unfold restore3 EL
  fun_prop

theorem skips3_time : ComputableInPolyTime skips3 encMGraph (encList ETrio) := by
  unfold skips3
  refine Weave.trials_time.comp (g:=fun H : MGraph => List.range (H.edges.length + 1)) ?_
  unfold EL
  fun_prop

theorem table3_time : ComputableInPolyTime
    (fun q : (MGraph × Trio) × Trio => table3 q.1.1 q.1.2 q.2)
    (encPair (encPair encMGraph ETrio) ETrio) ER := by
  have h := fst (encPair encMGraph ETrio) ETrio
  have j := cut3_time.comp (h.fst'.prod (snd _ _))
  have a := tables_time.comp ((j.prod h.snd').prod (const ((0,0),[])))
  have b := fst (encPair (encPair encMGraph ETrio) ETrio) EL
  exact mapWithInput (f:=fun q : (MGraph × Trio) × Trio =>
    restore3 q.1.1 (cut3 q.1.1 q.2)) a
      (restore3_time.comp (b.fst'.fst'.prod ((j.comp b).prod (snd _ _))))

theorem extra3_time : ComputableInPolyTime extra3 encMGraph ER := by
  exact flatMapWithInput (f:=fun H : MGraph => fun t =>
    (skips3 H).flatMap fun s => table3 H t s)
      (Weave.trials_time.comp (GraphicTSP.Matching.verts' id'))
      (flatMapWithInput (f:=fun q : MGraph × Trio => table3 q.1 q.2)
        (skips3_time.comp (fst _ _)) table3_time)

theorem redStation3_time : ComputableInPolyTime (fun a : Desk => redStation3 a.1.1 a.1.2 a.2)
    EDesk Weave.ES := by
  unfold redStation3
  dsimp only
  exact redStation_time.fst'.prod (redStation_time.snd'.fst'.prod
    (listAppend' redStation_time.snd'.snd' (extra3_time.comp redStation_time.fst'.fst')))

theorem redStation3_include {S : Finset (Fin n)}
    {level : Fin n → ℕ} {I : Type} [Fintype I] {rs : I → Common}
    {wt : I → ℝ} {z : ℝ} {p : Layout.Input} {i : ℕ}
    (hh : Earns G S v level rs wt (redStation p w i) z) :
    Earns G S v level rs wt (redStation3 p w i) z :=
  hh.enlarge rfl rfl (tables_append _ _)

def RedEarns3 (d : Record) (X : Wiring C.packing G) (w : Solution) (v : Fin n)
    (l : Coupling.Law (List Bool)) (k : C.Piece) (z : ℝ) :=
  Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
    (redStation3 (graphInput G,d) w (name d C k)) z

theorem RedEarns.three {z : ℝ} (he : RedEarns d X w v l k z) :
    RedEarns3 d X w v l k z := redStation3_include he

end Poly.Layout.Physical
