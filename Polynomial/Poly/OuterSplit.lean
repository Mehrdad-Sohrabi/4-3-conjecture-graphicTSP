import Poly.OuterMachine

/-! # Splitting the requested safe incidence bundles simultaneously

The input table is indexed by vertex name. The entry at v lists the
original edge positions in the bundle. Both copies of each vertex are
retained, so no renumbering is required for empty bundles. The original
edge positions come first, followed by one stem per nonempty bundle.
-/
namespace Poly.Outer
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits

abbrev Table := List (List ℕ)
abbrev Input := MGraph × Table
abbrev encTable := encList I
abbrev encInput := encPair encMGraph encTable

def label (v : ℕ) (flag : Bool) := 2*v + (if flag then 1 else 0)

def move (R : Table) (v i : ℕ) := label v ((R.getD v []).contains i)

def adjusted (G : MGraph) (R : Table) (i : ℕ) :=
  (move R (G.endsN i).1 i,move R (G.endsN i).2 i)

def sites (G : MGraph) (R : Table) := G.verts.filter fun v => !(R.getD v []).isEmpty

def stem (v : ℕ) := (label v true,label v false)

def split (x : Input) : MGraph where
  verts := (x.1.verts.map fun v => label v false) ++ (x.1.verts.map fun v => label v true)
  edges := (indices x.1).map (adjusted x.1 x.2) ++ (sites x.1 x.2).map stem

def joint (x : Input) := project x.1 (law (split x))

theorem split_time : ComputableInPolyTime split encInput encMGraph := by
  unfold split encInput encTable I indices sites adjusted move stem label
  polytime

theorem joint_time : ComputableInPolyTime joint encInput (Machine.encLaw E) := by
  have h := Machine.law_parts.comp (law_time.comp split_time)
  have hi := indices_time.comp (fst encMGraph encTable)
  exact Machine.law_make.comp (h.fst'.prod (mapWithInput h.snd'
    (Machine.make_time (read_time.comp
      ((hi.comp (fst _ _)).prod (Machine.value_time (snd _ _))))
      (Machine.mass_time (snd _ _)))))

theorem joint_machine : RunsInPolyTime encInput (Machine.encLaw E) joint :=
  runsInPolyTime_of_computableInPolyTime joint_time

variable {G : MGraph} {R : Table}

theorem shape (G : MGraph) (R : Table) :
    (split (G,R)).edges.length = G.edges.length + (sites G R).length := by
  simp [split,indices]

theorem old_edge (e : (split (G,R)).Edge) (he : e.val < G.edges.length) :
    (split (G,R)).ends e = adjusted G R e.val := by
  have hh : e.val < ((indices G).map (adjusted G R)).length := by simpa [indices]
  change (((indices G).map (adjusted G R) ++ (sites G R).map stem)[e.val]'e.isLt) = _
  erw [List.getElem_append_left hh]
  simp [indices]

theorem stem_edge (e : (split (G,R)).Edge) (he : G.edges.length ≤ e.val) :
    (split (G,R)).ends e = stem ((sites G R).getD (e.val - G.edges.length) 0) := by
  have hh : ((indices G).map (adjusted G R)).length ≤ e.val := by simpa [indices]
  have h := e.isLt.trans_eq (shape G R)
  have hv : e.val - G.edges.length < (sites G R).length := by omega
  change (((indices G).map (adjusted G R) ++ (sites G R).map stem)[e.val]'e.isLt) = _
  erw [List.getElem_append_right hh]
  simp [indices,hv]

end Poly.Outer
