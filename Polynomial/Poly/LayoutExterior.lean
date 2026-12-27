import Poly.LayoutForest
import Poly.RelabelMatrix

/-! # Physical edges of the host between members

The encoded physical pair is in increasing order. The mathematical labels
in Gap use a noncomputable ordering. The proven bijection forgets the
difference in orientation, without identifying parallel quotient links.
-/
namespace Poly.Layout
open Trim Gap Gap.Contraction GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Input := Block.Matrix.Instance
abbrev EI := Block.Matrix.encInstance
abbrev Pair := ℕ × ℕ
abbrev EP := encPair encUnary encUnary
abbrev EE := encList EP

def exterior (p : Input) :=
  (edgesOfInput p.1).filter fun z => leader p.2 z.1 != leader p.2 z.2

def hostRows (g : GraphInput) : Rows :=
  let s := List.range (numVerts g)
  s.map fun i => s.filter fun j =>
    (edgesOfInput g).contains (i,j) || (edgesOfInput g).contains (j,i)

def host (p : Input) := project p.2 (hostRows p.1)

theorem exterior_time : ComputableInPolyTime exterior EI EE := by
  unfold exterior EI EE EP Block.Matrix.encInstance
  fun_prop

theorem hostRows_time : ComputableInPolyTime hostRows encGraphInput ER := by
  unfold hostRows ER EL
  dsimp only
  fun_prop

theorem host_time : ComputableInPolyTime host EI ER :=
  project_time (snd _ _) (hostRows_time.comp (fst _ _))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

theorem edge_iff (i j : Fin n) :
    (i.val,j.val) ∈ edgesOfInput (graphInput G) ↔ i < j ∧ G.Adj i j := by
  rw [mem_edgesOfInput_graphInput]
  constructor
  · rintro ⟨a,b,hab,he,h⟩
    obtain ⟨rfl,rfl⟩ : i = a ∧ j = b := ⟨Fin.ext (Prod.mk.inj h).1,Fin.ext (Prod.mk.inj h).2⟩
    exact ⟨hab,he⟩
  rintro ⟨hl,he⟩
  exact ⟨i,j,hl,he,rfl⟩

theorem hostRows_codes (G : SimpleGraph (Fin n)) : Codes (hostRows (graphInput G)) G := by
  unfold hostRows
  dsimp only
  rw [numVerts_graphInput]
  refine ⟨by simp,?_⟩
  intro i j
  simp only [row_range,List.mem_filter,List.mem_range,Fin.isLt,true_and,Bool.or_eq_true,
    List.contains_iff_mem,edge_iff]
  exact ⟨fun h => h.elim And.right (fun h => h.2.symm), fun h =>
    (lt_or_gt_of_ne h.ne).imp (fun a => ⟨a,h⟩) (fun a => ⟨a,h.symm⟩)⟩

theorem host_mem (h : Recorded d C) (k l : C.Piece) :
    name d C l ∈ row (host (graphInput G,d)) (name d C k) ↔ (graph C.packing G).Adj k l :=
  project_mem h (hostRows_codes G) k l

theorem exterior_mem (h : Recorded d C) (i j : Fin n) :
    (i.val,j.val) ∈ exterior (graphInput G,d) ↔
      (i < j ∧ G.Adj i j) ∧ C.owner i ≠ C.owner j := by
  simp only [exterior,List.mem_filter,edge_iff,bne_iff_ne,ne_eq,leader_iff h]

def sorted (i j : ℕ) : Pair := if i < j then (i,j) else (j,i)
def code {M G : SimpleGraph (Fin n)} (z : Edge M G) := sorted z.val.1.val z.val.2.val

theorem sorted_comm (i j : ℕ) : sorted i j = sorted j i := by
  unfold sorted
  split_ifs <;> simp_all <;> omega

theorem code_eq {M G : SimpleGraph (Fin n)} (z : Edge M G) {i j : Fin n}
    (he : z.val = (i,j) ∨ z.val = (j,i)) : code z = sorted i.val j.val := by
  rcases he with h|h
  · rw [code,h]
  rw [code,h]
  exact sorted_comm _ _

theorem code_inj {M G : SimpleGraph (Fin n)} :
    Function.Injective (code (M:=M) (G:=G)) := by
  intro e f he
  have ho : e.val = f.val ∨ e.val = f.val.swap := by
    unfold code sorted at he
    split_ifs at he <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj he <;>
      first | exact .inl (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
            | exact .inr (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
            | exact .inl (Prod.ext (Fin.ext h₂) (Fin.ext h₁))
            | exact .inr (Prod.ext (Fin.ext h₂) (Fin.ext h₁))
  rcases ho with h|h
  · exact Subtype.ext h
  have hi := e.property.2.2
  rw [h] at hi
  exact (lt_asymm f.property.2.2 hi).elim

theorem code_mem (h : Recorded d C) (z : Edge C.packing G) :
    code z ∈ exterior (graphInput G,d) := by
  obtain ⟨he,hn,_⟩ := z.property
  rcases lt_or_gt_of_ne he.ne with hl|hl
  · rw [code,sorted,ite_eq_left (Fin.lt_def.mp hl)]
    exact (exterior_mem h _ _).mpr ⟨⟨hl,he⟩,hn⟩
  rw [code,sorted,ite_eq_right (not_lt.mpr (Fin.lt_def.mp hl).le)]
  exact (exterior_mem h _ _).mpr ⟨⟨hl,he.symm⟩,hn.symm⟩

theorem in_exterior (h : Recorded d C) {p : Pair} :
    p ∈ exterior (graphInput G,d) ↔ ∃ z : Edge C.packing G, code z = p := by
  refine ⟨fun hp => ?_,by rintro ⟨z,rfl⟩; exact code_mem h z⟩
  obtain ⟨i,j,hl,he,rfl⟩ := (mem_edgesOfInput_graphInput _).mp (List.mem_filter.mp hp).1
  obtain ⟨z,hz⟩ := labelled he ((exterior_mem h i j).mp hp).2
  exact ⟨z,(code_eq z hz).trans (ite_eq_left (Fin.lt_def.mp hl))⟩

noncomputable def labelling (h : Recorded d C) :
    Edge C.packing G ≃ {p // p ∈ exterior (graphInput G,d)} :=
  Equiv.ofBijective (fun z => ⟨code z,code_mem h z⟩)
    ⟨fun _ _ he => code_inj (congrArg Subtype.val he),by
      rintro ⟨i,hi⟩
      obtain ⟨z,hz⟩ := (in_exterior h).mp hi
      exact ⟨z,Subtype.ext hz⟩⟩

theorem exterior_nodup (p : Input) : (exterior p).Nodup :=
  (nodup_edgesOfInput _).filter _

end Poly.Layout
