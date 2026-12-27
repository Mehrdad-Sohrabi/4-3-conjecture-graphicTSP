import Poly.CoupleBare

/-! # Physical three-terminal machine on an unexpanded graph -/
namespace Poly.Coupling.Source
open Stack Stack.Bits Physical Finset GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

def star (G : MGraph) (v p q r : ℕ) : MGraph :=
  ⟨v::G.verts,(p,v)::(q,v)::(r,v)::G.edges⟩

abbrev Trio := MGraph × (ℕ × ℕ) × ℕ × ℕ
abbrev encTrio := encPair encMGraph (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))

def trioInput (u : Trio) : Input (ℕ × ℕ) :=
  ((u.1,star u.1 u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2),positions u.1 3,0,1)
def trio := computeThree ∘ trioInput

theorem trio_time : ComputableInPolyTime trio encTrio (encHub encThree) := by
  apply computeThree_time.comp
  unfold trioInput star positions
  polytime

theorem trio_machine : RunsInPolyTime encTrio (encHub encThree) trio :=
  runsInPolyTime_of_computableInPolyTime trio_time

variable {G : MGraph} {p q r v : ℕ} {z : List Bool}

theorem star_marks (G : MGraph) (v p q r : ℕ) (z : List Bool) (f : Cost) :
    marks (star G v p q r) z f =
      ((if bit 0 z then f p v else 0) + (if bit 1 z then f q v else 0) +
        (if bit 2 z then f r v else 0)) + marks G (Bits.read (positions G 3) z) f := by
  rw [extended_marks G z _ f [(p,v),(q,v),(r,v)] rfl]
  simp [amount,show List.range 3 = [0,1,2] from rfl,add_assoc]

structure Ends (G : MGraph) (v p q r : ℕ) : Prop where
  fresh : v ∉ G.verts
  first : p ∈ G.verts
  second : q ∈ G.verts
  third : r ∈ G.verts

theorem star_ends (hs : (star G v p q r).WF) : Ends G v p q r := by
  have h (a : ℕ) (ha : (a,v) ∈ (star G v p q r).edges) : a ∈ G.verts := by
    have hi := hs.2 (a,v) ha
    exact (List.mem_cons.mp hi.1).resolve_left hi.2.2
  exact ⟨(List.nodup_cons.mp hs.1).1,h p (by simp [star]),
    h q (by simp [star]),h r (by simp [star])⟩

theorem star_state (hw : G.WF) (hs : (star G v p q r).WF)
    (hz : Regular (star G v p q r) z) :
    Bits.read [0,1,2] z = pairBits (omission (0,1) z) := by
  have hu := star_ends hs
  have he (x : List Bool) : marks G x (unitFee v) = 0 := by
    unfold marks
    refine sum_eq_zero fun i _ => ?_
    simp [unitFee,ne_of_mem_of_not_mem (hw.fst_mem i) hu.fresh,
      ne_of_mem_of_not_mem (hw.snd_mem i) hu.fresh]
  have hh := hz v List.mem_cons_self
  rw [degree_marks hs,star_marks,he] at hh
  simp only [unitFee,ne_of_mem_of_not_mem hu.first hu.fresh,
    ne_of_mem_of_not_mem hu.second hu.fresh,ne_of_mem_of_not_mem hu.third hu.fresh,
    ite_false,ite_true,zero_add,add_zero] at hh
  change [bit 0 z,bit 1 z,bit 2 z] = _
  cases h₀ : bit 0 z <;> cases h₁ : bit 1 z <;> cases h₂ : bit 2 z <;>
    simp [h₀,h₁,h₂,omission] at hh ⊢ <;> decide

def pairT {α : Type} (p q r : α) (i : Fin 3) : α × α :=
  if i = 0 then (q,r) else if i = 1 then (p,r) else (p,q)

def trioT (p q r : ℕ) (i : Fin 3) : ℕ → ℕ :=
  terminals true (pairT p q r i).1 (pairT p q r i).2

def tagged (G : MGraph) (v : ℕ) (i : Option (Points G)) := i.elim v Subtype.val

theorem pair_marks (p q r : Points G) (v : ℕ) (f : Cost)
    (hz : Bits.read [0,1,2] z = pairBits (omission (0,1) z)) :
    let u := pairT p q r (omission (0,1) z)
    (if bit 0 z then f p v else 0) + (if bit 1 z then f q v else 0) +
      (if bit 2 z then f r v else 0) = f u.1 v + f u.2 v := by
  change [bit 0 z,bit 1 z,bit 2 z] = _ at hz
  generalize omission (0,1) z = k at *
  fin_cases k
  · change _ = [false,true,true] at hz
    simp only [List.cons.injEq] at hz
    rw [hz.1,hz.2.1,hz.2.2.1]
    simp [pairT]
  · change _ = [true,false,true] at hz
    simp only [List.cons.injEq] at hz
    rw [hz.1,hz.2.1,hz.2.2.1]
    simp [pairT]
  change _ = [true,true,false] at hz
  simp only [List.cons.injEq] at hz
  rw [hz.1,hz.2.1,hz.2.2.1]
  simp [pairT]

theorem show_trio (hG : G.WF) (p q r : Points G) (hv : v ∉ G.verts)
    (hz : Bits.read [0,1,2] z = pairBits (omission (0,1) z)) :
    let x := pack omission (positions G 3) (0,1) z
    let u := pairT p q r x.1
    FrontThree (star G v p q r) z (bare hG x.2 u.1 u.2) (trioT p q r x.1) := by
  let x := Bits.read (positions G 3) z
  let u := pairT p q r (omission (0,1) z)
  refine ⟨⟨tagged G v,?_⟩,?_⟩
  · change Display _ _ ((raw hG x).hub u.1 u.2) _
    constructor
    · have hh (a : Points G) : a.val ≠ v :=
        ne_of_mem_of_not_mem (List.mem_toFinset.mp a.property) hv
      rintro (_|a) (_|b) he
      · rfl
      · exact (hh b he.symm).elim
      · exact (hh a he).elim
      exact congrArg some (Subtype.ext he)
    · rintro (_|a)
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_toFinset.mp a.property)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨none,rfl⟩
      exact ⟨some ⟨a,List.mem_toFinset.mpr ha⟩,rfl⟩
    intro f _
    rw [star_marks,pair_marks p q r v f hz,← raw_marks hG]
    simp [total,Multi.hub,Multi.add,Fintype.sum_option,tagged,add_assoc,x,u]
  change trioT p q r (omission (0,1) z) =
    terminals true (pairT p q r (omission (0,1) z)).1 (pairT p q r (omission (0,1) z)).2
  generalize omission (0,1) z = k
  fin_cases k <;> rfl

theorem trio_spec {X : Finset ℕ} (hw : G.WF) (hc : G.IsConnected)
    (h : Cut.Kernel (star G v p q r)) (hb : Cut.Block (star G v p q r) X) :
    ∃ a b c, trio (G,(v,p),q,r) = some (a,b,c) ∧ a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧
      Accept G (trioT p q r) a ∧ Accept G (trioT p q r) b ∧ Accept G (trioT p q r) c ∧
      a.2.sum + b.2.sum + c.2.sum + 6 ≤ 4*G.card := by
  have he := star_ends h.wf
  have hn : 1 ≤ G.card := List.length_pos_iff_exists_mem.mpr ⟨p,he.first⟩
  refine computeThree_result (V:=Points G) (ix:=positions G 3) (j:=(0,1)) (k:=2)
    (T:=trioT p q r) (s:=0) (d:=Fin.elim0) hw hc hn h hb ?_
    (by simp [star]) (fun _ _ => star_state hw h.wf) (fun i => Fin.elim0 i) ?_
  · intro i hi
    have := positions_ok hi
    simp only [star,List.length_cons]
    omega
  intro z _ hz
  dsimp only
  rw [live_empty]
  exact ⟨_,show_trio hw ⟨p,List.mem_toFinset.mpr he.first⟩
    ⟨q,List.mem_toFinset.mpr he.second⟩ ⟨r,List.mem_toFinset.mpr he.third⟩
    he.fresh (star_state hw h.wf hz)⟩

end Poly.Coupling.Source
