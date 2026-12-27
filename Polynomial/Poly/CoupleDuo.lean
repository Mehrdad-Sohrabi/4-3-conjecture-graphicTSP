import Poly.CoupleBare

/-! # Physical two-terminal machine on an unexpanded graph -/
namespace Poly.Coupling.Source
open Stack Stack.Bits Physical Finset GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

def addEdge (G : MGraph) (p q : ℕ) : MGraph := ⟨G.verts,(p,q)::G.edges⟩

abbrev Duo := MGraph × ℕ × ℕ
abbrev encDuo := encPair encMGraph (encPair encUnary encUnary)

def duoInput (u : Duo) : Input ℕ := ((u.1,addEdge u.1 u.2.1 u.2.2),positions u.1 1,0)

def duo := computeTwo ∘ duoInput

theorem duo_time : ComputableInPolyTime duo encDuo encDummy := by
  apply computeTwo_time.comp
  unfold duoInput addEdge positions
  polytime

theorem duo_machine : RunsInPolyTime encDuo encDummy duo :=
  runsInPolyTime_of_computableInPolyTime duo_time

variable {G : MGraph} {p q : ℕ}

theorem show_duo (hG : G.WF) (p q : Points G) (z : List Bool) :
    let x := pack bit (positions G 1) 0 z
    FrontTwo (addEdge G p q) z (bare hG x.2 p q) x.1 (terminals x.1 p q) := by
  let x := Bits.read (positions G 1) z
  have he (f : Cost) : marks (addEdge G p q) z f =
      (if bit 0 z then f p q else 0) + total (raw hG x) Subtype.val f := by
    rw [raw_marks,extended_marks G z _ f [(p,q)] rfl]
    simp [amount,List.range_succ,x]
  refine ⟨⟨Subtype.val,?_⟩,rfl⟩
  have hi (i : Points G) : i.val ∈ (addEdge G p q).verts := List.mem_toFinset.mp i.property
  have ho (v) (hv : v ∈ (addEdge G p q).verts) : ∃ i : Points G, i.val = v :=
    ⟨⟨v,List.mem_toFinset.mpr hv⟩,rfl⟩
  change if bit 0 z then Display _ _ ((raw hG x).add p q) _ else Display _ _ (raw hG x) _
  split <;> rename_i hb
  · refine ⟨Subtype.val_injective,hi,ho,fun f _ => ?_⟩
    rw [he,ite_eq_left hb]
    simp [total,Multi.add,Fintype.sum_option]
  refine ⟨Subtype.val_injective,hi,ho,fun f _ => ?_⟩
  rw [he,ite_eq_right hb,zero_add]

theorem duo_spec {X : Finset ℕ} (hw : G.WF) (hc : G.IsConnected)
    (h : Cut.Kernel (addEdge G p q)) (hb : Cut.Block (addEdge G p q) X) :
    ∃ a b, duo (G,p,q) = some (a,b) ∧ a.1 = false ∧ b.1 = true ∧
      Accept G (fun i => terminals i p q) a ∧ Accept G (fun i => terminals i p q) b ∧
      a.2.sum + 2*b.2.sum + 6 ≤ 4*G.card := by
  have hpq := h.wf.2 (p,q) List.mem_cons_self
  have hn : 1 ≤ G.card := Nat.le_trans (by decide : 1 ≤ 2) h.order
  refine computeTwo_result (V:=Points G) (ix:=positions G 1) (j:=0)
    (T:=fun i => terminals i p q) (s:=0) (d:=Fin.elim0)
    hw hc hn h hb ?_ (by simp [addEdge]) (fun i => Fin.elim0 i) ?_
  · intro i hi
    simpa [addEdge,add_comm] using positions_ok hi
  intro z _ _
  dsimp only
  rw [live_empty]
  exact ⟨_,show_duo hw ⟨p,List.mem_toFinset.mpr hpq.1⟩
    ⟨q,List.mem_toFinset.mpr hpq.2.1⟩ z⟩

end Poly.Coupling.Source
