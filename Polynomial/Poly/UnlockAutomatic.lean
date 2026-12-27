import Poly.UnlockRender
import Poly.UnlockHost

/-! # Two-terminal strict witnesses from the physical graph.
No kernel labels, contracted graphs or cuts are supplied as input. -/
namespace Poly.Unlock
open Finset GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime GraphicTSP.MGraph
open Turing.MultiTapeTM ComputableInPolyTime Poly.Trim Poly.Block Poly.Repair
open Poly.Coupling Poly.Coupling.Physical Poly.Coupling.Source
open Gap Gap.Shore Gap.Labelled Gap.Slots
open scoped Classical

def binary (A : Rows) : GraphInput :=
  (A.length,(pairsBelow A.length).map fun e => (row A e.1).contains e.2)
def graph (A : Rows) := mgraphOfInput (binary A)

theorem binary_time : ComputableInPolyTime binary ER encGraphInput := by
  have hl := length_list EL
  rw [encGraphInput_eq]
  refine (unary_to_binary.comp hl).prod ((bits_encList_polyTime encBool).2.comp ?_)
  apply mapWithInput (pairsBelow_polytime.comp hl)
  unfold EL
  polytime

theorem graph_time : ComputableInPolyTime graph ER encMGraph :=
  mgraphOfInput_polytime.comp binary_time

def materialize (p : MGraph × Option (Witness Bool × Witness Bool)) : Trim.Pair :=
  let r := p.2.getD ((false,[]),(true,[]))
  (mat p.1 r.1.2,mat p.1 r.2.2)
def trial (z : Route) := materialize (graph z.1, Suppress.duo (graph z.1,z.2))

theorem materialize_time : ComputableInPolyTime materialize (encPair encMGraph encDummy) EP := by
  have hg := fst encMGraph encDummy
  have hv := optionGetDWithInput (snd encMGraph encDummy) (const ((false,[]),(true,[])))
  have h := (mat_time.comp (hg.prod hv.fst'.snd')).prod (mat_time.comp (hg.prod hv.snd'.snd'))
  exact h

theorem trial_time : ComputableInPolyTime trial ERoute EP := by
  have hg := graph_time.comp (fst ER PrismCost.encE)
  have ht := Suppress.duo_time.comp (hg.prod (snd _ _))
  exact materialize_time.comp (hg.prod ht)

theorem trial_machine : RunsInPolyTime ERoute EP trial :=
  runsInPolyTime_of_computableInPolyTime trial_time

variable {n : ℕ} {A : Rows} {G : SimpleGraph (Fin n)} {p q : Fin n}

theorem graph_eq (ha : Codes A G) : graph A = ofSimpleGraph G := by
  have he : binary A = graphInput G := by
    simp only [binary,ha.1,graphInput,adjBits_eq_map,pairsBelow_eq_map,List.map_map,Function.comp_def]
    congr 1
    exact congrArg (fun f => (finPairs n).map f)
      (funext fun e => Bool.eq_iff_iff.mpr
        (List.contains_iff_mem.trans ((ha.2 _ _).trans decide_eq_true_iff.symm)))
  rw [graph,he,mgraphOfInput_graphInput]

theorem unpack_open {m : (ofSimpleGraph G).Edge → ℕ} (ht : p ≠ q)
    (hc : (ofSimpleGraph G).ConnectedBy fun e => 0 < m e)
    (hd : ∀ v ∈ (ofSimpleGraph G).verts, (ofSimpleGraph G).degOf m v % 2 =
      terminals true p.val q.val v % 2) :
    OpenTour G p q (unpack G m) := by

  refine ⟨matrix_symm _ _ _,?_,?_,?_⟩
  · intro i j hij
    unfold unpack Gap.Labelled.matrix
    apply sum_eq_zero
    intro e _
    have h := (ordered G e).2
    have h' := h.symm
    split_ifs <;> grind
  · intro v
    rw [unpack,matrix_degree _ _ _ (fun e => (ordered G e).2.ne),inc,sum_filter]
    have he := hd v.val (List.mem_range.mpr v.isLt)
    have hi (e : (ofSimpleGraph G).Edge) :
        (ofSimpleGraph G).Incident e v.val ↔ leftEnd G e = v ∨ rightEnd G e = v := by
      rw [incident_iff,Fin.ext_iff,Fin.ext_iff]; rfl
    rw [Nat.odd_iff]
    simp only [degOf,hi,terminals,Multi.deficit,ite_true,Fin.val_inj] at he
    rw [he]
    split_ifs <;> grind
  · intro S hs hn
    by_contra! hb
    have same (i j : Fin n) (h : 0 < unpack G m i j) (hi : i ∈ S) : j ∈ S := by
      by_contra hj
      have he := single_le_sum (f:=fun j => unpack G m i j) (fun _ _ => Nat.zero_le _)
        (mem_compl.mpr hj : j ∈ Sᶜ)
      have ho := single_le_sum (f:=fun i => ∑ j ∈ Sᶜ, unpack G m i j)
        (fun _ _ => Nat.zero_le _) hi
      exact (not_lt.mpr hb) ((h.trans_le he).trans_le ho)
    let p := fun x : ℕ => ∃ i ∈ S, i.val = x
    have hp (i : Fin n) : p i.val ↔ i ∈ S := by simp [p,Fin.val_inj]
    have he (e : (ofSimpleGraph G).Edge) (hm : 0 < m e) :
        p ((ofSimpleGraph G).ends e).1 ↔ p ((ofSimpleGraph G).ends e).2 := by
      change p (leftEnd G e).val ↔ p (rightEnd G e).val
      rw [hp,hp]
      have hpos := matrix_uses (leftEnd G) (rightEnd G) m e hm
      exact ⟨same _ _ hpos,same _ _ (by rw [unpack,matrix_symm]; exact hpos)⟩
    obtain ⟨i,hi⟩ := hs
    apply hn
    apply eq_univ_of_forall
    intro j
    have h := hc i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
    exact (hp j).mp ((along p he h).mp ((hp i).mpr hi))

theorem trial_spec (ha : Codes A G) (hb : ConnectedOn G univ 2) (hd : Subcubic G)
    (ht : p ≠ q) (hp : (neigh G p).card = 2) (hq : (neigh G q).card = 2)
    {X : Finset (Fin n)} (hx : 3 ≤ X.card) (hl : Adaptive.Protected G p q X) :
    Good G p q (trial (A,p.val,q.val)) := by
  obtain ⟨a,b,he,hi,hj,hc,ho,hs⟩ := protected_duo hb hd ht hp hq hx hl
  change Suppress.duo (ofSimpleGraph G,p.val,q.val) = some (a,b) at he
  simp only [trial,materialize,graph_eq ha,he,Option.getD_some,Good,mat_eq]
  refine ⟨unpack_tour ⟨?_,hc.1⟩,unpack_open ht ho.1 ?_,?_⟩
  · intro i hv
    have hh := hc.2.1 i hv
    rw [Nat.even_iff,hh,hi]
    rfl
  · intro i hv
    rw [ho.2.1 i hv,hj]
  rw [unpack_cost,unpack_cost,hc.2.2.2,ho.2.2.2]
  exact_mod_cast hs

theorem piece_spec (ha : Codes A G) (h : Source.Piece G p q)
    (hn : ∃ v, (neigh G v).card = 3) :
    Good G p q (trial (A,p.val,q.val)) := by
  obtain ⟨v,hv⟩ := hn
  have hp : p ≠ v := by intro he; rw [← he,h.left] at hv; contradiction
  have hq : q ≠ v := by intro he; rw [← he,h.right] at hv; contradiction
  apply trial_spec ha h.base h.subcubic h.distinct h.left h.right (X:={p,q,v})
    (by simp [hp,hq,h.distinct])
  intro S hs i hi j hj hi' hj'
  simp only [mem_insert,mem_singleton] at hi hj
  by_cases h₁ : p ∈ S
  · rw [← Shore.flip]
    exact h.cuts Sᶜ (by simp [h₁]) (by simp only [mem_compl];tauto) v (by simp;grind) hv
  exact h.cuts S h₁ (by tauto) v (by grind) hv

theorem leaf_machine :
    RunsInPolyTime ERoute EP trial ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {A : Rows} {p q : Fin n},
      Codes A G → Gap.Source.KernelPiece G p q →
      Good G p q (trial (A,p.val,q.val)) :=
  ⟨trial_machine,fun ha h => piece_spec ha h.toPiece h.noncycle⟩

end Poly.Unlock
