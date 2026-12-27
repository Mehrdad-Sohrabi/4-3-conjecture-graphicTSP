import Poly.PlainFar
import Poly.PlainSingle

namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}
variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}

theorem record_twin {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {L : Links.Ends V E} {K D : Finset V} {q : ↥D} {u : E → Bool} {R : Rims L}
    (hl : ∀ e, L.a e ≠ L.b e) (A : Course L K D u q)
    (ht : ∀ i ∈ K, Three (R i)) (he : innerEnd q A.a ∨ innerEnd q A.b) :
    Twin A R := by
  have h : ∃ d, (d = A.a ∨ d = A.b) ∧ innerEnd q d := by
    rcases he with he|he
    · exact ⟨_,.inl rfl,he⟩
    exact ⟨_,.inr rfl,he⟩
  obtain ⟨d,hd,v,hv,hj⟩ := h
  have ho : ∃ i, A.net.label i = d := by
    rcases hd with rfl|rfl
    · exact A.net.occurs.1
    exact A.net.occurs.2
  obtain ⟨i,hi⟩ := ho
  have hq : A.tail i = q.val := (A.central _).mpr (hi ▸ hd)
  have he' := A.joins i
  rw [hq,show A.edge i = d.val from congrArg Subtype.val hi] at he'
  have hn := hl d.val
  unfold Links.Ends.joins at he' hj
  have hv' : A.head i = v := by grind
  exact ⟨ht _ (A.sub q.property),i,hq,A.head_used i (hv'.symm ▸ A.sub hv),by grind,
    ht _ (hv'.symm ▸ A.sub hv)⟩

theorem twin_choice (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (ht : ∀ i ∈ partSet d C f.1, Three (C.mixed i))
    (hj : j ∈ twins (work G d f)) :
    Answer hint d C f (asCourse (work G d f) j (0,0)) := by
  obtain ⟨q,a,b,rfl,ha⟩ := find_job h hf (List.mem_filter.mp hj).1
  have he := (twins_iff h hf ha).mp hj
  obtain ⟨A,h₁,h₂,hA⟩ := course h hf ha
  exact .inl ⟨q,A,rfl,hA,.inl ⟨rfl,record_twin Contraction.loopless A ht (by rwa [h₁,h₂])⟩⟩

theorem last_case (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (hk : partSet d C f.2.1 = partSet d C f.1)
    (hm : twins (work G d f) = []) :
    (partSet d C f.1).card = 1 := by
  let K := partSet d C f.1
  let D := partSet d C f.2.1
  have hp : 0 < K.card := card_pos.mpr ⟨x,in_decode.mpr hf.starts⟩
  suffices ¬ 1 < K.card by change K.card = 1;omega
  intro hn
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hn
  obtain ⟨u,hu,_,v,hv,_,_,e,he⟩ := hf.privateSet.conn {i}
    ⟨i,hi,by simp⟩ ⟨j,hj,by simpa using hij.symm⟩
  have hu' : u ∈ D := by rw [show D = K from hk]; exact hu
  have hv' : v ∈ D := by rw [show D = K from hk]; exact hv
  let q : ↥D := ⟨u,hu'⟩
  obtain ⟨a,ha,hj⟩ := to_core he hu' hu (.inl hv')
  have hc : Spot q a := by
    change (Ear.core C.exterior K D).joins a (some q) _ at hj
    unfold Links.Ends.joins at hj
    unfold Spot hits
    tauto
  obtain ⟨b,c,hj,hb,hc',ho⟩ := feasible_job (model h hf)
    (core_loopless Contraction.loopless) (Option.some_ne_none q) (forced hc)
  have hi : innerEnd q a := ⟨v,hv',by rwa [ha]⟩
  have hl : Found hint d C f q b c := ⟨hj,hb,hc'⟩
  apply List.ne_nil_of_mem ((twins_iff h hf hl).mpr _) hm
  rcases ho with h|h
  · left; rwa [h]
  right; rwa [h]

end Poly.Plain
