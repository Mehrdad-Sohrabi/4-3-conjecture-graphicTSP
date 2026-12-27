import Poly.CutData
/-! # The number of labelled crossing edges -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
open Finset
variable {G : MGraph} {A T : Finset ℕ} {S : Ids} {k : ℕ}

def delta (G : MGraph) (A : Finset ℕ) :=
  Finset.univ.filter fun e : G.Edge => ¬ ((G.ends e).1 ∈ A ↔ (G.ends e).2 ∈ A)

@[simp] theorem boundary (e : G.Edge) :
    e ∈ delta G A ↔ ¬ ((G.ends e).1 ∈ A ↔ (G.ends e).2 ∈ A) := by simp [delta]

def Proper (G : MGraph) (A : Finset ℕ) :=
  A ⊆ G.verts.toFinset ∧ A.Nonempty ∧ ∃ v ∈ G.verts, v ∉ A

def Strong (G : MGraph) (k : ℕ) :=
  ∀ A, Proper G A → k ≤ (delta G A).card

structure Kernel (G : MGraph) : Prop where
  wf : G.WF
  cubic : G.IsCubic
  strong : Strong G 2
  order : 2 ≤ G.card

theorem from_bridgeless (hc : G.IsBridgeless) : Strong G 2 := by
  rintro A ⟨hsub,⟨x,hx⟩,y,hy,hy'⟩
  have hx' := List.mem_toFinset.mp (hsub hx)
  have hh (P : G.Edge → Prop) (h : G.ConnectedBy P)
      (hp : ∀ e, P e → e ∉ delta G A) : False := by
    have he (e : G.Edge) (he : P e) :
        (G.ends e).1 ∈ A ↔ (G.ends e).2 ∈ A := not_not.mp (mt (boundary _).mpr (hp e he))
    exact hy' ((MGraph.Linked.iff_of_forall (P:=fun i => i ∈ A) he (h x hx' y hy)).mp hx)
  by_contra! hn
  by_cases he : delta G A = ∅
  · exact hh _ hc.1 (by simp [he])
  have hp := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he)
  obtain ⟨e,h⟩ := Finset.card_eq_one.mp (show (delta G A).card = 1 by omega)
  exact hh _ (hc.2 e) (by simp [h])

theorem delta_singleton (h : G.WF) (v : ℕ) : (delta G {v}).card = G.deg v := by
  unfold MGraph.deg
  congr 1
  ext e
  have := h.fst_ne_snd e
  simp [MGraph.Incident]
  grind

theorem Strong.connected (h : Strong G k) (hw : G.WF)
    {P : G.Edge → Prop} {B : Finset G.Edge} (hb : B.card < k)
    (hp : ∀ e, e ∉ B → P e) : G.ConnectedBy P := by
  classical
  intro x hx y hy
  by_contra hn
  let A := G.verts.toFinset.filter (G.Linked P x)
  have ha : Proper G A := by
    refine ⟨filter_subset _ _,⟨x,mem_filter.mpr ⟨List.mem_toFinset.mpr hx,
      MGraph.Linked.refl _ _⟩⟩,y,hy,?_⟩
    exact fun h => hn (mem_filter.mp h).2
  have hs : delta G A ⊆ B := by
    intro e he
    by_contra hne
    have hh := MGraph.linked_ends (G:=G) (hp e hne)
    apply (boundary _).mp he
    simp only [A,mem_filter,List.mem_toFinset,hw.fst_mem,hw.snd_mem,true_and]
    exact ⟨fun h => h.trans hh,fun h => h.trans hh.symm⟩
  exact Nat.not_lt_of_le ((h _ ha).trans (card_le_card hs)) hb

theorem Kernel.bridgeless (h : Kernel G) : G.IsBridgeless := by
  exact ⟨h.strong.connected h.wf (B:=∅) (by simp) (by simp),
    fun e => h.strong.connected h.wf (B:={e}) (by simp) (by simp)⟩

theorem cuts_iff (S : Ids) (e : G.Edge) :
    e.val ∈ cuts G S ↔ e ∈ delta G S.toFinset := by
  have he : G.endsN e.val = G.ends e := by simp [MGraph.endsN,List.getD,MGraph.ends]
  simp only [cuts,List.mem_filter,ids,List.mem_range,e.isLt,true_and,cross,he,boundary,
    List.mem_toFinset]
  by_cases h : (G.ends e).1 ∈ S <;> by_cases h' : (G.ends e).2 ∈ S <;> simp [h,h']

theorem cuts_size (G : MGraph) (S : Ids) :
    (cuts G S).length = (delta G S.toFinset).card := by
  have he : (cuts G S).toFinset = (delta G S.toFinset).image Fin.val := by
    ext i
    rw [List.mem_toFinset,mem_image]
    constructor
    · intro hi
      have h := List.mem_range.mp (List.mem_filter.mp hi).1
      exact ⟨⟨i,h⟩,(cuts_iff S ⟨i,h⟩).mp hi,rfl⟩
    rintro ⟨e,he,rfl⟩
    exact (cuts_iff S e).mpr he
  rw [← List.toFinset_card_of_nodup (show (cuts G S).Nodup from List.nodup_range.filter _),
    he,card_image_of_injective _ Fin.val_injective]

end Poly.Cut
