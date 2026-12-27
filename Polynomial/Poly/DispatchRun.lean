import Poly.DispatchChain

/-! # From single-stage answers to a completed history -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.Input Finset Gap.Ear Gap.Ear.Wiring
open scoped Classical
attribute [local instance 2500] SetLike.instFintype

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {o x : C.Piece} {s : List ℕ} {b : Bank}
    {f : Method} {a : Tick} {l : List ℕ}

noncomputable def job (d : Record) (C : Cover G) (o : C.Piece) : Job :=
  ((graphInput G,d),name d C o)

def Active (d : Record) (C : Cover G) (o : C.Piece) (s : List ℕ) :=
  s ⊆ pieces d ∧ name d C o ∉ s ∧ Prior C.exterior (partSet d C s) univ ∧
  Layer.Parents C.exterior (prescribed C.packing) (partSet d C s)

def Outcome (d : Record) (C : Cover G) (o : C.Piece) (s : List ℕ) (b : Bank)
    (ans : Answer) : Prop :=
  let p := task (job d C o) s
  let T := partSet d C s
  let K := partSet d C (parcel p)
  let U := partSet d C ans.1
  let old := book d C b
  let new := book d C (register p ans.2.2.2 b)
  ∃ B : Finset (Edge C.packing G),
    (∀ e, e ∈ B ↔ code e ∈ ans.2.1) ∧
    Sprout.Stage C.exterior K U B old new ∧
    Layer.Parents C.exterior (prescribed C.packing) (T \ U) ∧
    FixedStep C o T K U B old new (fun i => localRank ans (name d C i))

def Handles (f : Method) (d : Record) (C : Cover G) (o : C.Piece) :=
  ∀ (s : List ℕ) (b : Bank) (x : C.Piece), Active d C o s →
    name d C x ∈ s → name d C x = s.headD (name d C o) →
    let j := job d C o
    let p := task j s
    let z := ask d b (parcel p)
    Ready z d C o x s (engine z p) →
    Outcome d C o s b (f (z,p))

theorem handle (h : Trim.Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hf : Handles f d C o) (ha : Active d C o s) (hs : s ≠ []) (b : Bank) :
    let j := job d C o
    Outcome d C o s b (play f j (stamp j (s,b,[]))) := by
  have hm := head_witness (name d C o) (List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr hs))
  obtain ⟨x,hx⟩ := (mem_pieces h).mp (ha.1 hm)
  have hi : name d C x ∈ s := hx.symm ▸ hm
  refine hf s b x ha hi hx ?_
  let z := ask d b (parcel (task (job d C o) s))
  have ht := engine_spec (hint:=z) h hg hn ha.1 (x:=x) hi ha.2.1 ha.2.2.1 ha.2.2.2
  rw [hx] at ht
  exact ht

theorem rest_eq (d : Record) (C : Cover G) (s t : List ℕ) :
    partSet d C (off s t) = partSet d C s \ partSet d C t := by
  ext; simp only [partSet,in_decode,off_mem,mem_sdiff]

theorem empty_play (f : Method) (j : Job) (b bs : Bank) (l : List ℕ) :
    drive f j ([],b,bs) l = ([],b,bs) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change drive f j (advance f j ([],b,bs) i) l = _
    exact ih

theorem goes_down {s t : List ℕ} (hx : ∃ i, i ∈ s ∧ i ∈ t) :
    (off s t).length < s.length := by
  have hm : (off s t).Sublist s := List.filter_sublist
  apply lt_of_le_of_ne hm.length_le
  intro he
  obtain ⟨i,hi,hu⟩ := hx
  exact (off_mem.mp ((hm.eq_of_length he).symm ▸ hi : i ∈ off s t)).2 hu

theorem unfold_all (h : Trim.Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hf : Handles f d C o) (ha : Active d C o a.1) (hl : a.1.length ≤ l.length) :
    ∃ J bs, (drive f (job d C o) a l).2.2.reverse = a.2.2.reverse ++ bs ∧
      Chain f (job d C o) d C o (partSet d C a.1) (book d C a.2.1) J bs := by
  induction l generalizing a with
  | nil =>
    have he : partSet d C a.1 = ∅ := by
      have hm : a.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      ext; simp [partSet,hm]
    rw [he]
    exact ⟨∅,[],by simp [drive],Chain.nil⟩
  | cons i l ih =>
    obtain ⟨s,b,bs⟩ := a
    change Active d C o s at ha
    change s.length ≤ (i::l).length at hl
    by_cases he : s = []
    · subst s
      refine ⟨∅,[],by simp [empty_play],?_⟩
      have hh : partSet d C [] = ∅ := by ext; simp [partSet]
      change Chain f _ _ _ _ (partSet d C []) _ _ _
      rw [hh]
      exact Chain.nil
    let j := job d C o
    let k := stamp j (s,b,bs)
    let ans := play f j k
    let b' := register (task j s) ans.2.2.2 b
    let a' : Tick := (off s ans.1,b',k::bs)
    have hx : s.headD (name d C o) ∈ s :=
      head_witness _ (List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr he))
    obtain ⟨x,hy⟩ := (mem_pieces h).mp (ha.1 hx)
    have hp : Private (Separation.graph C.exterior) (partSet d C s)ᶜ
        (partSet d C (parcel (task j s))) := by
      have h' := (host_read h).private_component ha.1 (x:=x) (hy.symm ▸ hx)
      rw [hy] at h'
      exact h'
    have ho : Outcome d C o s b ans := handle h hg hn hf ha he b
    obtain ⟨B,hB,hS,hR,hF⟩ := ho
    have hsub := hS.sub.trans hp.sub_compl
    have h₁ : Active d C o a'.1 := by
      change Active d C o (off s ans.1)
      unfold Active
      rw [rest_eq]
      exact ⟨List.Subset.trans List.filter_sublist.subset ha.1,
        fun hh => ha.2.1 (off_mem.mp hh).1,
        Sprout.advance ha.2.2.1 hp hS (subset_univ _),hR⟩
    have h₂ : a'.1.length ≤ l.length := by
      obtain ⟨u,hu⟩ := hS.progress
      have hd := goes_down (s:=s) (t:=ans.1) ⟨_,in_decode.mp (hsub hu),in_decode.mp hu⟩
      exact Nat.le_of_lt_succ (hd.trans_le hl)
    obtain ⟨J,t,heq,hT⟩ := ih h₁ h₂
    have he' : advance f j (s,b,bs) i = a' := by
      unfold advance
      rw [ite_eq_right (by simpa)]
    refine ⟨B ∪ J,k::t,?_,?_⟩
    · change (drive f j (advance f j (s,b,bs) i) l).2.2.reverse = bs.reverse ++ k::t
      rw [he',heq]
      simp [a']
    change Chain f j d C o (partSet d C (off s ans.1)) (book d C b') J t at hT
    rw [rest_eq] at hT
    exact Chain.cons hp hS (k:=k) rfl rfl hB hF hT

end Poly.Layout.Dispatch
