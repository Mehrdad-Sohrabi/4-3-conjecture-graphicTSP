import Poly.MarkRep
import Poly.MarkTrace

/-! # Exact directed representation of each added arm

The order obtained by the structural ear lemma is not part of the
machine. Every serial order of the path induces exactly the same table.
-/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

variable {W J : Type} [Fintype W] [Fintype J] {P : Dispatch.PlanFor hint d C o r q.1}
  {Y : Ear.Layer.Frame P W J} {e : Edge C.packing G}

open Gap.Ear.Sprout
variable {K D U A : Finset C.Piece} {F B : Finset (Edge C.packing G)}
    {g k : C.Piece → ℕ} {l m : Table} {y : C.Piece}


noncomputable section

structure Trail (d : Record) (C : Cover G) (K D U : Finset C.Piece) (i x : C.Piece)
    (A : Finset C.Piece) (B : Finset (Edge C.packing G)) (l : Table) : Prop where
  path : Path C.exterior K D U i x A B
  read : ∀ g, Serial C.exterior A B g → Represents d C B g l

lemma Trail.attach (T : Trail d C K D U i y A B l)
    (hn : x ∉ A) (ht : ¬ End K U i x) (hj : C.exterior.joins e x y)
    (hm : ∀ z, z ∈ m ↔ z = record d C e x y ∨ z ∈ l)
    (hs : Serial C.exterior (insert x A) (insert e B) g) :
    Represents d C (insert e B) g m := by
  have no (u) (hu : u ∈ B) : ¬Leads C.exterior g u x := by
    obtain ⟨ha,hb⟩ := T.path.avoid hn ht u hu
    rintro ⟨v,hj',_⟩
    unfold Ends.joins at hj'
    tauto
  have he : Leads C.exterior g e x := by
    obtain ⟨u,⟨hu,hle⟩,_⟩ := hs.exits x (mem_insert_self _ _)
    obtain rfl := (mem_insert.mp hu).resolve_right (fun h => no u h hle)
    exact hle
  refine Represents.insert (T.read g ?_) hj he hm
  constructor
  · intro u hu
    obtain ⟨v,hv,hle⟩ := hs.bound u (mem_insert_of_mem hu)
    exact ⟨v,(mem_insert.mp hv).resolve_left (fun h => no u hu (h ▸ hle)),hle⟩
  intro v hv
  obtain ⟨u,⟨hu,hle⟩,huniq⟩ := hs.exits v (mem_insert_of_mem hv)
  have hne : u ≠ e := by
    rintro rfl
    exact hn (hle.unique he ▸ hv)
  exact ⟨u,⟨(mem_insert.mp hu).resolve_left hne,hle⟩,fun z hz =>
    huniq z ⟨mem_insert_of_mem hz.1,hz.2⟩⟩

lemma Trail.done (he : End K U i x) (hm : ∀ z, z ∉ l) : Trail d C K D U i x ∅ ∅ l :=
  ⟨.done he,fun _ _ z => by simp [hm z]⟩

lemma Trail.cons (T : Trail d C K D U i y A B l) (hD : D ⊆ K)
    (hx : x ∈ D) (hu : x ∉ U) (hn : x ∉ A) (hj : C.exterior.joins e x y)
    (hm : ∀ z, z ∈ m ↔ z = record d C e x y ∨ z ∈ l) :
    Trail d C K D U i x (insert x A) (insert e B) m :=
  ⟨by convert Path.cons hx hu hn hj T.path using 1; ext; simp,fun _ => T.attach hn (by simp [End,hu,hD hx]) hj hm⟩

set_option maxHeartbeats 1000000 in
theorem build_trail (h : Recorded d C) (hf : Dispatch.Framed hint d C o j s q.1)
    (he : q.2.1 = name d C r) (hi : i ∈ partSet d C q.1.2.1)
    (hu : ∀ v, name d C v ∈ starts l ↔ v ∈ U)
    (hx : x ∈ partSet d C q.1.2.1 ∨ x ∉ partSet d C q.1.1) (hn : x ≠ i) :
    ∃ A B, Trail d C (partSet d C q.1.1) (partSet d C q.1.2.1) U i x A B
        (trace d q l (name d C i) (name d C x)) := by
  obtain ⟨f,hblock,_⟩ := hf.center
  let K := partSet d C q.1.1
  let D := partSet d C q.1.2.1
  have hD : D ⊆ K := hblock.sub
  let len (v : C.Piece) := if v ∈ D then height q (name d C i) (name d C v) + 1 else 0
  have ready (v : C.Piece) : name d C v ∈ unused q l ↔ v ∈ D ∧ v ∉ U := by
    simp [unused,hu,D,partSet]
  suffices ∀ k : ℕ, ∀ a, (a ∈ D ∨ a ∉ K) → a ≠ i → len a ≤ k →
      ∃ A B, Trail d C K D U i a A B (trace d q l (name d C i) (name d C a)) ∧
        ∀ v ∈ A, len v ≤ len a by
    obtain ⟨A,B,T,_⟩ := this _ x hx hn le_rfl
    exact ⟨A,B,T⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a ha hn' hk
    by_cases hactive : name d C a ∈ unused q l
    · obtain ⟨ha',hau⟩ := (ready a).mp hactive
      obtain ⟨u,b,hj,heq,hy⟩ := onward_spec h hf he hi ha' hn'
      have hb : (b ∈ D ∨ b ∉ K) ∧ b ≠ i ∧ len b < len a := by
        rw [show len a = height q (name d C i) (name d C a) + 1 from ite_eq_left ha']
        rcases hy with hy|⟨hy,hne,hl⟩
        · have hnb : b ∉ D := fun h => hy (hD h)
          exact ⟨.inr hy,(ne_of_mem_of_not_mem hi hnb).symm,by simp [len,hnb]⟩
        exact ⟨.inl hy,hne,by rw [show len b = height q (name d C i) (name d C b) + 1 from ite_eq_left hy]; exact Nat.succ_lt_succ hl⟩
      obtain ⟨A,B,T,hT⟩ := ih (len b) (hb.2.2.trans_le hk) b hb.1 hb.2.1 le_rfl
      have hna : a ∉ A := fun hm => hb.2.2.not_ge (hT a hm)
      refine ⟨_,_,T.cons hD ha' hau hna hj ?_,?_⟩
      · intro z
        rw [trace_step hactive (name_bound h a) (congrArg (fun z : Link => z.2.2) heq)]
        rw [heq]
        rfl
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact le_rfl
      exact (hT _ hv).trans hb.2.2.le
    have hend : End K U i a := by
      rcases ha with ha|ha
      · exact .inl ⟨Classical.byContradiction fun hu => hactive ((ready _).mpr ⟨ha,hu⟩),hn'⟩
      exact .inr ha
    exact ⟨_,_,Trail.done hend (no_trace hactive),by simp⟩

end
end Poly.Layout.Mark
