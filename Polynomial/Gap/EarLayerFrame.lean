import Gap.EarMultiPair

/-! # The selected augmented network in a split block -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop}

abbrev Model (P : Plan L K D side A F r) (W J : Type) [Fintype W] [Fintype J] :=
  P.B.Augmented (need A) (graph (pair L K D side)) W J

namespace Plan
variable (P : Plan L K D side A F r)

lemma apart : P.u ≠ P.B.root := by
  rcases P.copies with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> simp [leftRoot,rightRoot]

lemma node_ne (i : ↥D) : node i ≠ P.B.root ∧ node i ≠ P.u := by
  rcases P.copies with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> simp [leftRoot,rightRoot,node]

lemma kept_copy : P.B.Kept (need A) P.u := by
  obtain ⟨z,hz,h⟩ := P.below
  exact .inr ⟨node z,⟨z,rfl,hz⟩,h⟩

lemma copy_child : (P.B.pruned (need A)).hasChild ⟨P.u,P.kept_copy⟩ := by
  by_contra h
  obtain ⟨i,he,_⟩ := P.B.kept_leaf (need A) ⟨P.u,P.kept_copy⟩
    (fun he => P.apart (congrArg Subtype.val he)) h
  exact (P.node_ne i).2 he.symm

lemma real {w : Pt D} (h : w ≠ P.B.root) (h' : w ≠ P.u) : ∃ i, w = node (D:=D) i := by
  rcases w with (_|_|i)
  · rcases P.copies with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact (h' hb.symm).elim
    exact (h ha.symm).elim
  · rcases P.copies with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact (h ha.symm).elim
    exact (h' hb.symm).elim
  exact ⟨i,rfl⟩

end Plan

structure Frame (P : Plan L K D side A F r) (W J : Type) [Fintype W] [Fintype J] where
  loopless : ∀ e, L.a e ≠ L.b e
  M : Model P W J
  bypass : (P.B.pruned (need A)).Bypass Subtype.val (M.p ∘ M.a) (M.p ∘ M.b)
  top : ∀ e, M.p (M.a e) = P.u → M.p (M.b e) = P.B.root
  label : J → Option (Live L K D)
  joins : ∀ e, (pair L K D side).joins (label e) (M.p (M.a e)) (M.p (M.b e))

theorem select [Fintype V] (hd : Block L K D f) (hk : Cohesive (graph L) K) (hl : ∀ e, L.a e ≠ L.b e)
    (hs : Request L K side) (P : Plan L K D side A F r) :
    ∃ (W J : Type) (_ : Fintype W) (_ : Fintype J), Nonempty (Frame P W J) := by
  have hc := split_preserves (hd.nonseparable hk hl hs) (hd.proper hs)
  obtain ⟨z,_,_⟩ := P.below
  have : Nonempty ↥D := ⟨z⟩
  have hn : 3 ≤ Fintype.card (Pt D) := by
    unfold Pt
    rw [Fintype.card_option,Fintype.card_option]
    have : 0 < Fintype.card ↥D := Fintype.card_pos
    omega
  have : Nontrivial (P.B.KeptV (need A)) :=
    ⟨⟨⟨P.u,P.kept_copy⟩,⟨P.B.root,.inl rfl⟩,fun h => P.apart (congrArg Subtype.val h)⟩⟩
  obtain ⟨W,J,instW,instJ,M,hb,ht⟩ :=
    P.B.construct_pair (need A) _ (fun x _ => x) ⟨P.u,P.kept_copy⟩ P.parent
      P.copy_child hc.1.noCut hn (fun i _ => P.adj i)
  choose label hj using (fun e => (M.physical e).2)
  exact ⟨_,_,instW,instJ,⟨⟨hl,M,hb,ht,label,hj⟩⟩⟩

namespace Frame
variable [Fintype W] [Fintype J] {P : Plan L K D side A F r} (Y : Frame P W J)

abbrev tail (e : J) := Y.M.p (Y.M.a e)
abbrev head (e : J) := Y.M.p (Y.M.b e)

lemma injective : Function.Injective Y.label := by
  intro e d he
  have h₁ := Y.joins e
  have h₂ := Y.joins d
  rw [he] at h₁
  have hh : (Y.tail e = Y.tail d ∧ Y.head e = Y.head d) ∨
      (Y.tail e = Y.head d ∧ Y.head e = Y.tail d) := by
    unfold Ends.joins at h₁ h₂
    unfold tail head
    grind
  rcases hh with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Y.M.distinct _ _ (Y.M.injective ha) (Y.M.injective hb)
  have h := Y.M.ordered e
  rw [Y.M.injective ha,Y.M.injective hb] at h
  exact (h.not_gt (Y.M.ordered d)).elim

lemma dummy (e : J) : Y.label e = none ↔ Y.tail e = P.u := by
  have h := Y.joins e
  have hn := Y.M.tail_ne e
  constructor
  · intro he
    rw [he] at h
    change (leftRoot D = Y.tail e ∧ rightRoot D = Y.head e) ∨
      (leftRoot D = Y.head e ∧ rightRoot D = Y.tail e) at h
    have hh := P.copies
    change Y.tail e ≠ P.B.root at hn
    grind
  intro h₁
  have h₂ : Y.head e = P.B.root := Y.top e h₁
  cases he : Y.label e with
  | none => rfl
  | some d =>
    rw [he] at h
    have hh : (Y.tail e).getD none = (Y.head e).getD none := by
      rw [h₁,h₂]
      rcases P.copies with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [hb,ha] <;> rfl
    have hl := core_loopless (K:=K) (D:=D) Y.loopless d
    exfalso
    apply hl
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have h := (congrArg (fun x : Pt D => x.getD none) h₁).trans
        (hh.trans (congrArg (fun x : Pt D => x.getD none) h₂).symm)
      simpa only [pair,split,project_move] using h
    have h := (congrArg (fun x : Pt D => x.getD none) h₁).trans
      (hh.symm.trans (congrArg (fun x : Pt D => x.getD none) h₂).symm)
    simpa only [pair,split,project_move] using h

end Frame
end Gap.Ear.Layer
