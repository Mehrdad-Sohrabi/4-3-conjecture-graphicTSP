import Gap.EarGuardPaint

/-! # A prescribed child site is effective unless it is a parent site -/
noncomputable section
namespace Gap.Ear.Layer.Guarded
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} {P : Plan L K D side A F r} {R : Rims L} {H : Finset E} {q : V} {p : Fin (R q).n}
  [Fintype W] [Fintype J] {Y : Frame P W J} {b : Prop} {k v : Twig P}
  {Z : Rail L F} (M : Guarded Z R Y)
include M

lemma duty {n : ℕ} (h : P.T.Site M.t k (some n) v) :
    P.T.Duties M.t P.dummy k (.site (some n)) := by
  have hr : P.dummy ≠ P.T.root := fun h => P.apart (congrArg Subtype.val h)
  have hd : P.dummy ∉ P.T.shore M.t k (.site (some n)) := by
    intro hh
    have hg := (Tree.in_subtree hh).parent (Tree.below_site hh)
    have hp : P.T.parent P.dummy = P.T.root := Subtype.ext P.parent
    rw [hp] at hg
    obtain rfl := hg.at_root
    obtain ⟨a,ha,hpa,hs,hb⟩ := hh
    have he := Tree.same_child hr hp ha hpa (P.T.refl _) hb
    rw [← he,M.dummy] at hs
    contradiction
  refine ⟨⟨⟨_,h⟩,?_⟩,hd⟩
  by_cases he : k = P.T.root
  · exact ⟨_,he.symm ▸ hr,hd⟩
  exact ⟨P.T.root,Ne.symm he,fun h => he (Tree.in_subtree h).at_root⟩

variable [Fintype V]

omit [Fintype V] in
lemma twig (C : Canvas Y R H k q p b) (h : P.T.Site M.t k (some p.val) v) :
    shade D R H q p b v.val → Effective H (R q) p := by
  have hn : v.val ≠ P.u := fun he => by
    have hv : v = P.dummy := Subtype.ext he
    exact (show (none : Option ℕ) ≠ some p.val from by simp) (M.dummy.symm.trans
      ((congrArg M.t hv.symm).trans h.2.2))
  obtain ⟨i,ha,hb⟩ := Y.branch v (fun he => h.apart (Subtype.ext he)) hn
  have h₁ : Y.head i.val = k.val := hb.trans (congrArg Subtype.val h.2.1)
  have h₂ := M.site v i ha hb
  rw [h₁,C.vertex] at h₂
  have hh : (R q).port (Y.edge i) = p := Fin.ext (Option.some.inj (h₂.symm.trans h.2.2))
  have hj := Y.joins_edge i
  rw [C.exact i h₁] at hj
  rw [← ha,Y.start_node]
  intro h
  rw [← hh]
  exact Shown.effective (C.sub (Y.edge_mem i)) hj.symm (by rw [hh]; exact h)

omit [Fintype V] in
lemma other (C : Canvas Y R H k q p b) (h : v ≠ k) (hp : P.T.parent v = k)
    (hs : M.t v ≠ some p.val) : shade D R H q p b v.val := by
  by_cases hd : v = P.dummy
  · have hb : k = P.T.root := hp.symm.trans ((congrArg P.T.parent hd).trans (Subtype.ext P.parent))
    exact C.dummy _ (.inr hd) h (.inl hb)
  have hr : v ≠ P.T.root := by intro he;rw [he,P.T.fixed] at hp;exact h (he.trans hp)
  obtain ⟨i,ha,hb⟩ := Y.branch v (fun he => hr (Subtype.ext he)) (fun he => hd (Subtype.ext he))
  have he : Y.head i.val = k.val := hb.trans (congrArg Subtype.val hp)
  have hh := M.site v i ha hb
  rw [he,C.vertex] at hh
  have hne : (R q).port (Y.edge i) ≠ p := fun h => hs (hh.trans (by rw [h]))
  have hj := Y.joins_edge i
  rw [C.exact i he] at hj
  rw [← ha,Y.start_node]
  exact Shown.of_edge (C.sub (Y.edge_mem i)) hj.symm hne

def ExitAt (Y : Frame P W J) (R : Rims L) (q : V) (p : Fin (R q).n) :=
  ∃ i, Y.start i = q ∧ (R q).port (Y.edge i) = p

omit [Fintype V] in
lemma receipt (C : Canvas Y R H k q p b) (hr : r ∉ D)
    (h : P.T.Site M.t k (some p.val) v) :
    ExitAt Y R q p ∨ Effective H (R q) p := by
  obtain ⟨w,hw,z,hz,hh⟩ := M.guard _ _ (M.duty h)
  by_cases ho : ExitAt Y R q p
  · exact .inl ho
  right
  apply M.twig C hw
  apply (hh _ (C.stable hr)).mpr
  rcases hz with ⟨hn,rfl⟩|⟨hz,hp,hs⟩
  · by_cases hd : k = P.dummy
    · have he : P.T.parent k = P.T.root := (congrArg P.T.parent hd).trans (Subtype.ext P.parent)
      exact C.dummy _ (.inl he) (fun h => hn (h.symm.trans he)) (.inr hd)
    obtain ⟨e,ha,hb⟩ := Y.branch k (fun he => hn (Subtype.ext he)) (fun he => hd (Subtype.ext he))
    have hs : Y.start e = q := by
      have hh : fold r (Y.tail e.val) = q := (congrArg (fold r) ha).trans C.vertex
      rw [Y.start_node] at hh
      exact hh
    have hj := Y.joins_edge e
    rw [hs] at hj
    have he : Y.stop e ≠ q := by
      intro hh
      have := Y.loopless (Y.edge e)
      unfold Ends.joins at hj
      grind
    change shade D R H q p b (P.B.parent k.val)
    rw [← hb,C.target _ he]
    exact Shown.of_edge (C.sub (Y.edge_mem e)) hj (fun h => ho ⟨e,hs,h⟩)
  exact M.other C hz hp hs

end Gap.Ear.Layer.Guarded
