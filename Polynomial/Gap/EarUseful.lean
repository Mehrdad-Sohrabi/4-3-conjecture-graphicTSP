import Gap.EarLater

/-! # Every plain center with a later neighbor is paid -/
noncomputable section
namespace Gap.Ear
open Finset Links Labelled Contraction
open scoped Classical

lemma Course.apex {V E : Type} [DecidableEq V] {L : Ends V E} {K D : Finset V}
    {s : E → Bool} {q : ↥D} (C : Course L K D s q) {x : V} (_hx : x ∈ C.used)
    (hne : x ≠ q.val) : C.height x < C.height q.val := by
  unfold height level
  rw [view_mem q.property]
  have hn : some (view D x) ≠ some (some q) := mt (fun h => view_some.mp (Option.some.inj h)) hne
  change rank (some (some q)) C.p C.r (some (view D x)) <
    rank (some (some q)) C.p C.r (some (some q))
  simp only [rank,remaining,ite_true,ite_eq_right hn]
  omega

namespace Wiring

variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (X : Wiring M G) {D K T : Finset (Member M)} {q : ↥D} {s : Edge M G → Bool}
  {R : Rims (Ear.host M G)} {new : Requests (Member M) (Edge M G)}
  {J : Finset (Edge M G)} {x : Member M}

def Peak (x : Member M) :=
  ∀ y, (Separation.graph (Ear.host M G)).Adj y x → X.rank y < X.rank x

def Protected (T : Finset (Member M)) :=
  ∀ x ∈ T, Contraction.Plain x → (X.outs x).card ≤ 1 ∨ X.Through x ∨ X.Peak x

omit [DecidableEq V] in
lemma Peak.no_incoming (h : X.Peak x) : X.OnlyOut x := by
  intro e he
  cases e with
  | inl d => exact mem_fiber.mpr ((internal.mp d.property.1).2.trans (mem_fiber.mp he))
  | inr d =>
    have hd : part M (X.stop d) = x := mem_fiber.mp he
    have he' := X.directed d
    have hh := X.unequal d
    have hl := X.lower d
    unfold level at hl
    rw [hd] at he' hh hl
    exact (hl.not_gt (h _ ⟨hh,_,he'⟩)).elim

lemma guarded (C : Course (Ear.host M G) K D s q)
    (hg : TwoConnected G) (hpl : Contraction.Plain q.val)
    (hk : Private (Separation.graph (Ear.host M G)) Tᶜ K)
    (hp : Prior (Ear.host M G) T X.labels)
    (hs : C.labels ⊆ X.labels) (hw : Watching (Ear.host M G) q.val K new)
    (ht : Timed R X.labels X.rank (T \ C.used) new J) (hj : J ⊆ X.labels)
    (hd : ∀ i, X.rank (C.head i) < X.rank (C.tail i))
    (hb : ∀ i ∈ C.used, ∀ j ∉ T, X.rank j < X.rank i)
    (ha : ∀ i ∈ C.used, i ≠ q.val → X.rank i < X.rank q.val) :
    X.Through q.val ∨ X.Peak q.val := by
  by_cases hx : ∃ x ∈ T \ C.used, (Separation.graph (Ear.host M G)).Adj x q.val
  · left
    have hn : Noncut (Separation.graph (Ear.host M G)) q.val := by
      intro S hs hne he
      obtain ⟨a,ha,b,hb,hne,h⟩ := Contraction.noncut hg hpl S hs hne he
      exact ⟨_,ha,_,hb,hne,host_adj h⟩
    obtain ⟨e,he,i,hi,hei,hc⟩ := C.later hk hp hs hw hn ht.trace hj hx
    obtain ⟨l,hl⟩ := C.net.occurs.1
    have htail := (C.central l).mpr (.inl hl)
    have hin := X.external (hj he) hei (ht.above i hi _ (by simp [C.center]))
    have hout := X.external (hs (C.edge_mem l)) (C.joins l) (hd l)
    refine ⟨⟨_,hs (C.edge_mem l)⟩,⟨_,hj he⟩,hout.1.trans htail,hin.2,?_⟩
    rw [hout.2,hin.1]
    intro S hS
    exact (hc (· ∈ S) (fun d hd => hS ⟨d,hd⟩) l).symm
  right
  intro y hy
  by_cases h : y ∈ T
  · exact ha _ (by_contra fun hn => hx ⟨y,mem_sdiff.mpr ⟨h,hn⟩,hy⟩) hy.1
  exact hb _ C.center _ h

end Wiring
end Gap.Ear
