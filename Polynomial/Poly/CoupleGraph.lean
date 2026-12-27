import Poly.CoupleGlue
import Poly.CoupleJoin

/-! # The cycle potential applied directly to labelled 2-factors

An outcome determines a type of selected internal edges. This may be a
subtype of fixed edge labels. Two boundary contacts are read in the same
label order on both sides. Their vertices need not be distinct.
-/

namespace Poly.Coupling

structure Side (α V : Type) (E : α → Type) where
  edges : ∀ a, Multi V (E a)
  first : α → V
  second : α → V

namespace Side
variable {α β V W : Type} {E : α → Type} {F : β → Type}
    (x : Side α V E) (y : Side β W F)

def close (a : α) := (x.edges a).add (x.first a) (x.second a)
def cap (a : α) := (x.edges a).hub (x.first a) (x.second a)
def separate (z : α × β) := (x.edges z.1).union (y.edges z.2)
def join (z : α × β) := (x.edges z.1).glue (y.edges z.2)
  (x.first z.1) (x.second z.1) (y.first z.2) (y.second z.2)

noncomputable def virtualCount (state : α → Bool) (a : α) :=
  if state a then (x.close a).count else (x.edges a).count

noncomputable def splicedCount (state : α → Bool) (z : α × β) :=
  if state z.1 then (x.join y z).count else (x.separate y z).count

noncomputable def hubCount (a : α) := (x.cap a).count
noncomputable def joinedCount (z : α × β) := (x.join y z).count

variable [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
    [∀ a, Fintype (E a)] [∀ b, Fintype (F b)]

def Complete (state : α → Bool) (a : α) :=
  if state a then (x.close a).Factor else (x.edges a).Factor

def Assembled (state : α → Bool) (z : α × β) :=
  if state z.1 then (x.join y z).Factor else (x.separate y z).Factor

theorem splice_two {left : α → Bool} {right : β → Bool} (z : α × β)
    (he : left z.1 = right z.2) (hx : x.Complete left z.1) (hy : y.Complete right z.2) :
    x.Assembled y left z ∧
    x.splicedCount y left z + (if left z.1 then 1 else 0) =
      x.virtualCount left z.1 + y.virtualCount right z.2 := by
  unfold Complete at hx hy
  unfold Assembled splicedCount virtualCount
  cases h : left z.1 with
  | false =>
    simp only [← he,h,Bool.false_eq_true,ite_false,add_zero] at hx hy ⊢
    exact Multi.two_inactive hx hy
  | true =>
    simp only [← he,h,ite_true] at hx hy ⊢
    exact Multi.two_active hx hy

theorem splice_three (z : α × β) (hx : (x.cap z.1).Factor) (hy : (y.cap z.2).Factor) :
    (x.join y z).Factor ∧
    x.joinedCount y z + 1 = x.hubCount z.1 + y.hubCount z.2 :=
  Multi.three_active hx hy

variable {p : Law α} {q : Law β} {left : α → Bool} {right : β → Bool}

/-- Preserve the explicit physical 2-factor invariant and add the
potentials when splitting at a two-edge cut. -/
theorem couple_two (hp : Valid p) (hq : Valid q)
    (hl : p.prob left true = 2/3) (hr : q.prob right true = 2/3)
    (hx : ∀ a, fromRows p.cells a → x.Complete left a)
    (hy : ∀ b, fromRows q.cells b → y.Complete right b) :
    Certificate left right p q ∧
    (∀ z ∈ (couple left right p q).cells, x.Assembled y left z.value) ∧
    potential (Fintype.card (V ⊕ W)) (couple left right p q) (x.splicedCount y left) =
      potential (Fintype.card V) p (x.virtualCount left) +
      potential (Fintype.card W) q (y.virtualCount right) := by
  have h := two_cut_law hp hq (hl.trans hr.symm)
  let out := couple left right p q
  have step (z) (hz : z ∈ out.cells) :=
    x.splice_two y z.value (h.compatible z hz).2.2
      (hx _ (h.compatible z hz).1) (hy _ (h.compatible z hz).2.1)
  refine ⟨h,fun z hz => (step z hz).1,?_⟩
  have hm : out.mean (fun z => (x.splicedCount y left z : ℚ)) + p.prob left true =
      p.mean (fun a => (x.virtualCount left a : ℚ)) +
      q.mean (fun b => (y.virtualCount right b : ℚ)) := by
    rw [Law.prob_mean,← h.mean_fst,← h.mean_fst (fun a => (x.virtualCount left a : ℚ)),
      ← h.mean_snd]
    unfold out
    rw [← Law.mean_add,← Law.mean_add]
    refine Law.mean_congr _ fun z hz => ?_
    have he := (step z hz).2
    split <;> rename_i hh <;> simp only [hh,ite_true,add_zero] at he ⊢ <;> exact_mod_cast he
  rw [hl] at hm
  unfold out at hm
  unfold potential
  rw [Fintype.card_sum,Nat.cast_add]
  linarith

/-- At a virtual hub the actual law on the three individual spokes
determines agreement on the pair, so a common state is automatic. -/
theorem couple_three {left : α → Fin 3} {right : β → Fin 3}
    (hp : Valid p) (hq : Valid q)
    (hl : ∀ i, p.prob (spoke left i) true = 2/3)
    (hr : ∀ i, q.prob (spoke right i) true = 2/3)
    (hx : ∀ a, fromRows p.cells a → (x.cap a).Factor)
    (hy : ∀ b, fromRows q.cells b → (y.cap b).Factor) :
    Certificate left right p q ∧
    (∀ z ∈ (couple left right p q).cells, (x.join y z.value).Factor) ∧
    potential (Fintype.card (V ⊕ W)) (couple left right p q) (x.joinedCount y) =
      potential (Fintype.card (Option V)) p x.hubCount +
      potential (Fintype.card (Option W)) q y.hubCount := by
  have h := three_cut_law hp hq hl hr
  let out := couple left right p q
  have step (z) (hz : z ∈ out.cells) :=
    x.splice_three y z.value (hx _ (h.compatible z hz).1) (hy _ (h.compatible z hz).2.1)
  refine ⟨h,fun z hz => (step z hz).1,?_⟩
  have hm : out.mean (fun z => (x.joinedCount y z : ℚ)) + 1 =
      p.mean (fun a => (x.hubCount a : ℚ)) + q.mean (fun b => (y.hubCount b : ℚ)) := by
    rw [← h.valid.mean_const 1,← h.mean_fst,← h.mean_snd]
    unfold out
    rw [← Law.mean_add,← Law.mean_add]
    exact Law.mean_congr _ fun z hz => by exact_mod_cast (step z hz).2
  unfold out at hm
  unfold potential
  simp only [Fintype.card_sum,Fintype.card_option,Nat.cast_add,Nat.cast_one]
  linarith

end Side
end Poly.Coupling
