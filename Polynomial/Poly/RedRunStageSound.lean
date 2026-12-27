import Poly.RedRunStageRead
open Poly.Weave

/-! # Correctness of the computed exits -/
namespace Poly.Layout.Mandate.Staged
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}

open Poly.Outer.Direct
variable {S R H : Finset (Fin n)} {P : Fin n → Finset E} {A B : E → Fin n}
    {M : SimpleGraph (Fin n)} {rank : Fin n → ℕ}

variable {w : List ℕ} {q : Bool} {z : Quadruple}
variable (D : Tape a b G)
variable {c : ℕ}

include D in
omit [DecidableEq E] [Fintype E] in
theorem direct (f : Fin n → ℕ)
    (hi : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → f v ≠ f u) :
    ∃ A B, Flip a b A B S ∧ ∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e) := by
  let rev (e : E) := a e ∈ S ∧ b e ∈ S ∧ f (a e) < f (b e)
  let A (e : E) := if rev e then b e else a e
  let B (e : E) := if rev e then a e else b e
  have hf : Flip a b A B S := by
    intro e
    unfold A B rev
    split_ifs <;> grind
  refine ⟨A,B,hf,?_⟩
  intro e he hh
  have hn := hf e
  have hu := hi (a e) (by grind) (b e) (by grind) (D.ne e)
  unfold A B rev
  split_ifs <;> grind

theorem usable_iff (h : Fits a b S rank s w) :
    usable (instanceFor G s w q) z ↔
      (∀ v ∈ S, exitsAt (instanceFor G s w q) z v.val ≠ []) ∧
      (∀ v ∈ S, ∀ u ∈ S, v ≠ u → weight G s z v.val ≠ weight G s z u.val) := by
  simp only [usable,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · intro hh
    refine ⟨fun i hi => (hh _ (h.names.mem.mpr hi)).1,fun i hi j hj he => ?_⟩
    exact ((hh _ (h.names.mem.mpr hi)).2 _ (h.names.mem.mpr hj)).resolve_left
      (Fin.val_injective.ne he)
  rintro ⟨ho,hi⟩ i hm
  obtain ⟨i,hm₁,rfl⟩ := (h.names _).mp hm
  refine ⟨ho i hm₁,?_⟩
  intro j hj
  obtain ⟨j,hj₁,rfl⟩ := (h.names _).mp hj
  exact or_iff_not_imp_left.mpr fun hh => hi _ hm₁ _ hj₁ (mt (congrArg Fin.val) hh)

theorem selected (h : Fits a b S rank s w)
    (hh : ∀ e, M.Adj (a e) (b e)) (hs : S.Nonempty)
    (hz : z ∈ offers (instanceFor G s w false) c)
    (hp : ∀ v ∈ S, D.Lists (choose G v.val (exitsAt (instanceFor G s w false) z v.val)) (P v)) :
    Certified M a b S rank false (2 * ((2 * s.length + c : ℕ) : ℝ)) P := by
  have hu := (List.mem_filter.mp hz).2
  rw [Bool.and_eq_true] at hu
  obtain ⟨hu,hc⟩ := hu
  obtain ⟨ht,hi⟩ := (usable_iff h).mp hu
  let f := fun v : Fin n => weight G s z v.val
  obtain ⟨A,B,hf,hd⟩ := direct D f hi
  have hb (v) (hv : v ∈ S) : Best a b v (exits A v) (P v) :=
    D.selected (exits_read D h hf hd hv) (hp v hv)
  constructor
  · intro v hv hne
    obtain ⟨h₂,hsub,hb⟩ := (hb v hv).sound hne
    exact ⟨h₂,hsub.trans (Tape.inc_sub hf v),hb⟩
  obtain ⟨t,ht'⟩ := hs
  refine ⟨t,ht',?_⟩
  have he (i) (hi : i ∈ S) : exits A i ≠ ∅ :=
    mt (D.empty_iff (exits_read D (q:=false) h hf hd hi)).mpr (ht i hi)
  apply Rule.mono (fixed hh h.down hf f hd (fun i hi _ => he i hi) hb)
  have hu := of_decide_eq_true hc
  rw [total_eq D h hf hd hp] at hu
  gcongr

include D in
theorem bid (h : Fits a b S rank s w)
    (hz : z ∈ stages s) (hi : ∀ v ∈ S, ∀ u ∈ S,
      v ≠ u → weight G s z v.val ≠ weight G s z u.val)
    (hf : Flip a b A B S) (hd : ∀ e, A e ∈ S → B e ∈ S →
      weight G s z (B e).val < weight G s z (A e).val)
    (he : ∀ i ∈ S, exits A i ≠ ∅)
    (hp : ∀ P, (∀ v ∈ S, Best a b v (exits A v) (P v)) → bill S A P ≤ 2 * S.card + c) :
    z ∈ offers (instanceFor G s w false) c := by
  obtain ⟨P,hr,hb⟩ := available D (q:=false) h hf hd
  refine List.mem_filter.mpr ⟨hz,?_⟩
  rw [Bool.and_eq_true]
  refine ⟨(usable_iff h).mpr ⟨fun i hi => ?_,hi⟩,decide_eq_true ?_⟩
  · exact mt (D.empty_iff (exits_read D (q:=false) h hf hd hi)).mp (he i hi)
  have hs : s.toFinset = S.image Fin.val := by ext i; rw [List.mem_toFinset,mem_image];exact h.names i
  change total (instanceFor G s w false) z ≤ 2 * s.length + c
  rw [total_eq D h hf hd hr,←List.toFinset_card_of_nodup h.unique,hs,
    card_image_of_injective _ Fin.val_injective]
  exact hp P hb

end Poly.Layout.Mandate.Staged
