import Gap.EarGuardFrame

/-! # Color the outside component of an incidence at another site -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Slots
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {F : SimpleGraph V} {K D : Finset V} {f : V → V} {r : V} {side : E → Bool}
  {A : V → Prop} {P : Plan L K D side A F r} {R : Rims L} {H : Finset E} {q : V} {p : Fin (R q).n}

def Shown (R : Rims L) (H : Finset E) (q : V) (p : Fin (R q).n) (x : V) : Prop :=
  ∃ e ∈ H, ∃ y, L.joins e q y ∧ (R q).port e ≠ p ∧
    ∀ c : V → Prop, (∀ i ∈ H, L.a i ≠ q → L.b i ≠ q → Same L c i) → (c x ↔ c y)

omit [DecidableEq V] in
lemma Shown.move {x y : V}
    (h : ∀ c : V → Prop, (∀ i ∈ H, L.a i ≠ q → L.b i ≠ q → Same L c i) → (c x ↔ c y)) :
    Shown R H q p x ↔ Shown R H q p y := by
  unfold Shown
  exact ⟨fun ⟨e,he,u,hu,hp,ht⟩ => ⟨e,he,u,hu,hp,fun c hc => (h c hc).symm.trans (ht c hc)⟩,
    fun ⟨e,he,u,hu,hp,ht⟩ => ⟨e,he,u,hu,hp,fun c hc => (h c hc).trans (ht c hc)⟩⟩

omit [DecidableEq V] in
lemma Shown.of_edge {x : V} {e : E} (he : e ∈ H) (hj : L.joins e q x)
    (hn : (R q).port e ≠ p) : Shown R H q p x :=
  ⟨e,he,x,hj,hn,fun _ _ => Iff.rfl⟩

omit [DecidableEq V] in
lemma Shown.effective {x : V} {e : E} (he : e ∈ H) (hj : L.joins e q x)
    (h : Shown R H q ((R q).port e) x) : Effective H (R q) ((R q).port e) := by
  obtain ⟨d,hd,y,hy,hne,hy'⟩ := h
  exact (effective_pair _ he hd hj hy hne.symm hy').1

def shade (D : Finset V) (R : Rims L) (H : Finset E) (q : V) (p : Fin (R q).n) (b : Prop)
    (w : Pt D) := match w.getD none with
  | none => b
  | some i => Shown R H q p i.val

variable [Fintype W] [Fintype J] {Y : Frame P W J} {b : Prop} {k : Twig P}

structure Canvas (Y : Frame P W J) (R : Rims L) (H : Finset E) (k : Twig P) (q : V)
    (p : Fin (R q).n) (b : Prop) : Prop where
  sub : Y.labels ⊆ H
  vertex : fold r k.val = q
  exact : ∀ i : Y.Index, Y.head i.val = k.val → Y.stop i = q
  away : ∀ i : Y.Index, Y.head i.val ≠ k.val → Y.stop i = q →
    (R q).port (Y.edge i) ≠ p ∧ shade D R H q p b (Y.head i.val)
  target : ∀ i : Y.Index, Y.stop i ≠ q → (shade D R H q p b (Y.head i.val) ↔ Shown R H q p (Y.stop i))
  dummy : ∀ x : Twig P, x = P.T.root ∨ x = P.dummy → x ≠ k →
    (k = P.T.root ∨ k = P.dummy) → shade D R H q p b x.val

namespace Canvas
variable (C : Canvas Y R H k q p b)
include C

lemma start (i : Y.Index) (hi : Y.tail i.val ≠ k.val) (hr : r ∉ D) : Y.start i ≠ q := by
  intro h
  have hw : fold r k.val = (⟨_,Y.start_mem i⟩ : ↥D).val := C.vertex.trans h.symm
  exact hi ((Y.start_node _).trans (eq_node hr hw).symm)

lemma stable (hr : r ∉ D) (j : J) (ha : Y.tail j ≠ k.val) (hb : Y.head j ≠ k.val) :
    shade D R H q p b (Y.tail j) ↔ shade D R H q p b (Y.head j) := by
  by_cases hj : Y.label j = none
  · have h₁ := (Y.dummy j).mp hj
    have h₂ : Y.head j = P.B.root := Y.top _ h₁
    rw [h₁,h₂]
    rcases P.copies with ⟨he,he'⟩|⟨he,he'⟩ <;> rw [he,he'] <;> rfl
  let i : Y.Index := ⟨j,hj⟩
  change shade D R H q p b (Y.tail i.val) ↔ shade D R H q p b (Y.head i.val)
  have h := Y.joins_edge i
  have h₁ := C.start i ha hr
  rw [Y.start_node]
  by_cases he : Y.stop i = q
  · obtain ⟨hne,hb'⟩ := C.away i hb he
    rw [he] at h
    exact iff_of_true (Shown.of_edge (C.sub (Y.edge_mem i)) h.symm hne) hb'
  rw [C.target i he]
  refine Shown.move ?_
  intro c hc
  apply (same_iff h c).mp
  unfold Ends.joins at h
  exact hc _ (C.sub (Y.edge_mem i)) (by grind) (by grind)

end Canvas
end Gap.Ear.Layer
