import Gap.AdaptiveSaving

/-! # Lifting the adaptive choices through subdivisions

At a subdivision vertex both labels lie over the same kernel edge.
At a cubic vertex the three incident labels correspond bijectively
to a kernel star. This ensures the local parity and saturation rules
for every orientation and every perfect matching.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Labelled Terminal
open scoped Classical
noncomputable section

variable {J : MGraph} {E : Type}

/-- The local incidence condition in a subdivision of the cubic kernel. -/
def Fibre (J : MGraph) (φ : E → J.Edge) (S : Finset E) : Prop :=
  (S.card = 2 ∧ ∀ e ∈ S, ∀ d ∈ S, φ e = φ d) ∨
  (S.card = 3 ∧ ∃ v ∈ J.verts, Set.BijOn φ (↑S) {j | J.Incident j v})

theorem Fibre.bits {φ : E → J.Edge} {S : Finset E} (h : Fibre J φ S)
    {B : J.Edge → Bool} (hb : IsPerfectMatching J (fun e => B e = false)) :
    Even (S.filter (fun e => B (φ e))).card ∧
      (S.card = 3 → (S.filter (fun e => B (φ e))).card = 2) := by
  rcases h with ⟨hs,he⟩|⟨hs,v,hv,hm,hi,ho⟩
  · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < S.card by omega)
    have heq : (S.filter (fun e => B (φ e))) = S.filter (fun _ => B (φ d)) :=
      filter_congr fun e h => by rw [he e h d hd]
    rw [heq]
    cases hbd : B (φ d) <;> simp [hs]
  · have hne : (S.filter (fun e => ¬ B (φ e) = true)).card = 1 := by
      have he : (univ.filter (fun e => B e = false ∧ J.Incident e v)).card = 1 := by
        rw [← hb v hv,degIn]
        congr 1
        ext e
        simp
      rw [← he]
      apply card_bij (fun e _ => φ e)
      · intro e he
        obtain ⟨he,hne⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_univ _,by simpa using hne,hm he⟩
      · intro e he d hd heq
        exact hi (mem_filter.mp he).1 (mem_filter.mp hd).1 heq
      · intro j hj
        obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
        obtain ⟨e,he,rfl⟩ := ho h₂
        exact ⟨e,mem_filter.mpr ⟨he,by simp [h₁]⟩,rfl⟩
    have heq := card_filter_add_card_filter_not (s := S) (fun e => B (φ e) = true)
    rw [hne,hs] at heq
    have htwo : (S.filter (fun e => B (φ e))).card = 2 := by omega
    exact ⟨by rw [htwo]; decide,fun _ => htwo⟩

variable {V X Y : Type} [Fintype E] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {s r t : V} {φ : E → J.Edge} {A : Variations G t J φ X Y}

def Order.matrix (O : Order G t E) (φ : E → J.Edge) (B : J.Edge → Bool) :=
  Labelled.matrix O.a O.b (copies O.reserve (fun e => B (φ e)))

theorem Order.length_matrix (O : Order G t E) (φ : E → J.Edge) (B : J.Edge → Bool) :
    length (O.matrix φ B) = O.size φ B := matrix_length _ _ _

/-- Add the dummy at the two terminals, and test the incidence
condition and the cubic rule at each outgoing pair. -/
def TwoCompletion (A : Variations G t J φ X Y) (s : V) (dummy : J.Edge) : Prop :=
  ∀ x y v, let O := A.orient x y
    let S := inc (aug O.a t) (aug O.b s) v
    Fibre J (aug φ dummy) S ∧ ((exits O.a v).card = 2 → S.card = 3)

theorem TwoCompletion.realize {dummy : J.Edge} (h : TwoCompletion A s dummy)
    (x : X) (y : Y) {B : J.Edge → Bool}
    (hb : IsPerfectMatching J (fun j => B j = false)) :
    let O := A.orient x y
    (B dummy = false → Tour G (O.matrix φ B)) ∧
    (B dummy = true → OpenTour G s t (O.matrix φ B)) := by
  let O := A.orient x y
  apply Terminal.realize O.a O.b s t O.physical O.rank O.down O.reserve _
    (fun e => B (aug φ dummy e)) (fun v => (h x y v).1.bits hb)
  intro v hv
  rcases O.sizes v hv with hs|hs
  · obtain ⟨e,he⟩ := card_pos.mp (show 0 < (exits O.a v).card by omega)
    have ha := (mem_filter.mp he).2
    exact Or.inl ⟨some e,mem_filter.mpr ⟨mem_univ _,ha⟩,by simp [aug,Order.reserve,ha,hs]⟩
  · exact Or.inr ⟨(h x y v).2 hs,by rw [card_exits _ _ _ hv,hs]⟩

/-- In the three-terminal completion the extra vertex carries the
three spokes and all its exits are excluded from the price. -/
def ThreeCompletion (A : Variations G t J φ X Y) (s r : V) (spoke : Fin 3 → J.Edge) : Prop :=
  ∀ x y, let O := A.orient x y
    let S := inc (Hub.src O.a) (Hub.dst O.b s r t)
    (∀ v, Fibre J (Sum.elim φ spoke) (S v)) ∧
      (∀ v, (exits O.a v).card = 2 → (S (some v)).card = 3)

omit [Fintype V] in
theorem ThreeCompletion.pair {spoke : Fin 3 → J.Edge} (h : ThreeCompletion A s r spoke)
    (x : X) (y : Y) {B : J.Edge → Bool} (hb : IsPerfectMatching J (fun j => B j = false)) :
    (if B (spoke 0) then 1 else 0) + (if B (spoke 1) then 1 else 0) +
      (if B (spoke 2) then 1 else 0) = 2 :=
  let O := A.orient x y
  Hub.at_hub O.a O.b s r t (fun e => B (Sum.elim φ spoke e))
    (((h x y).1 none).bits hb).2

theorem ThreeCompletion.realize {spoke : Fin 3 → J.Edge} (h : ThreeCompletion A s r spoke)
    (x : X) (y : Y) {B : J.Edge → Bool} (hb : IsPerfectMatching J (fun j => B j = false))
    (u w : V)
    (he : ∀ v, (if s = v ∧ B (spoke 0) then 1 else 0) +
      (if r = v ∧ B (spoke 1) then 1 else 0) + (if t = v ∧ B (spoke 2) then 1 else 0) =
      if v = u ∨ v = w then 1 else 0) :
    OpenTour G u w ((A.orient x y).matrix φ B) := by
  let O := A.orient x y
  apply Hub.realize_open O.a O.b s r t O.physical O.rank O.down O.reserve _
    (fun e => B (Sum.elim φ spoke e)) (fun v => ((h x y).1 v).bits hb) u w he
  intro v hv
  rcases O.sizes v hv with hs|hs
  · obtain ⟨e,he⟩ := card_pos.mp (show 0 < (exits O.a v).card by omega)
    have ha := (mem_filter.mp he).2
    exact Or.inl ⟨.inl e,mem_filter.mpr ⟨mem_univ _,congrArg some ha⟩,
      by simp [Order.reserve,ha,hs]⟩
  · refine Or.inr ⟨(h x y).2 v hs,?_⟩
    rw [← hs]
    apply card_le_card_of_injOn (fun e : E => Sum.inl e)
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _,congrArg some (mem_filter.mp he).2⟩
    · exact fun _ _ _ _ h => Sum.inl.inj h

end
end Gap.Adaptive
