import Poly.RedTwinReserve

/-! # A descending orientation with a specially split cubic source -/
namespace Poly.Unlock.RedTwin
open GraphicTSP Finset Poly.Outer Poly.Coupling.Source Poly.Unlock.Order
open Gap Gap.Links Gap.Labelled Gap.Separation Gap.Terminal
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {L : Ends V E} {J : MGraph} (d : Encoding L.a L.b J) {s t : V}

structure Basis (G : SimpleGraph V) (L : Ends V E) (s t : V) : Prop where
  different : s ≠ t
  loopless : ∀ e, L.a e ≠ L.b e
  conn : (Separation.graph L).Connected
  bridge : noBridge L.a L.b
  high : ∀ i, (inc L.a L.b i).card ≤ 3
  source : (inc L.a L.b s).card = 3
  graph : Separation.graph L = G
  unique : ∀ e f, L.joins e (L.a f) (L.b f) → e = f

structure Rotor (G : SimpleGraph V) (L : Ends V E) (s t : V) (f : V → ℕ)
    (a b : E → V) (R : E → Bool) : Prop where
  ends : ∀ e, L.joins e (a e) (b e)
  adj : ∀ e, G.Adj (a e) (b e)
  unique : ∀ e j, a e = a j → b e = b j → e = j
  descend : ∀ e, f (b e) < f (a e)
  down : ∀ i, i ≠ t → ∃ e, a e = i
  up : ∀ i, i ≠ s → ∃ e, b e = i
  bridge : noBridge (aug L.a t) (aug L.b s)
  incidence : ∀ i, inc (aug a t) (aug b s) i = inc (aug L.a t) (aug L.b s) i
  cubic : (exits a s).card = 3
  credit : ∀ v, ∑ e ∈ exits a v, price R e = 4 + (if v = s then 2 else 0) -
        (if v = t then 4 else 0)
  none : ∀ e, b e ≠ s
  covered : ∀ v, v ≠ t → v ≠ s → Covered (aug a t) (aug b s) (aug R false) v

theorem orient (h : Basis G L s t) :
    Rotor G L s t (rank d s t) (A d s t) (B d s t)
      (fun e => decide ((exits (A d s t) (A d s t e)).card = 1)) := by
  obtain ⟨_,hinj,hdown,hup⟩ := Bipolar.bipolar (Order.read d)
    (of_subcubic h.loopless h.conn h.bridge h.high).noCut h.conn h.different
  let f := rank d s t
  let a := A d s t
  let b := B d s t
  have hor (e : E) : L.joins e (a e) (b e) ∧ f (b e) < f (a e) := by
    have hn : f (L.a e) ≠ f (L.b e) := hinj.ne (h.loopless e)
    change L.joins e (if f (L.b e) < f (L.a e) then L.a e else L.b e)
      (if f (L.b e) < f (L.a e) then L.b e else L.a e) ∧ _
    unfold Ends.joins
    by_cases ht : f (L.b e) < f (L.a e)
    · have ha : a e = L.a e := ite_eq_left ht
      have hb : b e = L.b e := ite_eq_left ht
      simp [ha,hb,ht]
    have ha : a e = L.b e := ite_eq_right ht
    have hb : b e = L.a e := ite_eq_right ht
    simp [ha,hb,ht,lt_of_le_of_ne (le_of_not_gt ht) hn]
  have hinc (i : V) : inc a b i = inc L.a L.b i := by
    ext e
    have h := (hor e).1
    unfold Ends.joins at h
    simp only [inc,mem_filter]
    grind
  have hinc' (i : V) : inc (aug a t) (aug b s) i = inc (aug L.a t) (aug L.b s) i := by
    ext e
    simp only [inc,mem_filter,mem_univ,true_and]
    cases e with
    | none => rfl
    | some e =>
      have hh := (hor e).1
      unfold Ends.joins at hh
      simp only [aug]
      grind
  have down (i : V) (hit : i ≠ t) : ∃ e, a e = i := by
    obtain ⟨j,⟨_,e,he⟩,hle⟩ := hdown i hit
    change f j < f i at hle
    obtain ⟨h₁,h₂⟩ := hor e
    unfold Ends.joins at he h₁
    exact ⟨e,by grind⟩
  have up (i : V) (his : i ≠ s) : ∃ e, b e = i := by
    obtain ⟨j,⟨_,e,he⟩,hle⟩ := hup i his
    change f i < f j at hle
    obtain ⟨h₁,h₂⟩ := hor e
    unfold Ends.joins at he h₁
    exact ⟨e,by grind⟩
  have hb : noBridge (aug L.a t) (aug L.b s) := by
    have hb' : noBridge a b := by
      intro S e he hn
      have pass {c : E} (hc : c ≠ e) (h : L.a c ∈ S ↔ L.b c ∉ S) :
          ∃ j, j ≠ e ∧ (a j ∈ S ↔ b j ∉ S) := by
        have hj := (hor c).1
        unfold Ends.joins at hj
        exact ⟨c,hc,by grind⟩
      rcases (hor e).1 with h₁|h₁
      · obtain ⟨c,hc,hc'⟩ := h.bridge S e (by rwa [h₁.1]) (by rwa [h₁.2])
        exact pass hc hc'
      obtain ⟨c,hc,hc'⟩ := h.bridge Sᶜ e (by simpa [h₁.1]) (by simpa [h₁.2])
      simp only [mem_compl] at hc'
      exact pass hc (by tauto)
    have hv := noBridge_add a b s t hb' f (fun e => (hor e).2) down
    intro S e he hn
    cases e with
    | none =>
      obtain ⟨j,hj,hj'⟩ := hv S none he hn
      cases j with
      | none => contradiction
      | some j =>
        have hh := (hor j).1
        unfold Ends.joins at hh
        simp only [aug] at hj'
        exact ⟨some j,by simp,by simp only [aug]; grind⟩
    | some e =>
      obtain ⟨j,hj,hj'⟩ := h.bridge S e he hn
      exact ⟨some j,by simpa,hj'⟩
  have hne (e) : a e ≠ b e := fun he => (hor e).2.ne (congrArg f he.symm)
  obtain ⟨hc,hn,hcov⟩ := RedTwin.reserve_formula a b s t hne f (fun e => (hor e).2)
    (by rw [hinc];exact h.source) h.different (fun i _ => by rw [hinc];exact h.high i) down up
  have h₁ : exits a s = inc a b s := by ext e; simp [exits,inc,hn]
  refine ⟨fun e => (hor e).1,?_,?_,fun e => (hor e).2,down,up,hb,hinc',?_,hc,hn,hcov⟩
  · intro e
    rw [← h.graph]
    exact ⟨hne e,e,(hor e).1⟩
  · intro e j ha hb
    apply h.unique
    have he := (hor e).1
    have hj := (hor j).1
    unfold Ends.joins at *
    grind
  · change (exits a s).card = _
    rw [h₁,hinc,h.source]

variable {f : V → ℕ} {a b : E → V} {R : E → Bool}
open Gap.Circle.Stem

theorem Rotor.outside (h : Rotor G L s t f a b R) (e : E) :
    Outside (aug L.a t) (aug L.b s) s (b e) t := by
  intro S hm
  suffices ∀ v, v ≠ s → (v ∈ S ↔ t ∈ S) from this _ (h.none e)
  intro v
  induction v using WellFounded.induction (measure f).wf with
  | h v ih =>
    intro hv
    by_cases hvt : v = t
    · rw [hvt]
    obtain ⟨j,rfl⟩ := h.down v hvt
    have hv' := h.none j
    have he := ih (b j) (h.descend j) hv'
    rcases h.ends j with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact (show a j ∈ S ↔ b j ∈ S by
        rw [← hl,← hr];exact hm (some j) (by simpa [aug,hl] using hv) (by simpa [aug,hr] using hv')).trans he
    exact (show b j ∈ S ↔ a j ∈ S by
      rw [← hl,← hr];exact hm (some j) (by simpa [aug,hl] using hv') (by simpa [aug,hr] using hv)).symm.trans he

end Poly.Unlock.RedTwin
