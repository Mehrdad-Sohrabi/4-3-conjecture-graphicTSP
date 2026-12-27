import Poly.OuterRead

/-! # Simultaneous gate and pair frequencies of the implemented law -/
namespace Poly.Outer
open GraphicTSP Finset Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits
open Gap.Labelled Gap.Missing Gap.Accounts Poly.Kernel
variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    {a b : F → V} {G : MGraph} {R : Table} {p : Coupling.Law Bits.Vector}
    {d : Encoding a b G} {P : V → Finset F}

structure Bundled (d : Encoding a b G) (P : V → Finset F) (p : Coupling.Law Bits.Vector) :
    Prop where
  bitLaw : BitLaw p G.edges.length
  accounts : Gap.Accounts.Law a b (weight p) (d.row p)
  hits : ∀ i v, (P v).card = 2 → ∃ e ∈ P v, d.row p i e = true
  frequencies : ∀ v, (P v).Nonempty →
    (∑ i, if flag (P v) (d.row p i) then weight p i else 0) = 2 / 3

namespace Requests
variable (h : Requests d R P)
include h

theorem bundle (hl : ∀ e, a e ≠ b e) (hs : Bundle P a b) (hb : noBridge a b) :
    Bundled d P (Outer.joint (G,R)) := by
  let q := law (split (G,R))
  let C := h.encoding.row q
  let r := project G q
  let j := sourceIndex G q
  have hq : Spec (split (G,R)) q := h.split_spec hl hs hb
  have hc (i) : Gap.Missing.Valid P a b (C i) := h.encoding.valid_of_spec hq i
  have ha := h.encoding.accounts_of_spec hq
  have hr (i : Idx r) : d.row r i = fun e => C (j i) (.inl e) := h.project_row i
  have hx (i : Idx r) : weight r i = weight q (j i) := same_weight i
  change Bundled d P r
  refine ⟨h.joint_bitLaw hl hs hb,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i
    rw [hx]
    exact ha.pos _
  · simp only [hx]
    exact (j.sum_comp (weight q)).trans ha.prob
  · intro i v
    rw [hr]
    exact Gap.Missing.project P a b hl (C _) (hc _) v
  · intro e
    simp only [hx,hr]
    exact (j.sum_comp (fun k => if C k (.inl e) then weight q k else 0)).trans
      (ha.marginal (.inl e))
  · intro i v hv
    rw [hr]
    exact selected_pair P a b hs _ (hc (j i)) v (card_pos.mp (by omega)) hv
  intro v hv
  have he (i : Idx r) : flag (P v) (d.row r i) = C (j i) (.inr ⟨v,hv⟩) := by
    rw [hr]
    exact flag_eq P a b hs _ (hc (j i)) v hv
  simp only [hx,he]
  exact (j.sum_comp (fun k => if C k (.inr ⟨v,hv⟩) then weight q k else 0)).trans
    (ha.marginal (.inr ⟨v,hv⟩))

end Requests

omit [Fintype V] [DecidableEq F] in
theorem Bundled.equipped (h : Bundled d P p) (S : Finset V) :
    Equipped P S (weight p) (d.row p) :=
  ⟨fun i v _ => h.hits i v,fun v _ => h.frequencies v⟩

omit [Fintype V] [DecidableEq F] in
theorem Bundled.localize (h : Bundled d P p) {S : Finset V} {Q : V → Finset F}
    (he : ∀ v ∈ S, P v = Q v) : Equipped Q S (weight p) (d.row p) := by
  constructor
  · intro i v hv
    rw [← he v hv]
    exact h.hits i v
  intro v hv
  rw [← he v hv]
  exact h.frequencies v

end Poly.Outer
