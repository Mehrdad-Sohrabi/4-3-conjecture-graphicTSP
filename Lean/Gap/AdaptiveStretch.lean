import Gap.AdaptiveRobust

/-!
# Extending a kernel outcome along the subdivided labels

A selected chain is single throughout and a doubled chain is double
throughout. A dropped chain is doubled up to its last physical edge,
so every internal vertex remains attached to a kernel vertex.
-/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible Labelled Terminal
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
    {J : MGraph} {b : J.Edge} {φ : E → J.Edge} {z c i : ℕ} {s t v : V}
    (N : Network G J (· ≠ b) φ) (B : J.Edge → Bool) (D : J.Edge → Prop)

def body (e : E) := decide (N.base (N.d e) = none)
def reserve (e : E) := decide (N.base (N.d e) = none ∨ D (φ e))
def mult := copies (reserve N D) (B ∘ φ)
def realise := matrix N.a N.d (mult N B D)

omit [Fintype V] in
lemma inside_pos (e : E) (he : N.base (N.d e) = none) : 0 < mult N B D e := by
  cases h : B (φ e) <;> simp [mult,copies,reserve,he,h]

omit [Fintype V] in
lemma used (e : E) (he : B (φ e) = true ∨ D (φ e)) : 0 < mult N B D e := by
  rcases he with hh|hh
  · simp [mult,copies,hh]
  cases h : B (φ e) <;> simp [mult,copies,reserve,hh,h]

def pull (P : V → Prop) (i : ℕ) := ∃ v, N.base v = some i ∧ P v

omit [Fintype V] in
lemma at_node (P : V → Prop) (hv : N.base v = some i) : pull N P i ↔ P v := by
  constructor
  · rintro ⟨u,hu,hp⟩
    exact (N.unique _ _ _ hu hv) ▸ hp
  exact fun h => ⟨v,hv,h⟩

variable {B D} (P : V → Prop)
    (hp : ∀ e, 0 < mult N B D e → (P (N.a e) ↔ P (N.d e)))
include hp

omit [Fintype V] in
lemma from_anchor (e : E) : P (N.a e) ↔ pull N P (J.ends (φ e)).1 := by
  generalize hn : N.pos (N.a e) = n
  induction n using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    cases he : N.base (N.a e) with
    | some i =>
      rw [N.first e _ he]
      exact (at_node N P he).symm
    | none =>
      obtain ⟨f,g,hf,hg,hfg,hpair⟩ := N.inner _ he
      have he' : e ∈ inc N.a N.d (N.a e) := mem_filter.mpr ⟨mem_univ _,.inl rfl⟩
      rw [hpair,mem_insert,mem_singleton] at he'
      have heq : e = f := he'.resolve_right (fun hh =>
        (N.adj e).ne (hh.symm ▸ hg.symm))
      subst f
      have hg' : N.base (N.d g) = none := by rwa [hg]
      have hh := hp g (inside_pos N B D _ hg')
      rw [hg] at hh
      rw [← hh,hfg]
      cases hv : N.base (N.a g) with
      | some i =>
        rw [N.first g _ hv]
        exact (at_node N P hv).symm
      | none =>
        have hlt := N.increasing g hv hg'
        rw [hg,hn] at hlt
        exact ih _ hlt _ rfl

omit [Fintype V] in
lemma constant_lift (h : Regular J) (hr : Run b B D) : ∀ v w, P v ↔ P w := by
  have hc : constant J (pull N P) := by
    apply hr.connected
    intro f hf hg
    obtain ⟨e,rfl,he,_⟩ := N.unique_start (fun _ => 0) h.wf f hf
    simp [Network.tail,Network.forward,rear] at he
    rw [agrees,← from_anchor N P hp e,at_node N P he]
    exact hp e (used N B D e hg)
  have key (v) : ∃ i ∈ J.verts, P v ↔ pull N P i := by
    cases hv : N.base v with
    | some i =>
      exact ⟨i,(N.nodes v i hv).1,(at_node N P hv).symm⟩
    | none =>
      obtain ⟨e,_,he,_⟩ := N.inner v hv
      exact ⟨_,h.wf.fst_mem (φ e),by rw [← he]; exact from_anchor N P hp e⟩
  intro v w
  obtain ⟨i,hi,hv⟩ := key v
  obtain ⟨j,hj,hw⟩ := key w
  exact hv.trans ((hc _ hi _ hj).trans hw.symm)

omit hp in
lemma connected (h : Regular J) (hr : Run b B D) (S : Finset V)
    (hne : S.Nonempty) (hs : S ≠ univ) : 0 < cut (realise N B D) S := by
  by_contra! hz
  have ab (u v) (hu : u ∈ S) (hv : v ∉ S) (he : 0 < realise N B D u v) : False :=
    hz.not_gt (sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨u,hu,sum_pos' (fun _ _ => Nat.zero_le _) ⟨v,mem_compl.mpr hv,he⟩⟩)
  have link (e) (he : 0 < mult N B D e) : N.a e ∈ S ↔ N.d e ∈ S := by
    have he' : 0 < realise N B D (N.a e) (N.d e) := matrix_uses _ _ _ e he
    have hd : 0 < realise N B D (N.d e) (N.a e) := by
      unfold realise;rw [matrix_symm];exact he'
    exact ⟨fun h => by_contra fun hn => ab _ _ h hn he',fun h => by_contra fun hn => ab _ _ h hn hd⟩
  obtain ⟨i,hi⟩ := hne
  exact hs (eq_univ_of_forall fun j => (constant_lift N (· ∈ S) link h hr i j).mp hi)

omit hp in
lemma realize (h : Regular J) (hb : Joins b z c) (hs : N.base s = some z)
    (ht : N.base t = some c) (hB : IsPerfectMatching J (fun f => B f = false))
    (hr : Run b B D) :
    (B b = false → Tour G (realise N B D)) ∧ (B b = true → OpenTour G s t (realise N B D)) := by
  have hstar (v) : Fibre J (aug φ b) (inc (aug N.a t) (aug N.d s) v) := by
    cases hv : N.base v with
    | some i => exact (regular_node h hb hs ht hv).1
    | none =>
      have hs' : s ≠ v := by intro he;subst v; rw [hs] at hv;contradiction
      have ht' : t ≠ v := by intro he;subst v; rw [ht] at hv;contradiction
      refine Network.inner_lift hv some (Option.some_injective _) (fun _ => rfl) ?_
      ext e
      rw [inc,mem_filter]
      cases e <;> simp [inc,aug,hs',ht']
  have par (v) : Even (deg (realise N B D) v) ↔ ¬ (B b ∧ (v = s ∨ v = t)) := by
    have hv := ((hstar v).bits hB).1
    rw [card_chosen] at hv
    rw [realise,matrix_degree _ _ _ (fun e => (N.adj e).ne),mult,copies_parity]
    split at hv
    · rename_i hyes
      rw [add_comm,Nat.even_add_one] at hv
      simp [aug] at hv hyes
      simp [hyes.1,hyes.2]; exact hv
    · rename_i hno
      rw [zero_add] at hv
      simp [aug] at hv hno
      simp; exact iff_of_true hv hno
  have supp (i j : V) (hn : ¬ G.Adj i j) : realise N B D i j = 0 := by
    apply sum_eq_zero
    intro e _
    have := N.adj e
    have := (N.adj e).symm
    split_ifs <;> grind
  exact ⟨fun hc => ⟨matrix_symm _ _ _,supp,fun v => (par _).mpr (by simp [hc]),connected N h hr⟩,
    fun hc => ⟨matrix_symm _ _ _,supp,fun v => by rw [← Nat.not_even_iff_odd,par];simp [hc];tauto,
      connected N h hr⟩⟩

end Gap.Adaptive.Policy
