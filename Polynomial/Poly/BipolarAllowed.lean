import Poly.BipolarTurns
namespace Poly.Pathway
open Poly.Layout Poly.Trim Gap Gap.Links Gap.Separation Finset
variable {V E : Type} [DecidableEq V] {L : Ends V E} {u v w : V} {A : Finset E} {e : E}

variable [Fintype V] [Fintype E] [DecidableEq E]
    {p : Input} {I : V → ℕ} {J : E → Link} {l : Table} {d : E}


def alt (L : Ends V E) (q : V) (d : E) : V := if L.a d = q then L.b d else L.a d

def Catalog (L : Ends V E) (J : E → Link) (q : V) (allow : E → E → Prop) (r : Turns) :=
  ∀ z, z ∈ r ↔ ∃ i j, z = (J i,J j) ∧ (L.a i = q ∨ L.b i = q) ∧
    (L.a j = q ∨ L.b j = q) ∧ allow i j

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem pair_at {q : V} (hd : L.a d = q ∨ L.b d = q) : L.joins d q (alt L q d) := by
  unfold Ends.joins alt
  split_ifs <;> grind

namespace Model
variable (m : Model I J L e p) {q : V} {allow : E → E → Prop} {r : Turns}
include m

theorem opp (hd : L.a d = q ∨ L.b d = q) : other (I q) (J d) = I (alt L q d) := by
  unfold other alt
  rcases m.ends d with h|h <;> simp only [h,m.fit.graph.inj.eq_iff] <;> split_ifs <;> grind

theorem exists_turn (h : Nonseparable L) (ha : q ≠ L.a e) (hb : q ≠ L.b e)
    (hc : Allowed L q allow) (hr : Catalog L J q allow r) :
    ∃ z, z ∈ feasible (p,I q,r) := by
  let f := rate p I
  let side (d : E) := decide (f q < f (alt L q d))
  have hp : Proper L q side := by
    rintro (_|_)
    · obtain ⟨v,⟨_,d,hd⟩,hv⟩ := m.fit.previous hb
      have he : alt L q d = v := by
        unfold Ends.joins at hd; unfold alt; split_ifs <;> grind
      change f v < f q at hv
      exact ⟨d,by simp [side,he,hv.not_gt],by unfold Ends.joins at hd; tauto⟩
    · obtain ⟨v,⟨_,d,hd⟩,hv⟩ := m.fit.following ha
      have he : alt L q d = v := by
        unfold Ends.joins at hd; unfold alt; split_ifs <;> grind
      change f q < f v at hv
      exact ⟨d,by simp [side,he,hv],by unfold Ends.joins at hd; tauto⟩
  obtain ⟨a,b,hu,hd,h₁,h₂,ht⟩ := hc _ hp
  have hi : f q < f (alt L q a) := of_decide_eq_true hu
  have lo : f (alt L q b) < f q := by
    have hne : alt L q b ≠ q := by
      have hl := h.loopless b
      unfold alt
      split_ifs <;> grind
    exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hd)) (m.fit.inj.ne hne)
  refine ⟨(J a,J b),List.mem_filter.mpr ⟨(hr _).mpr ⟨a,b,rfl,h₁,h₂,ht⟩,?_⟩⟩
  simp only [fitsTurn,Bool.and_eq_true,decide_eq_true_eq,m.opp h₁,m.opp h₂]
  exact ⟨hi,lo⟩

theorem allowed (h : Nonseparable L) (ha : q ≠ L.a e) (hb : q ≠ L.b e)
    (hc : Allowed L q allow) (hr : Catalog L J q allow r) :
    let A := setOfLinks J (turn (p,I q,r))
    e ∉ A ∧ Path L A (L.a e) (L.b e) ∧
      ∃ d ∈ A, ∃ k ∈ A, d ≠ k ∧ (L.a d = q ∨ L.b d = q) ∧
        (L.a k = q ∨ L.b k = q) ∧ allow d k := by
  have he : chosen (p,I q,r) ∈ feasible (p,I q,r) :=
    head_witness _ (m.exists_turn h ha hb hc hr)
  obtain ⟨hz,ht⟩ := List.mem_filter.mp he
  obtain ⟨i,j,hz,hi,hj,hok⟩ := (hr _).mp hz
  rw [hz] at ht
  simp only [fitsTurn,Bool.and_eq_true,decide_eq_true_eq,m.opp hi,m.opp hj] at ht
  have h₁ : rate p I q < rate p I (alt L q i) := ht.1
  have h₂ : rate p I (alt L q j) < rate p I q := ht.2
  obtain ⟨hne,hs⟩ := (beginInterval (pair_at hj) h₂).higher (Or.symm (pair_at hi)) h₁
  have hout : e ∉ insert i ({j} : Finset E) := by simp only [mem_insert,mem_singleton]; grind
  have eq : setOfLinks J [J i,J j] = {i,j} := by ext; simp [m.inj.eq_iff]
  rw [← eq] at hout hs
  obtain ⟨h₃,h₄,h₅⟩ := m.through hout ⟨_,_,hs⟩
  dsimp only [turn]
  rw [hz]
  exact ⟨h₃,h₅,i,h₄ (by simp),j,h₄ (by simp),mt mem_singleton.mpr hne,hi,hj,hok⟩

end Model
end Poly.Pathway
