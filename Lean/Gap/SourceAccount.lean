import Gap.SourceDraw

/-! Each outcome satisfying the two-site conditions gives an actual
local matrix on the ambient vertices. Only terminal bits and the parity
of the external loads need agree with the chosen wiring. -/
noncomputable section
namespace Gap.Source
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] [Fintype E] [DecidableEq E] {G : SimpleGraph V} {a b : E → V}
    {rank : V → ℕ} {S : Finset V} {i j : E} {K : SimpleGraph ↥S}
    {p q : ↥S} {L : Exterior X ↥S D} {d e : D}

theorem extend_local (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    {B R : E → Bool} {M : ↥S → ↥S → ℕ}
    (hsym : ∀ i j, M i j = M j i)
    (hsupp : ∀ i j : ↥S, ¬ G.Adj i.val j.val → M i j = 0)
    (hev : ∀ i : ↥S, Even (deg M i + marks a b S B i.val))
    (hconn : ∀ T, T.Nonempty → (∀ f ∈ outgoing a b S,
      ∀ v : ↥S, a f = v.val → v ∈ T → copies R B f = 0) → 0 < cut M T) :
    Local G a b S ∅ rank B (append a b S R B M) := by
  refine ⟨?_,?_,append_parity (fun e => (hg e).ne) hev,?_⟩
  · intro i j
    unfold append
    rw [matrix_symm]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [Blocks.extend,hi,hj]
    exact hsym _ _
  · intro i j hij
    unfold append
    have he : Blocks.extend M i j = 0 := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [Blocks.extend,hi,hj]
      exact hsupp ⟨i,hi⟩ ⟨j,hj⟩ hij
    rw [he,zero_add]
    apply sum_eq_zero
    intro e _
    have h₁ := hg e
    have h₂ := h₁.symm
    split_ifs <;> grind
  intro T hT ht _
  obtain ⟨u,hu⟩ := ht
  have ht' : (Blocks.shore S T).Nonempty :=
    ⟨⟨u,hT hu⟩,Blocks.mem_shore.mpr hu⟩
  by_contra! hz
  have hp := hconn _ ht' (by
    intro f hf v hv hv'
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hf
    have ha' : a f ∈ T := hv.symm ▸ Blocks.mem_shore.mp hv'
    by_contra hn
    have he : 0 < matrix a b (outCount a b S R B) (a f) (b f) :=
      matrix_uses _ _ _ f (by rw [outCount,ite_eq_left hf];exact Nat.pos_of_ne_zero hn)
    exact (ho f ha hb).not_ge (hz _ ha' _ (fun h => hb (hT h)) (Nat.add_pos_right _ he)).2)
  apply hp.ne'
  apply sum_eq_zero
  intro v hv
  apply sum_eq_zero
  intro w hw
  have hm := hz v.val (Blocks.mem_shore.mp hv) w.val (mt Blocks.mem_shore.mpr (mem_compl.mp hw))
  by_contra hh
  have he : 0 < Blocks.extend M v.val w.val := by
    simpa [Blocks.extend] using Nat.pos_of_ne_zero hh
  exact (hm (Nat.add_pos_left he _)).1 w.property

def reserve (i : E) (r s : Bool) (f : E) := if f = i then r else s

omit [Fintype E] in
theorem reserved_bit (i : E) (r s : Bool) (B : E → Bool) :
    copies (reserve i r s) B i = charge r (B i) := by
  cases r <;> cases h : B i <;> simp [copies,reserve,charge,Circle.reserved,h]

omit [Fintype E] in
theorem other_bit (hne : j ≠ i) (r s : Bool) (B : E → Bool) :
    copies (reserve i r s) B j = charge s (B j) := by
  cases s <;> cases h : B j <;> simp [copies,reserve,charge,Circle.reserved,h,hne]

theorem paid_price (hout : outgoing a b S = {i,j}) (hne : i ≠ j)
    (r s : Bool) (B : E → Bool) (M : ↥S → ↥S → ℕ) :
    length (append a b S (reserve i r s) B M) =
      length M + charge r (B i) + charge s (B j) := by
  rw [append_length,hout,sum_pair hne,reserved_bit,other_bit hne.symm,add_assoc]

omit [Fintype X] in
theorem Draw.localize {C : D → Bool} {M : ↥S → ↥S → ℕ} {r s : Bool}
    (h : Draw K L p q d e r s C M) (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b S rank) (hh : ∀ u v, K.Adj u v → G.Adj u.val v.val)
    (hout : outgoing a b S = {i,j}) (hi : a i = p.val) (hj : a j = q.val)
    (hne : i ≠ j) {B : E → Bool} (hp : r = false → B i = C e)
    (hq : s = false → B j = C d)
    (hm : ∀ v : ↥S, Odd (marks a b S B v.val) ↔ Odd (L.load C v)) :
    Local G a b S ∅ rank B (append a b S (reserve i r s) B M) := by
  refine extend_local hg ho h.symm (fun u v hv => h.supp u v (mt (hh u v) hv)) ?_ ?_
  · intro v
    have hl := h.parity v
    rw [Nat.even_add,← Nat.not_odd_iff_even (n:=marks a b S B v.val),hm,
      Nat.not_odd_iff_even]
    exact Nat.even_add.mp hl
  intro T hn hz
  apply h.connected T hn
  · intro hv
    have hc := hz i (by rw [hout];simp) p hi hv
    rw [reserved_bit] at hc
    cases r <;> cases hb : B i <;> simp [charge,Circle.reserved,hb] at hc ⊢
    exact (hp rfl).symm.trans hb
  intro hv
  have hc := hz j (by rw [hout];simp) q hj hv
  rw [other_bit hne.symm] at hc
  cases s <;> cases hb : B j <;> simp [charge,Circle.reserved,hb] at hc ⊢
  exact (hq rfl).symm.trans hb

end Gap.Source
