import Gap.SourceCost

/-! A universal simultaneous gate rule for a three-site exterior. This
uses the original labelled graph for every request and every charge,
including the cases solved by deleting edges inside the source proof. -/
noncomputable section
namespace Gap.Source.Triple
open Finset Slots Labelled Accounts Missing
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {G : SimpleGraph V} {a b : E → V} {S : Finset V} {i j : E} {rank : V → ℕ}
    {K : SimpleGraph ↥S} {T : Fin 3 → ↥S} {B : E → Bool}
    {r s : Bool} {M : Fin 3 → ↥S → ↥S → ℕ}

theorem sample (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (hh : ∀ u v, K.Adj u v → G.Adj u.val v.val) (hb : Shore.ConnectedOn K univ 2)
    (ht : Function.Injective T) (ha : ∀ v : ↥S, Active a b S v.val ↔ ∃ k, T k = v)
    (hout : outgoing a b S = {i,j}) (hi : a i = (T 0).val) (hj : a j = (T 1).val)
    (hne : i ≠ j) (hp : r = false → Pure a b S i) (hq : s = false → Pure a b S j)
    (hr : r = true ∨ s = true)
    (hd : ∀ k, Draw K (link T) (T 0) (T 1) 1 0 r s (bit k) (M k))
    (he : ∀ v, Even ((inc a b v).filter fun f => B f).card) :
    ∃ N, Local G a b S ∅ rank B (append a b S (reserve i r s) B N) ∧
      ∀ k, (∀ l, Odd (marks a b S B (T l).val) ↔ l ≠ k) → N = M k := by
  have hl (e) := (hg e).ne
  by_cases h : ∃ k, ∀ l, Odd (marks a b S B (T l).val) ↔ l ≠ k
  · obtain ⟨k,hk⟩ := h
    refine ⟨M k,(hd k).localize hg ho hh hout hi hj hne ?_ ?_
      (compatible hl he ha ht hk),?_⟩
    · intro hv
      apply Bool.eq_iff_iff.mpr
      rw [hp hv B he,hi,hk]
      simp [bit]
    · intro hv
      apply Bool.eq_iff_iff.mpr
      rw [hq hv B he,hj,hk]
      simp [bit]
    intro l hle
    have eq := (hle k).symm.trans (hk k)
    exact congrArg M (by by_contra hne;exact eq.mp hne rfl)
  have hh' := even3 hl he ha ht
  rw [Fin.sum_univ_three,Nat.even_iff] at hh'
  have none (k) : ¬ Odd (marks a b S B (T k).val) := by
    intro he'
    apply h
    simp only [Nat.odd_iff] at he' ⊢
    fin_cases k <;> simp at he'
    · by_cases ha : marks a b S B (T 1).val % 2 = 1
      · exact ⟨2,fun j => by fin_cases j <;> simp <;> omega⟩
      exact ⟨1,fun j => by fin_cases j <;> simp <;> omega⟩
    · by_cases ha : marks a b S B (T 0).val % 2 = 1
      · exact ⟨2,fun j => by fin_cases j <;> simp <;> omega⟩
      exact ⟨0,fun j => by fin_cases j <;> simp <;> omega⟩
    by_cases ha : marks a b S B (T 0).val % 2 = 1
    · exact ⟨1,fun j => by fin_cases j <;> simp <;> omega⟩
    exact ⟨0,fun j => by fin_cases j <;> simp <;> omega⟩
  have hzero (v : ↥S) : Even (marks a b S B v.val) := by
    by_cases hv : ∃ k, T k = v
    · obtain ⟨k,rfl⟩ := hv
      exact Nat.not_odd_iff_even.mp (none k)
    exact inactive hl he ha (fun k hk => hv ⟨k,Subtype.ext hk⟩)
  obtain ⟨N,hn⟩ := append_zero hg ho hh hb hout hne hr hzero
  exact ⟨N,hn,fun k hk => (h ⟨k,hk⟩).elim⟩

omit [Fintype E] in
theorem costs (hne : i ≠ j) (r s : Bool) :
    (∑ k, (charge r (bit k 0) : ℝ)) + (∑ k, (charge s (bit k 1) : ℝ)) =
      price (reserve i r s) i + price (reserve i r s) j := by
  cases r <;> cases s <;> norm_num [Fin.sum_univ_three,charge,Circle.reserved,bit,
    price,reserve,hne.symm]

theorem gate (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (hh : ∀ u v, K.Adj u v → G.Adj u.val v.val) (hb : Shore.ConnectedOn K univ 2)
    (ht : Function.Injective T) (ha : ∀ v : ↥S, Active a b S v.val ↔ ∃ k, T k = v)
    (hout : outgoing a b S = {i,j}) (hi : a i = (T 0).val) (hj : a j = (T 1).val)
    (hp : (neigh K (T 0)).card = 3 → Pure a b S i) (hq : Pure a b S j)
    (hr : Realizable K (link T) (T 0) (T 1) 1 0) :
    GateCan G a b S ∅ rank (4 * (S.card : ℝ)) := by
  have hne : i ≠ j := fun h => ht.ne (by decide : (0 : Fin 3) ≠ 1)
    (Subtype.ext (hi.symm.trans ((congrArg a h).trans hj)))
  obtain ⟨r,s,M,h₃,hres,hM,hprice⟩ := states hr
  refine ⟨request a b S,bundle _ _ _,?_⟩
  intro I inst w C hw he
  choose N hn heq using fun l => sample hg ho hh hb ht ha hout hi hj hne
    (fun h => hp (h₃ h)) (fun _ => hq) hres hM (hw.even l)
  refine ⟨fun l => append a b S (reserve i r s) (C l) (N l),hn,?_⟩
  rw [append_price hw N,hout,sum_pair hne]
  have hlen := weight w (fun z k => marks a b S (C z) (T k).val) hw.pos hw.prob
    (fun z => even3 (fun e => (hg e).ne) (hw.even z) ha ht) (charged he ha)
    (fun k => length (M k)) (fun l => length (N l))
    (fun z k hh => congrArg length (heq z k hh))
  rw [hlen,← costs hne]
  simp only [sum_add_distrib,Fintype.card_coe] at hprice
  exact le_trans (by rw [add_assoc]) hprice

end Gap.Source.Triple
