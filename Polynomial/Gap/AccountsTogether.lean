import Gap.AccountsMixed
import Gap.EarPrunedThrough

/-! # Using a common pair of exits on a pruned tree -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K A U : Finset C.Piece} {side : Edge C.packing G → Bool} {B : Finset (Edge C.packing G)}
  {prev : Requests C.Piece (Edge C.packing G)}

open Circle.Stem Assembly

variable {k : C.Piece} {v : V}

def Together (k : C.Piece) (v : V) := (X.outs k).card = 2 ∧ ∀ e ∈ X.outs k, X.a e = v

lemma together_safe (h : X.Together k v) (hu : X.Through k) (hv : v ∈ fiber k) :
    Safe X.a X.b v (fun e => decide (e ∈ X.outs k)) := by
  obtain ⟨e,d,he,hd,hw⟩ := hu
  have he' : part C.packing (X.stop e) ≠ k := fun h => X.unequal e (he.trans h.symm)
  have hd' : part C.packing (X.start d) ≠ k := fun h => X.unequal d (h.trans hd.symm)
  have hin := (X.outgoing_iff _).mpr he
  have ht := X.apart (mem_fiber.mp hv) he' hd' hw
  by_cases hx : X.stop d = v
  · exact ⟨.inr e,.inr d,X.stop e,X.start d,decide_eq_true hin,decide_eq_false
      (mt (X.outgoing_iff _).mp hd'),.inl ⟨h.2 _ hin,rfl⟩,.inr ⟨hx,rfl⟩,ht⟩
  have hk : ¬ Contraction.Plain k := fun hh => hx (hh _ _ hd (mem_fiber.mp hv))
  have hh := X.member k C.subcubic (three k hk)
  have hm := degree (M:=C.packing) (i:=v) (by rwa [mem_fiber.mp hv])
  rw [← X.inner_card k _ hv] at hm
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hm)
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hf
  have hu : ∃ u ∈ fiber k, u ≠ v ∧ Touch X.a X.b v f u := by
    rcases (mem_filter.mp hi).2 with ha|hb
    · exact ⟨_,h₂,ha ▸ (X.physical f).ne.symm,.inl ⟨ha,rfl⟩⟩
    exact ⟨_,h₁,hb ▸ (X.physical f).ne,.inr ⟨hb,rfl⟩⟩
  obtain ⟨u,hu,hne,hf'⟩ := hu
  have hf₀ : f ∉ X.outs k := fun hf => (mem_filter.mp hf).2.2 h₂
  have hr : Flip X.a X.b X.a X.b (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hi := hr.bypass hh v hv _ (mem_fiber.mpr hd) u hu hx hne
  refine ⟨.inr e,f,X.stop e,u,decide_eq_true hin,decide_eq_false hf₀,
    .inl ⟨h.2 _ hin,rfl⟩,hf',?_⟩
  intro S hS
  have hz : X.start d ≠ v := fun h => hd' ((congrArg _ h).trans (mem_fiber.mp hv))
  exact (ht S hS).trans ((hS (.inr d) hz hx).trans (hi S hS))

lemma together_cycle (hk : C.circlePart k) (hd : X.Down k) (h : X.Together k v)
    (hu : X.Through k) (hv : v ∈ fiber k) : X.pay k (base k) := by
  have hi (x) (hx : x ∈ fiber k) : (X.insideAt k x).card = 2 := by
    rw [insideAt,X.inner_card k _ hx,hk.1 _ hx]
  have hc : (X.J k).card = (fiber k).card := internal_count (fun e => (X.physical e).ne) hi
  let P (w : V) := if w = v then X.outs k else ∅
  have hl : Legal P X.a X.b := by
    intro w hw
    by_cases he : w = v
    · subst w
      simp only [P,ite_true]
      exact ⟨h.1,fun e he => mem_filter.mpr ⟨mem_univ _,.inl (h.2 e he)⟩,X.together_safe h hu hv⟩
    simp [P,he] at hw
  apply Can.gate
  refine ⟨P,hl,?_⟩
  intro I inst p B hw hh
  obtain ⟨U,hU,hprice⟩ := cycle_bits (J:=X.J k) (by rw [hc];exact hk.2)
    p B hw.pos hw.prob (fun e he => hw.marginal e (mem_filter.mp he).2.1)
  let r : X.Wire → Bool := fun _ => false
  have hp (i : I) (_ : Disjoint (fiber k) ∅) : ∃ e ∈ X.outs k, 0 < copies r (B i) e := by
    have hx := hh i v hv
    simp only [P,ite_true] at hx
    obtain ⟨e,he,he'⟩ := hx (card_pos.mp (by rw [h.1]; decide))
    exact ⟨e,he,by simp [copies,he']⟩
  refine ⟨_,fun i => toggle_local hd (hU i) hi (hp i),?_⟩
  rw [cycle_price hw U r]
  have he : (∑ e ∈ X.outs k, price r e) = 4 := by norm_num [price,r,h.1]
  rw [hc] at hprice
  rw [he]
  unfold base
  linarith

end Gap.Ear.Wiring
