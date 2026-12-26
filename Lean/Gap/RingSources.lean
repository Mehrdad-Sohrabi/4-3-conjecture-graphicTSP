import Gap.PivotRemaining

/-! # Free sources off the outgoing sites -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K A U : Finset C.Piece} {side : Edge C.packing G → Bool} {B : Finset (Edge C.packing G)}
  {prev : Requests C.Piece (Edge C.packing G)}

def SourceAt (k : C.Piece) (s : V) :=
  s ∈ fiber k ∧ s ∉ (X.outs k).image X.a ∧ (X.insideAt k s).card = 2 ∧ X.Active k s

def Free (k : C.Piece) := ∃ s, X.SourceAt k s

def ThinPair (k : C.Piece) :=
  ∃ e ∈ X.outs k, ∀ d ∈ X.outs k, d ≠ e → (X.insideAt k (X.a d)).card ≤ 2

theorem free_at (k : C.Piece) (hk : ¬Contraction.Plain k) (hd : X.Down k)
    (_hu : (X.outs k).card ≤ 2) (hi : X.Separate k)
    (hs : X.Free k) {e : X.Wire} (he : e ∈ X.outs k)
    (hh : ∀ d ∈ X.outs k, d ≠ e → (X.insideAt k (X.a d)).card ≤ 2) :
    X.pay k (base k) := by
  let P := Missing.ports X.a X.b (fiber k)
  have mem (i) (hi : i ∈ fiber k) (d) (hd : d ∈ P i) : d ∈ X.outs k := by
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hi,hy⟩
  have hp (i) (hi' : i ∈ fiber k) : (P i).card ≤ 1 := by
    refine card_le_one.mpr fun f hf d hd => hi (mem _ hi' _ hf) (mem _ hi' _ hd) ?_
    exact (mem_filter.mp hf).2.1.trans (mem_filter.mp hd).2.1.symm
  have ht := (mem_filter.mp he).2.1
  obtain ⟨s,hsm,hsn,hdeg,hac⟩ := hs
  have hne : s ≠ X.a e := fun h => hsn (mem_image.mpr ⟨e,he,h.symm⟩)
  have hz : P s = ∅ := eq_empty_iff_forall_notMem.mpr (fun d hd =>
    hsn (mem_image.mpr ⟨d,mem _ hsm d hd,(mem_filter.mp hd).2.1⟩))
  have hwide (i) (hi' : i ∈ fiber k) (hne' : i ≠ X.a e) :
      (P i).card ≤ 1 ∧ (i ∉ (∅ : Finset V) → (X.insideAt k i).card + (P i).card ≤ 3) := by
    refine ⟨hp i hi',fun _ => ?_⟩
    by_cases he' : P i = ∅
    · rw [he',card_empty,add_zero]
      exact X.small k C.subcubic _ hi'
    obtain ⟨d,hd⟩ := ne_empty_iff_nonempty.mp he'
    have h₁ := (mem_filter.mp hd).2.1
    have h₂ := hh d (mem _ hi' _ hd) (fun h => hne' (h₁.symm.trans (congrArg X.a h)))
    rw [h₁] at h₂
    exact Nat.add_le_add h₂ (hp i hi')
  have hx : Missing.ports X.a X.b (fiber k) (X.a e) ≠ ∅ := ne_empty_iff_nonempty.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp he).2.2⟩⟩
  have hl := hp (X.a e) ht
  have h := Accounts.sites X.physical hd (X.member k C.subcubic (three k hk))
    hsm ht hne (empty_subset _) (X.small k C.subcubic) hz (fun _ => ⟨hdeg,hac⟩) hwide
    (by change (P _).card ≤ 2;omega) (fun hh => by change (P _).card = 2 at hh;omega)
  simp only [ite_eq_right hx,card_empty,Nat.cast_zero,mul_zero,sub_zero,add_zero] at h
  exact h.gate

lemma free_together {k : C.Piece} {v : V} (hk : ¬Contraction.Plain k) (hd : X.Down k) (h : X.Together k v)
    (hs : X.Free k) (hu : X.Through k) (hv : v ∈ fiber k) : X.pay k (base k) := by
  let P := Missing.ports X.a X.b (fiber k)
  have eq : P v = X.outs k := by
    ext e
    exact ⟨fun he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1.symm ▸ hv,
      (mem_filter.mp he).2.2⟩,fun he =>
      mem_filter.mpr ⟨mem_univ _,h.2 _ he,(mem_filter.mp he).2.2⟩⟩
  have hz (i) (hi : i ∈ fiber k) (hne : i ≠ v) : P i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    exact hne (ha.symm.trans (h.2 e (mem_filter.mpr ⟨mem_univ _,ha.symm ▸ hi,hb⟩)))
  obtain ⟨s,hsm,hsn,hdeg,hac⟩ := hs
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (X.outs k).card by rw [h.1];decide)
  have hne : s ≠ v := fun heq => hsn (mem_image.mpr ⟨e,he,(h.2 e he).trans heq.symm⟩)
  have hw (i) (hi : i ∈ fiber k) (hne : i ≠ v) :
      (P i).card ≤ 1 ∧ (i ∉ (∅ : Finset V) → (X.insideAt k i).card + (P i).card ≤ 3) := by
    rw [hz i hi hne,card_empty,add_zero]
    exact ⟨by decide,fun _ => X.small k C.subcubic _ hi⟩
  have hx : Missing.ports X.a X.b (fiber k) v ≠ ∅ := by
    change P v ≠ ∅
    rw [eq,ne_empty_iff_nonempty,← card_pos,h.1]
    decide
  have hh := Accounts.sites X.physical hd (X.member k C.subcubic (three k hk))
    hsm hv hne (empty_subset _) (X.small k C.subcubic) (hz _ hsm hne)
    (fun _ => ⟨hdeg,hac⟩) hw (by change (P v).card ≤ 2;rw [eq,h.1])
    (fun _ => .inr (by change Circle.Stem.Safe _ _ _ (fun e => decide (e ∈ P v))
                       rw [eq];exact X.together_safe h hu hv))
  simp only [ite_eq_right hx,add_zero,card_empty,Nat.cast_zero,mul_zero,sub_zero] at hh
  exact hh.gate

theorem free_root (k : C.Piece) (h : X.Free k) (he : X.outs k = ∅) (hk : ¬Contraction.Plain k)
    : ∃ v ∈ fiber k,
    GateCan G X.a X.b (fiber k) {v} X.level (base k - 4) := by
  obtain ⟨s,hm,_,hdeg,hac⟩ := h
  have hs := C.subcubic
  have h₃ := three k hk
  obtain ⟨v,hv,hn⟩ : ∃ v ∈ fiber k, v ≠ s := by
    by_contra! hh
    have hh' : fiber k ⊆ {s} := fun x hx => mem_singleton.mpr (hh _ hx)
    have hx := card_le_card hh'
    rw [card_singleton] at hx
    omega
  have h := Accounts.sites X.physical (X.closed_down k he) (X.member k hs h₃)
    hm hv hn.symm (empty_subset _) (X.small k hs) (X.no_ports k he hm)
    (fun _ => ⟨hdeg,hac⟩) (fun w hw _ => by
      rw [X.no_ports k he hw,card_empty]
      exact ⟨by decide,fun _ => X.small k hs _ hw⟩)
    (by simp [X.no_ports k he hv]) (by simp [X.no_ports k he hv])
  simp only [X.no_ports k he hv,ite_true,card_singleton,Nat.cast_one,card_empty,Nat.cast_zero] at h
  refine ⟨v,hv,?_⟩
  apply GateCan.mono h.gate
  unfold base
  linarith

end Gap.Ear.Wiring
