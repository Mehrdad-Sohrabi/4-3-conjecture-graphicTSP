import Gap.SourceMobileReduced

/-! Replace an outgoing pair at one site by a single stem. Effective
sources at other sites remain available. On projecting back, the two
old bits have the same parity as the stem. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Circle.Stem Slots
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {p c : V}
    {A B : E → V} {f : V → ℕ} {L : Exterior X V D} {T : Finset D}

def picked (T : Finset D) (e : D) := decide (e ∈ T)

def collected (L : Exterior X V D) (p : V) (T : Finset D)
    (hs : Safe L.a L.b L.z (picked T)) : Exterior (Option X) V (Option D) where
  a := start L.z (picked T) L.a
  b := stop L.z (picked T) L.b
  z := some L.z
  site := fun e => e.elim p L.site
  loopless := split_loopless _ _ L.loopless
  safe := split_bridgeless L.loopless L.safe hs

omit [Fintype D] [Fintype V] [DecidableEq V] in
theorem collected_effective (hc : L.Effective c) (hne : c ≠ p)
    (hp : ∀ d ∈ T, L.site d = p) (hs : Safe L.a L.b L.z (picked T)) :
    (collected L p T hs).Effective c := by
  obtain ⟨e,d,x,y,he,hd,ht,hu,ho⟩ := hc
  have hn : e ∉ T := fun hh => hne (he.symm.trans (hp _ hh))
  let l := start L.z (picked T) L.a
  let r := stop L.z (picked T) L.b
  have hm (f z) (hf : f ∉ T) (hv : Touch L.a L.b L.z f z) :
      Touch l r (some L.z) (some f) (some z) := by
    simpa [l,r,start,stop,move,picked,hf,Touch] using hv
  have hxy : Outside l r (some L.z) (some x) (some y) := by
    intro U hU
    let S := univ.filter fun i => some i ∈ U
    have hS (i) : i ∈ S ↔ some i ∈ U := by simp [S]
    rw [← hS,← hS]
    apply ho
    intro f ha hb
    rw [hS,hS]
    simpa [l,r,start,stop,move,ha,hb] using hU (some f)
      (by simp [l,start,move,ha]) (by simp [r,stop,move,hb])
  by_cases h : d ∈ T
  · refine ⟨some e,none,some x,none,he,hne.symm,hm _ _ hn ht,.inr ⟨rfl,rfl⟩,?_⟩
    intro U hU
    apply (hxy U hU).trans
    have hd := L.loopless d
    unfold Touch at hu
    have hy : (l (some d) = none ∧ r (some d) = some y) ∨
        (r (some d) = none ∧ l (some d) = some y) := by
      simp only [l,r,start,stop,move,picked,h,decide_true,and_true]
      split_ifs <;> grind
    have hy' : y ≠ L.z := by grind
    have hx := hU (some d) (show l (some d) ≠ some L.z by grind) (show r (some d) ≠ some L.z by grind)
    change l (some d) ∈ U ↔ r (some d) ∈ U at hx
    grind
  exact ⟨some e,some d,some x,some y,he,hd,hm _ _ hn ht,hm _ _ h hu,hxy⟩

omit [Fintype V] in
theorem collected_load (hp : ∀ d ∈ T, L.site d = p)
    (hs : Safe L.a L.b L.z (picked T)) {C : Option D → Bool}
    (he : Even (chosen (start L.z (picked T) L.a) (stop L.z (picked T) L.b) C none))
    (v : V) :
    Even (L.load (fun e => C (some e)) v) ↔ Even ((collected L p T hs).load C v) := by
  let K := collected L p T hs
  let W (e : Option D) := decide (K.site e = v) && C e
  have h₁ : K.load C v = (W none).toNat +
      ((inc L.a L.b L.z).filter fun e => ¬ picked T e ∧ W (some e)).card := by
    rw [← parent_count]
    simp only [W,Exterior.load,K,collected,Bool.and_eq_true,decide_eq_true_eq]
  have h₂ : L.load (fun e => C (some e)) v =
      ((inc L.a L.b L.z).filter fun e => picked T e ∧ W (some e)).card +
      ((inc L.a L.b L.z).filter fun e => ¬ picked T e ∧ W (some e)).card := by
    simp only [W,Exterior.load,K,collected,Bool.and_eq_true,Option.elim_some,
      card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> grind
  have h₃ : Even ((inc L.a L.b L.z).filter fun e => picked T e ∧ W (some e)).card ↔
      Even (W none).toNat := by
    rw [chosen,child_count,Nat.even_add] at he
    by_cases h : p = v
    · have h₄ : (inc L.a L.b L.z).filter (fun e => picked T e ∧ W (some e)) =
          (inc L.a L.b L.z).filter (fun e => picked T e ∧ C (some e)) := by
        apply filter_congr
        intro e _
        by_cases h' : e ∈ T
        · simp [W,K,collected,picked,h',hp _ h',h]
        simp [picked,h']
      rw [h₄]
      simpa [W,K,collected,h] using he.symm
    have h₄ : (inc L.a L.b L.z).filter (fun e => picked T e ∧ W (some e)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨_,he,hb⟩ := mem_filter.mp he
      simp [W,K,collected,hp _ (of_decide_eq_true he),h] at hb
    rw [h₄]
    simp [W,K,collected,h]
  rw [h₂,h₁,Nat.even_add,Nat.even_add,h₃]

def Held (G : SimpleGraph V) (L : Exterior X V D) (T : Finset D) : Demand D :=
  fun I _ w C => Body G L (baseline V) I w C ∧ ∀ i, ∃ d ∈ T, C i d = true

theorem Plan.group (h : Plan G c p A B f) (hc : L.Effective c)
    (ht : ∀ d ∈ T, Exit L p d) (h₂ : T.card = 2)
    (hs : Safe L.a L.b L.z (picked T)) :
    Program L.a L.b L.z (fun I _ w C => (∀ i, 0 < w i) → Held G L T I w C) := by
  have hp (d) (hd : d ∈ T) := (ht d hd).site
  have he : (inc L.a L.b L.z).filter (fun e => picked T e) = T := by
    ext e
    simp only [mem_filter,picked,decide_eq_true_eq]
    exact and_iff_right_of_imp fun hh => (ht _ hh).incident
  apply Program.before (h.body (collected_effective hc h.distinct hp hs))
  rintro I fi w C hw hg hm ⟨m,hm',hev,hc'⟩ hp'
  refine ⟨⟨m,hm',?_,hc'⟩,?_⟩
  · intro i v
    rw [Nat.even_add,collected_load hp hs (hg i none) v]
    exact Nat.even_add.mp (hev i v)
  intro i
  obtain ⟨e,_,h₁,hc⟩ := split_hit (P:=picked T) (by rw [he,h₂]) hw hg hm hp' i
  exact ⟨e,of_decide_eq_true h₁,hc⟩

omit [Fintype X] in
theorem Plan.held (h : Plan G c p A B f) (hc : L.Effective c)
    (ht : ∀ d ∈ T, Exit L p d) (h₂ : T.card = 2)
    (hs : Safe L.a L.b L.z (picked T)) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Held G L T)) := by
  intro Y F fy dy ff l r y j hl hb hh
  have hr : Relay L l r y j := ⟨hh,hl,hb⟩
  have hh' (e) (he : e ∈ T.image j) : Exit (hr.network p) p e := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    exact hr.exit (ht _ hd)
  apply Program.map (h.group (hr.effective hc) hh'
    (by rw [card_image_of_injective _ j.injective,h₂]) (hh.safe hs))
  intro I fi w C _ _ _ hb hw' _
  obtain ⟨⟨m,hm',hev,hc'⟩,hh'⟩ := hb hw'
  refine ⟨⟨m,hm',fun i v => by rw [hr.load _ p];exact hev _ _,hc'⟩,?_⟩
  intro i
  obtain ⟨e,he,h₁⟩ := hh' i
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  exact ⟨_,hd,h₁⟩

end Gap.Source
