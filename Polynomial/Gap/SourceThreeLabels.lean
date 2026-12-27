import Gap.SourceRounded

/-! A selected member with exactly three boundary labels at distinct
sites. Its universal gate rule needs no parity assumptions on its exits. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Source.Triple
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    {i j : X.Wire} {T : Fin 3 → ↥(fiber k)}

/-- Each of the three contact sites has precisely its own external
label. This description allows either direction for the third label. -/
def ThreeLabels (k : C.Piece) (T : Fin 3 → ↥(fiber k)) (d : Fin 3 → X.Wire) :=
  ∀ v : ↥(fiber k), ∀ e ∈ inc X.a X.b v.val, e ∉ X.insideAt k v.val →
    ∃ l, T l = v ∧ d l = e

lemma three_active {d : Fin 3 → X.Wire} (h : X.ThreeLabels k T d)
    (ha : ∀ l, X.Active k (T l).val) (v : ↥(fiber k)) :
    Accounts.Active X.a X.b (fiber k) v.val ↔ ∃ l, T l = v := by
  constructor
  · rintro ⟨e,f,x,y,_,hf,_,ht,_⟩
    have hi : f ∈ inc X.a X.b v.val := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      exact ht.imp And.left And.left
    obtain ⟨l,hl,_⟩ := h v f hi (of_decide_eq_false hf)
    exact ⟨l,hl⟩
  rintro ⟨l,rfl⟩
  exact ha _

lemma three_pure {d : Fin 3 → X.Wire} (h : X.ThreeLabels k T d)
    (ht : Function.Injective T) {l : Fin 3} (he : d l = i)
    (ho : i ∈ X.outs k) (hi : X.a i = (T l).val) :
    Pure X.a X.b (fiber k) i := by
  apply pure_of_unique ho
  rw [hi]
  intro e hh hn
  obtain ⟨r,hr,hd⟩ := h _ _ hh hn
  exact hd.symm.trans ((congrArg d (ht hr)).trans he)

theorem one_active {v : V} {e : X.Wire} (he : e ∈ inc X.a X.b v)
    (hne : e ∉ X.insideAt k v) (h : ∀ d ∈ inc X.a X.b v, d ∉ X.insideAt k v → d = e) :
    X.Active k v := by
  have hl := fun d => (X.physical d).ne
  obtain ⟨I,f,w,B,_,_,hb,hm⟩ := Labelled.parity X.a X.b hl X.expanded
  have hon : ∃ i, B i e = true := by
    by_contra! hn
    have := hm e
    norm_num [hn] at this
  obtain ⟨i,hi⟩ := hon
  by_contra hn
  have heven := no_split_even hl (fun v => (hb i v).1)
    (T:=X.insideAt k v) (filter_subset _ _) hn
  have eq : inc X.a X.b v = insert e (X.insideAt k v) := by
    ext d
    rw [mem_insert]
    exact ⟨fun hd => or_iff_not_imp_right.mpr (h _ hd),
      fun hd => hd.elim (fun h => h.symm ▸ he) (fun h => (mem_filter.mp h).1)⟩
  have hu := (hb i v).1
  rw [eq,card_filter,sum_insert hne,← card_filter,Nat.even_add] at hu
  simpa [hi] using hu.mpr heven

theorem pay_three_labels (hk : C.RingMember k) (hn : ¬ C.Exceptional k)
    (ht : Function.Injective T) (d : Fin 3 → X.Wire) (h : X.ThreeLabels k T d)
    (hin : X.b (d 2) = (T 2).val) (hx : X.a (d 2) ∉ fiber k)
    (hd : ∀ i : ↥(fiber k), C.Corner i.val → (neigh (inside k) i).card = 2 →
       ∃ l, T l = i)
    (haway : ∀ S : Finset ↥(fiber k), T 0 ∉ S → T 1 ∉ S →
      ∀ i ∈ S, (neigh (inside k) i).card = 3 → Shore.d (inside k) S ≠ 2)
    (ho : X.Down k) (hout : X.outs k = {d 0,d 1}) (hi : X.a (d 0) = (T 0).val)
    (hj : X.a (d 1) = (T 1).val) :
    X.pay k (base k) := by
  have ha (l) : X.Active k (T l).val := by
    have contact : d l ∈ inc X.a X.b (T l).val ∧ d l ∉ X.insideAt k (T l).val := by
      have out (l : Fin 3) (he : d l ∈ X.outs k) (hl : X.a (d l) = (T l).val) :
          d l ∈ inc X.a X.b (T l).val ∧ d l ∉ X.insideAt k (T l).val :=
        ⟨mem_filter.mpr ⟨mem_univ _,.inl hl⟩,fun h =>
          (mem_filter.mp he).2.2 (mem_filter.mp h).2.2⟩
      fin_cases l
      · exact out 0 (by rw [hout];simp) hi
      · exact out 1 (by rw [hout];simp) hj
      exact ⟨mem_filter.mpr ⟨mem_univ _,.inr hin⟩,fun h => hx (mem_filter.mp h).2.1⟩
    apply X.one_active contact.1 contact.2
    intro e he hne
    obtain ⟨r,hr,hd'⟩ := h _ e he hne
    exact hd'.symm.trans (congrArg d (ht hr))
  have hh := X.three_active h ha
  exact X.pay_three_sites hk hn T ht hh (fun v hv hu => (hh v).mpr (hd v hv hu))
    haway ho hout hi hj (fun _ => X.three_pure h ht rfl (by rw [hout];simp) hi)
      (X.three_pure h ht rfl (by rw [hout];simp) hj)

end Gap.Ear.Wiring
