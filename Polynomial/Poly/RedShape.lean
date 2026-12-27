import Gap.AdaptiveRedPrism

/-! # A structural test for the two red rings

The argument below adapts the geometry in Gap.AdaptiveRedArm,
AdaptiveInk, AdaptiveTriangles and AdaptiveRedPrism. Its hypotheses
concern two-edge cuts and Boolean dart colors only. It does not branch
on the existence of any tour, open path solution or strict table.
-/
namespace Gap.Adaptive.TwoRings
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
    {p a x y i j b c : V} {S T C : Finset V} {q : V → V} {f g : V → V → Bool}

def Checked (G F : SimpleGraph V) (p a : V) : Prop :=
  ∀ {x y : V} {H : SimpleGraph V}, F.Adj p x → F.Adj a y → Trim G H p a x y →
    (∀ b, p ≠ b → a ≠ b → ∃ S, p ∉ S ∧ a ∉ S ∧ b ∈ S ∧ d H S = 2) ∧
    ∃ f, Darts H p a f

def Stuck (G F : SimpleGraph V) (p a : V) := Checked G F p a ∧ Checked G F a p

theorem Stuck.flip (t : Stuck G F p a) : Stuck G F a p := ⟨t.2,t.1⟩

variable (h : TwoRings G p a C F)
include h

lemma bothChecked (t : Trim G H p a x y) (f : Pick F p x b) (g : Pick F a y c)
    (hn : Stuck G F p a) :
    ∃ S, p ∈ S ∧ a ∈ S ∧ x ∉ S ∧ b ∉ S ∧ y ∉ S ∧ c ∉ S ∧ d H S = 2 := by
  obtain ⟨S,hp,ha,hb,hs⟩ := (hn.1 f.cut g.cut t).1 b f.keep.ne (h.not_a f.keep).symm
  obtain ⟨T,ha',hp',hc,ht⟩ := (hn.2 g.cut f.cut t.rev).1 c g.keep.ne
    (h.rev.not_a g.keep).symm
  obtain ⟨hx,hy⟩ := h.need_both t f g.cut hp ha hb hs
  obtain ⟨hy',hx'⟩ := h.rev.need_both t.rev g f.cut ha' hp' hc ht
  refine ⟨Sᶜ ∩ Tᶜ,by simp [hp,hp'],by simp [ha,ha'],by simp [hx],by simp [hb],
    by simp [hy],by simp [hc],?_⟩
  have h₃ := Shore.submod H S T
  have h₁ := t.red.2.1 (S ∩ T) x (mem_univ _) (by simp [hx,hx']) p (mem_univ _) (by simp [hp])
  have h₂ := t.red.2.1 (Sᶜ ∩ Tᶜ) p (mem_univ _) (by simp [hp,hp']) x (mem_univ _) (by simp [hx])
  omega

lemma matchedChecked (hn : Stuck G F p a) : (G \ F).Reachable p a := by
  obtain ⟨x,b,f,hs⟩ := h.choose
  obtain ⟨y,c,g,ht⟩ := h.rev.choose
  obtain ⟨H,t⟩ := h.trim f.cut g.cut hs ht
  obtain ⟨S,hp,ha,hx,hb,hy,hc,hd⟩ := h.bothChecked t f g hn
  have no := h.alone t f g hp ha hx hb hy hc hd
  have he := Small.path t.red.2.1 hd hp ha
  let L : H.induce (↑S : Set V) →g (G \ F) :=
    ⟨Subtype.val,fun {i j} e => ⟨t.red.1 e,no i.val i.property j.val j.property⟩⟩
  exact he.map L

lemma tintChecked (hx : F.Adj p x) (hy : F.Adj a y) (hq : ∀ i, (G \ F).Adj i (q i))
    (hn : Stuck G F p a) : ∃ f, Tint G F C p a x y q f := by
  have hm := h.matchedChecked hn
  obtain ⟨H,t⟩ := h.trim hx hy (h.safe hm hx) (h.rev.safe hm.symm hy)
  obtain ⟨f,hf⟩ := (hn.1 hx hy t).2
  have hq' (i) := retain t hx hy (hq i)
  have edge (i j) (he : F.Adj i j) (hij : H.Adj i j) : ink q f x y i = f i j := by
    have ne : j ≠ q i := fun e => (hq i).2 (e ▸ he)
    have hh := hf.turn _ _ _ hij (hq' i) ne
    simp only [h.core_iff t hx hy,h.red i j he,true_and] at hh
    unfold ink
    split
    · next hj =>
        cases h₁ : f i (q i) <;> cases h₂ : f i j <;> simp_all
    next hj => exact ((hh.mpr (by tauto)).symm)
  refine ⟨f,?_,?_,?_,fun i j he => hf.rev _ _ (retain t hx hy he),?_⟩
  · simp [ink,hx.ne,(h.rev.not_a hy).symm,hf.first _ (hq' p)]
  · simp [ink,hy.ne,(h.not_a hx).symm,hf.last _ (hq' a)]
  · intro i j he h₁ h₂ h₃ h₄
    have hij := (t.edges _ _).mpr ⟨h.host he,h₁,h₂,h₃,h₄⟩
    rw [edge _ _ he hij,edge _ _ he.symm hij.symm]
    exact hf.rev _ _ hij
  intro i j he hne
  rw [Ne,hf.turn _ _ _ (retain t hx hy he) (hq' _) hne,h.core_iff t hx hy]
  exact fun hh => hne (h.unique hh.1 he (hq _))

variable (u : Pick F p x b)
include u
lemma threeChecked (hn : Stuck G F p a) (hr : F.Reachable p i) : i = p ∨ i = x ∨ i = b := by
  obtain ⟨q,hq⟩ := h.arms
  obtain ⟨y,c,g,_⟩ := h.rev.choose
  obtain ⟨f,t⟩ := h.tintChecked u.cut g.cut hq hn
  obtain ⟨w,r⟩ := h.tintChecked u.keep g.cut hq hn
  have hs := h.small u g.cut t r
  have hh (i) (hi : i ∈ C) := h.selected u g.cut t r hi
  have hp : p ∉ changed q f w := fun he => ((hh _ h.pc).mp he).2.1 rfl
  have ha : a ∉ changed q f w := fun he => h.apart ((hh _ h.ac).mp he).1
  have hi := h.part h.pc (orbit_mem.mpr hr)
  by_contra! hne
  have hm := (hh _ hi).mpr ⟨hr,hne⟩
  have := h.third _ hp ha _ hm (h.all i hi)
  omega

lemma triangleChecked (hn : Stuck G F p a) : F.Adj x b := by
  obtain ⟨i,j,hne,he,hf⟩ := h.two_neighbours (h.red _ _ u.cut.symm)
  have h₁ := (h.threeChecked u hn (u.cut.reachable.trans he.reachable))
  have h₂ := (h.threeChecked u hn (u.cut.reachable.trans hf.reachable))
  have := he.ne
  have := hf.ne
  have hh : i = b ∨ j = b := by grind
  exact hh.elim (fun e => e ▸ he) (fun e => e ▸ hf)

omit u

lemma isolatedChecked (hn : Stuck G F p a) (u : Pick F p x b) : ¬ (G \ F).Reachable x b := by
  intro hr
  let S := orbit (G \ F) x
  have cx := h.red _ _ u.cut.symm
  have cb := h.red _ _ u.keep.symm
  have hx : x ∈ S := orbit_mem.mpr .rfl
  have hb : b ∈ S := orbit_mem.mpr hr
  have only (i) (hi : i ∈ C) (hm : i ∈ S) : i = x ∨ i = b :=
    h.only cx cb u.ne hr hi (orbit_mem.mp hm)
  have hp : p ∉ S := fun hm => (only p h.pc hm).elim u.cut.ne u.keep.ne
  have ha : a ∉ S := fun hm => (only a h.ac hm).elim (h.not_a u.cut).symm (h.not_a u.keep).symm
  have he (i) (hi : i ∈ S) (j) (hj : j ∈ Sᶜ) (hij : G.Adj i j) : F.Adj i j := by
    by_contra hh
    exact mem_compl.mp hj (orbit_mem.mpr ((orbit_mem.mp hi).trans
      (show (G \ F).Adj i j from ⟨hij,hh⟩).reachable))
  have row (i) (hi : i ∈ S) (ci : i ∈ C) (j) (hj : j ∈ S) (hij : F.Adj i j) :
      ∑ k ∈ Sᶜ, m G i k ≤ 1 := by
    have ht : Sᶜ.filter (G.Adj i) ⊆ (neigh F i).erase j := by
      intro k hk
      obtain ⟨hk,he'⟩ := mem_filter.mp hk
      exact mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj (mem_compl.mp hk)).symm,
        mem_neigh.mpr (he _ hi _ hk he')⟩
    have hl := card_le_card ht
    rw [card_filter,card_erase_of_mem (mem_neigh.mpr hij),h.two _ ci] at hl
    exact hl
  have h₃ := h.third S hp ha _ hx (h.all _ cx)
  suffices d G S ≤ 2 by omega
  have hs : ({x,b} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hb)
  rw [Shore.d,cut,← sum_subset hs]
  · have tri := h.triangleChecked u hn
    rw [sum_pair u.ne]
    exact Nat.add_le_add (row x hx cx b hb tri) (row b hb cb x hx tri.symm)
  intro i hi hh
  apply sum_eq_zero
  intro j hj
  exact ite_eq_right fun e => hh (by simpa using only _ (h.red _ _ (he _ hi _ hj e)) hi)

lemma pairedChecked (hn : Stuck G F p a) (u : Pick F p x b) (v : Pick F a y c) :
    (G \ F).Reachable x y ∨ (G \ F).Reachable x c := by
  have cx := h.red _ _ u.cut.symm
  obtain ⟨i,hi,hix,hr⟩ := h.partner cx
  have hx : ¬ (G \ F).Reachable p x := fun hh =>
    (h.only h.pc h.ac h.distinct (h.matchedChecked hn) cx hh).elim u.cut.ne.symm (h.not_a u.cut)
  rcases h.cover i hi with hr'|hr'
  · rcases h.threeChecked u hn hr' with rfl|rfl|rfl
    · exact (hx hr.symm).elim
    · exact (hix rfl).elim
    exact (h.isolatedChecked hn u hr).elim
  rcases h.rev.threeChecked v hn.flip hr' with rfl|rfl|rfl
  · exact (hx ((h.matchedChecked hn).trans hr.symm)).elim
  · exact Or.inl hr
  exact Or.inr hr

lemma orderChecked (hn : Stuck G F p a) (u : Pick F p x b) :
    ∃ y c, Pick F a y c ∧ (G \ F).Reachable x y ∧ (G \ F).Reachable b c := by
  obtain ⟨y,c,v,_⟩ := h.rev.choose
  have h₁ := h.pairedChecked hn u v
  have h₂ := h.pairedChecked hn u.swap v
  rcases h₁ with h₁|h₁
  · exact ⟨y,c,v,h₁,h₂.resolve_left (fun e => h.isolatedChecked hn u (h₁.trans e.symm))⟩
  exact ⟨c,y,v.swap,h₁,h₂.resolve_right (fun e => h.isolatedChecked hn u (h₁.trans e.symm))⟩

theorem prism_of_tests (hn : Stuck G F p a) :
    ∃ (x b y c : V) (P : G.Walk p a) (Q : G.Walk x y) (R : G.Walk b c),
      Prism.Frame P Q R ∧ (P.support ++ Q.support ++ R.support).Nodup ∧
      (∀ i, i ∈ P.support ↔ (G \ F).Reachable p i) ∧
      (∀ i, i ∈ Q.support ↔ (G \ F).Reachable x i) ∧
      (∀ i, i ∈ R.support ↔ (G \ F).Reachable b i) := by
  obtain ⟨x,b,u,_⟩ := h.choose
  obtain ⟨y,c,v,hxy,hbc⟩ := h.orderChecked hn u
  have hpa := h.matchedChecked hn
  have h₁ := h.diff u.cut v.cut
  have h₂ := h.diff u.keep v.keep
  have cx := h.red _ _ u.cut.symm
  have cb := h.red _ _ u.keep.symm
  have cy := h.red _ _ v.cut.symm
  have cc := h.red _ _ v.keep.symm
  obtain ⟨P,hP,sP⟩ := h.walk h.pc h.ac h.distinct hpa
  obtain ⟨Q,hQ,sQ⟩ := h.walk cx cy h₁ hxy
  obtain ⟨R,hR,sR⟩ := h.walk cb cc h₂ hbc
  have hframe : Prism.Frame P Q R := by
    refine ⟨h.host u.cut,h.host u.keep,h.host (h.triangleChecked u hn),h.host v.cut,h.host v.keep,
      h.host (h.rev.triangleChecked v hn.flip),h.distinct,h₁,h₂,?_⟩
    intro i
    rw [sP,sQ,sR]
    obtain ⟨j,hj,hr⟩ := h.touches i
    rcases h.cover _ hj with he|he
    · rcases h.threeChecked u hn he with rfl|rfl|rfl
      · exact Or.inl hr.symm
      · exact Or.inr (Or.inl hr.symm)
      exact Or.inr (Or.inr hr.symm)
    rcases h.rev.threeChecked v hn.flip he with rfl|rfl|rfl
    · exact Or.inl (hpa.trans hr.symm)
    · exact Or.inr (Or.inl (hxy.trans hr.symm))
    exact Or.inr (Or.inr (hbc.trans hr.symm))
  have no (i) (hi : i ∈ C) (he : F.Adj p i) : ¬ (G \ F).Reachable p i :=
    fun hr => (h.only h.pc h.ac h.distinct hpa hi hr).elim he.ne.symm (h.not_a he)
  have nd : (P.support ++ Q.support ++ R.support).Nodup := by
    rw [List.nodup_append,List.nodup_append]
    refine ⟨⟨hP,hQ,?_⟩,hR,?_⟩
    · intro i hi j hj e
      subst j
      exact no _ cx u.cut (((sP _).mp hi).trans ((sQ _).mp hj).symm)
    intro i hi j hj e
    subst j
    rcases List.mem_append.mp hi with hi|hi
    · exact no _ cb u.keep (((sP _).mp hi).trans ((sR _).mp hj).symm)
    exact h.isolatedChecked hn u (((sQ _).mp hi).trans ((sR _).mp hj).symm)
  exact ⟨_,_,_,_,P,Q,R,hframe,nd,sP,sQ,sR⟩

end Gap.Adaptive.TwoRings
