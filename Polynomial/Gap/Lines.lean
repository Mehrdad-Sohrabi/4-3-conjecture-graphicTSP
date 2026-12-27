import Gap.TreeBound
import Gap.Forest
/-! # Charging the leaves of a rooted path or cycle

On each closed path component, at least two unit slots are vacant. On a
cycle, removing an edge at the chosen entry preserves connectivity, and a
rooted spanning branch then contributes at most one leaf.
-/
noncomputable section
open Finset
open scoped Classical
namespace Gap.Lines
open Slots
variable {V : Type} [Fintype V] [DecidableEq V] {F G : SimpleGraph V}
    {S : Finset V} {p : V → V} {r : V}

def kids (S : Finset V) (p : V → V) (v : V) := S.filter fun w => w ≠ v ∧ p w = v
def tips (S : Finset V) (p : V → V) := S.filter fun v => kids S p v = ∅

omit [Fintype V] in
theorem tips_bound (hr : r ∈ S) (hfix : p r = r)
    (hpar : ∀ v ∈ S, v ≠ r → p v ∈ S) (hdec : ∀ v ∈ S, v ≠ r → p v ≠ v)
    (hk : ∀ v ∈ S, v ≠ r → (kids S p v).card ≤ 1) :
    (tips S p).card ≤ max 1 (kids S p r).card := by
  have hc : (∑ v ∈ S, (kids S p v).card) + 1 = S.card := by
    have eq (v : V) : kids S p v = (S.erase r).filter (fun w => p w = v) := by
      ext w
      simp only [kids,mem_filter,mem_erase]
      by_cases h : w = r
      · subst w; simp [hfix]
      by_cases hw : w ∈ S
      · have := hdec _ hw h
        grind
      simp [hw]
    simp_rw [eq]
    rw [sum_card_fiberwise_eq_card_filter]
    have he : (S.erase r).filter (fun w => p w ∈ S) = S.erase r :=
      filter_true_of_mem (fun w hw => hpar w (mem_erase.mp hw).2 (mem_erase.mp hw).1)
    rw [he,card_erase_of_mem hr]
    have := card_pos.mpr (show S.Nonempty from ⟨_,hr⟩)
    omega
  have htot : (tips S p).card + (∑ v ∈ S, (kids S p v).card) =
      (S.card - 1) + ((if kids S p r = ∅ then 1 else 0) + (kids S p r).card) := by
    rw [tips,card_filter,← sum_add_distrib,← sum_erase_add _ _ hr]
    congr 1
    have loc (v : V) (hv : v ∈ S.erase r) :
        (if kids S p v = ∅ then 1 else 0) + (kids S p v).card = 1 := by
      have := hk v (mem_erase.mp hv).2 (mem_erase.mp hv).1
      simp only [← card_eq_zero]
      split <;> omega
    rw [sum_congr rfl loc,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hr]
  by_cases h : kids S p r = ∅
  · rw [ite_eq_left h,h,card_empty] at htot
    omega
  rw [ite_eq_right h] at htot
  omega

theorem internal_even (F : SimpleGraph V) (A : Finset V) :
    Even (∑ i ∈ A, (neigh F i ∩ A).card) := by
  let f := fun i => Fintype.equivFin V i
  let w := fun i j => if F.Adj i j ∧ f i < f j then 1 else (0:ℕ)
  have pair (i j : V) : (if F.Adj i j then 1 else (0:ℕ)) = w i j + w j i := by
    have hinj : Function.Injective f := (Fintype.equivFin V).injective
    rcases lt_trichotomy (f i) (f j) with h|h|h
    · simp [w,h,not_lt.mpr h.le]
    · rw [hinj h]; simp [w]
    · simp [w,h,not_lt.mpr h.le,F.adj_comm j i]
  have heq (i : V) : (neigh F i ∩ A).card = ∑ j ∈ A, (w i j + w j i) := by
    simp_rw [← pair i]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext; simp [and_comm]
  simp_rw [heq, sum_add_distrib]
  exact ⟨∑ i ∈ A, ∑ j ∈ A, w i j, by congr 1; exact sum_comm⟩

def breakAt (F : SimpleGraph V) (r v : V) : SimpleGraph V where
  Adj i j := F.Adj i j ∧ ¬(i = r ∧ j = v) ∧ ¬(i = v ∧ j = r)
  symm := ⟨fun _ _ h => ⟨h.1.symm,by grind⟩⟩
  loopless := ⟨fun i h => h.1.ne rfl⟩

theorem break_degree {v : V} (hv : v ∈ neigh F r) (hh : (neigh F r).card ≤ 2) :
    (neigh (breakAt F r v) r).card ≤ 1 := by
  have he : neigh (breakAt F r v) r ⊆ (neigh F r).erase v := by
    intro w hw
    have hx := mem_neigh.mp hw
    exact mem_erase.mpr ⟨fun e => hx.2.1 ⟨rfl,e⟩,mem_neigh.mpr hx.1⟩
  have := card_le_card he
  rw [card_erase_of_mem hv] at this
  omega

open Forest
variable {d : V → ℕ}

theorem branch_bound (h : Branch F S r p d) (hd : DegreeTwo F) :
    (tips S p).card ≤ max 1 (neigh F r).card := by
  have hs (v : V) : kids S p v ⊆ neigh F v := by
    intro w hw
    obtain ⟨hw,hwv,hp⟩ := mem_filter.mp hw
    have hr : w ≠ r := by rintro rfl; exact hwv (h.fixed.symm.trans hp)
    exact mem_neigh.mpr (hp ▸ (h.edge w hw hr).symm)
  apply le_trans _ (max_le_max (le_refl 1) (card_le_card (hs r)))
  apply tips_bound h.root h.fixed h.parent (fun i hi hr => (h.edge i hi hr).ne.symm)
  intro v hv hvr
  have hx : kids S p v ⊆ (neigh F v).erase (p v) := by
    intro w hw
    refine mem_erase.mpr ⟨?_,hs v hw⟩
    intro he
    subst w
    obtain ⟨hp,hn,he⟩ := mem_filter.mp hw
    have hr : p v ≠ r := by
      intro ee
      rw [ee,h.fixed] at he
      exact hvr he.symm
    have ht := h.lower _ hp hr
    rw [he] at ht
    exact ht.not_ge (h.lower _ hv hvr).le
  have := card_le_card hx
  rw [card_erase_of_mem (mem_neigh.mpr (h.edge v hv hvr))] at this
  have := hd v
  omega

theorem reconnect {v : V} (hr : r ∈ S) (hv : v ∈ neigh F r)
    (h : Forest.Closed (breakAt F r v) S) (hd : ∀ i ∈ S, (neigh F i).card = 2) :
    Forest.Closed F S := by
  suffices v ∈ S by
    intro i hi j hij
    by_contra hn
    exact hn (h _ hi _ ⟨hij,fun e => hn (e.2.symm ▸ this),fun e => hn (e.2.symm ▸ hr)⟩)
  by_contra ho
  have h1 : neigh F r ∩ S = (neigh F r).erase v := by
    ext i
    constructor
    · intro hi
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_inter.mp hi).2 ho,(mem_inter.mp hi).1⟩
    · intro hi
      obtain ⟨hn,hi⟩ := mem_erase.mp hi
      exact mem_inter.mpr ⟨hi,h _ hr _ ⟨mem_neigh.mp hi,fun e => hn e.2,fun e => ho (e.1 ▸ hr)⟩⟩
  have h2 (i : V) (hi : i ∈ S.erase r) : (neigh F i ∩ S).card = 2 := by
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    have hs : neigh F i ⊆ S := fun j hj =>
      h i hi j ⟨mem_neigh.mp hj, fun e => hn e.1,fun e => ho (e.1 ▸ hi)⟩
    rw [inter_eq_left.mpr hs,hd i hi]
  have := internal_even F S
  rw [← sum_erase_add _ _ hr,h1,card_erase_of_mem hv,hd _ hr,sum_congr rfl h2,
    sum_const,smul_eq_mul,Nat.even_iff] at this
  omega

def Charge (F : SimpleGraph V) (w : V → ℕ) : Prop :=
  (∀ v, 2 - (neigh F v).card ≤ w v) ∧
  ∀ A : Finset V, A.Nonempty → Forest.Closed F A → (∀ i ∈ A, (neigh F i).card = 2) →
    1 ≤ ∑ i ∈ A, w i

theorem path_price {w : V → ℕ} (hd : DegreeTwo F) (hw : Charge F w)
    (hc : Forest.Closed F S) (ho : ¬ ∀ i ∈ S, (neigh F i).card = 2) : 2 ≤ ∑ i ∈ S, w i := by
  have h : Even (∑ i ∈ S, (neigh F i).card) := by
    have he (i : V) (hi : i ∈ S) : neigh F i ∩ S = neigh F i :=
      inter_eq_left.mpr (fun j hj => hc i hi j (mem_neigh.mp hj))
    have ht := internal_even F S
    rw [sum_congr (s₂:=S) rfl (fun i hi => congrArg card (he i hi))] at ht
    exact ht
  push Not at ho
  obtain ⟨i,hi,ho⟩ := ho
  have hlt : ∑ i ∈ S, (neigh F i).card < ∑ _ ∈ S, (2 : ℕ) := by
    exact sum_lt_sum (fun i _ => hd i) ⟨i,hi,lt_of_le_of_ne (hd i) ho⟩
  have hle : (∑ _ ∈ S, (2 : ℕ)) ≤ (∑ i ∈ S, (neigh F i).card) + ∑ i ∈ S, w i := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by have := hw.1 i; omega
  rw [sum_const,smul_eq_mul] at hlt hle
  obtain ⟨k,hk⟩ := h
  omega

theorem next_branch {w : V → ℕ} (hd : DegreeTwo F) (hw : Charge F w)
    (hS : Forest.Closed F S) (hr : r ∉ S) :
    ∃ A : Finset V, Disjoint S A ∧ Forest.Closed F A ∧
      ∃ p d, Branch F A r p d ∧ (tips A p).card ≤ ∑ i ∈ A, w i := by
  obtain ⟨A,hdis,hc,p,d,h⟩ := component hS hr
  by_cases hfull : ∀ i ∈ A, (neigh F i).card = 2
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (neigh F r).card by rw [hfull r h.root]; decide)
    let H := breakAt F r v
    have he : H ≤ F := fun _ _ he => he.1
    have hc' : Forest.Closed H Aᶜ := by
      intro i hi j hij
      exact mem_compl.mpr fun hj => mem_compl.mp hi (hc j hj i (he hij).symm)
    obtain ⟨B,hdis',hcB,q,e,hb⟩ := component hc' (show r ∉ Aᶜ by simpa using h.root)
    have sub : B ⊆ A := fun i hi => by
      by_contra hnot
      exact disjoint_left.mp hdis' (mem_compl.mpr hnot) hi
    have hdeg (i : V) (hi : i ∈ B) := hfull i (sub hi)
    have hclose := reconnect hb.root hv hcB hdeg
    have hd' : DegreeTwo H := fun i => (card_le_card (show neigh H i ⊆ neigh F i from
      fun _ hij => mem_neigh.mpr (he (mem_neigh.mp hij)))).trans (hd i)
    exact ⟨B,hdis.mono_right sub,hclose,q,e,hb.mono he,(branch_bound hb hd').trans
      ((max_le le_rfl (break_degree hv (hd r))).trans (hw.2 B ⟨r,hb.root⟩ hclose hdeg))⟩
  · exact ⟨A,hdis,hc,p,d,h,(branch_bound h hd).trans
      ((max_le (by decide : 1 ≤ 2) (hd r)).trans (path_price hd hw hc hfull))⟩

omit [Fintype V] in
theorem tips_join {A : Finset V} {q Q : V → V} {v : V}
    (hq : q v = v) (hs : ∀ i ∈ S, Q i = p i) (ha : ∀ i ∈ A, i ≠ v → Q i = q i) :
    (tips (S ∪ A) Q).card ≤ (tips S p).card + (tips A q).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨hmem,hkids⟩ := mem_filter.mp hi
  have hx (j : V) (hj : j ∈ S ∪ A) (hne : j ≠ i) (hQ : Q j = i) : False :=
    (eq_empty_iff_forall_notMem.mp hkids j) (mem_filter.mpr ⟨hj,hne,hQ⟩)
  rcases mem_union.mp hmem with h|h
  · refine mem_union_left _ (mem_filter.mpr ⟨h,eq_empty_of_forall_notMem ?_⟩)
    intro j hj
    obtain ⟨hj,hne,hp⟩ := mem_filter.mp hj
    exact hx j (mem_union_left _ hj) hne ((hs j hj).trans hp)
  · refine mem_union_right _ (mem_filter.mpr ⟨h,eq_empty_of_forall_notMem ?_⟩)
    intro j hj
    obtain ⟨hj,hne,hp⟩ := mem_filter.mp hj
    have hn : j ≠ v := by rintro rfl; exact hne (hq.symm.trans hp)
    exact hx j (mem_union_right _ hj) hne ((ha j hj hn).trans hp)

theorem tree {w : V → ℕ} (hg : G.Connected) (hf : F ≤ G) (hd : DegreeTwo F)
    (hw : Charge F w) (r : V) : ∃ T : Rooted G, T.r = r ∧ T.count ≤ ∑ i, w i := by
  let P := fun A => Forest.Closed F A ∧
    ∃ p d, Branch G A r p d ∧ (tips A p).card ≤ ∑ i ∈ A, w i
  obtain ⟨S,_,hc,p,d,h,hb⟩ := next_branch hd hw
    (S:=∅) (by intro i hi; contradiction) (notMem_empty r)
  obtain ⟨A,⟨ha,q,e,hq,hprice⟩,hmax⟩ :=
    Numbering.maximal_set P ⟨S,hc,p,d,h.mono hf,hb⟩
  have hall : A = univ := by
    by_contra he
    obtain ⟨u,hu,v,hv,huv⟩ := crossing hg hq.root he
    obtain ⟨B,hdis,hcB,b,g,hg',hcost⟩ := next_branch hd hw ha hv
    obtain ⟨Q,D,hQ,h₁,_,h₂⟩ := hq.join (hg'.mono hf) hdis hu huv
    have hnew : P (A ∪ B) := by
      refine ⟨?_,Q,D,hQ,?_⟩
      · intro i hi j hij
        exact (mem_union.mp hi).elim (fun h => mem_union_left _ (ha _ h _ hij))
          (fun h => mem_union_right _ (hcB _ h _ hij))
      rw [sum_union hdis]
      exact (tips_join hg'.fixed h₁ h₂).trans (Nat.add_le_add hprice hcost)
    have := hmax _ hnew
    rw [card_union_of_disjoint hdis] at this
    have := card_pos.mpr (show B.Nonempty from ⟨v,hg'.root⟩)
    omega
  subst A
  refine ⟨⟨q,r,e,hq.fixed,fun i => hq.lower i (mem_univ _),fun i => hq.edge i (mem_univ _)⟩,rfl,?_⟩
  apply le_trans _ hprice
  apply card_le_card
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,eq_empty_of_forall_notMem ?_⟩
  intro j hj
  change v ∈ leaves q r at hv
  simp only [leaves, mem_filter] at hv
  exact hv.2.2 ⟨j,(mem_filter.mp hj).2⟩

end Gap.Lines
