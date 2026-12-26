import Gap.EarSproutSorted

/-! # A block step retaining and crediting every visible prescribed edge -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation
open Layer (Rail Records Detail Parents Compatible retain faces_out loadTrunk protect Page clean keep Logged)
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {Q : V → E → Prop} {M : SimpleGraph V} {f : V → V} {Z : Rail L M}

def TrunkStep (Q : V → E → Prop) (o : V) (Z : Rail L M) (A : V → Prop) (R : Rims L) (K T U : Finset V)
    (B : Finset E) (old new : Requests V E) :=
  ∀ (F J : Finset E), Prior L T F → Run L (T \ U) new J → B ⊆ F → J ⊆ F →
    ∃ g : V → ℕ, ∀ r : V → ℕ, (∀ i ∈ U, ∀ j ∈ U, (r i < r j ↔ g i < g j)) →
      (∀ i ∈ U, ∀ j ∉ T, r j < r i) →
        Sorted Q M A R F K (old K) r U B ∧ Records Z R F r T U ∧ ∀ i ∈ U, Detail Z o F r i

theorem trunk_stage {o : V} (Z : Rail L M) (hl : ∀ e, L.a e ≠ L.b e) (hm : M ≤ graph L)
    (ha : Forest.Acyclic M) (h₀ : o ∉ T) (hprev : Prior L T univ)
    (hk : Private (graph L) Tᶜ K) (hr : Request L K (old K))
    (hR : ∀ x ∈ K, Adequate (R x)) (ht : Parents L M T)
    (hy : ∃ y, y ∉ T) (ho : Compatible R old) :
    ∃ U F new, Stage L K U F old new ∧ Parents L M (T \ U) ∧
      Compatible R new ∧ TrunkStep Q o Z (retain L M A o) R K T U F old new := by
  obtain ⟨D,f,h⟩ := block L K
  have hA (i) (hi : i ∈ D) (j) (hj : j ∈ D ∨ j ∉ K) (he : M.Adj i j) :
      retain L M A o i := .inr ⟨j,he,faces_out hk h hprev h₀ ⟨i,hi⟩ j (hm he) hj⟩
  by_cases hm' : ∃ x : ↥D, retain L M A o x.val
  · obtain ⟨z,hz⟩ := hm'
    obtain ⟨r,hr',hc⟩ := ht.get hm hk hy
    obtain ⟨P,hP⟩ := loadTrunk Z h hk.conn hl hr hr' hm ha (fun i hi j hj => hA i hi j (.inl hj)) z hz
    obtain ⟨W,J,instW,instJ,Y,⟨N⟩⟩ := protect Z R h hk.conn hl hr hP
    obtain ⟨U,B,r₀,G,H⟩ := Sprout.extend Y R Q h
    refine ⟨_,_,old,⟨Y.progress.mono G.grows,G.sub.trans h.sub,G.within,G.solid,
      (Y.route h.sub).mono G.keeps,no_updates _ _ _⟩,ht.afterTrunk hm hk h.toCollapse G.sub
        (fun i hi j hj he => G.grows (Y.mandatory ⟨i,hi⟩ (hA i hi j hj he))),ho,?_⟩
    intro F _ hp _ hb _
    refine ⟨r₀,?_⟩
    intro g hi he
    obtain ⟨G',H'⟩ := transport G H hk h.sub hi he
    have hd := original G' h.sub
    have hpg : Page Y R T F :=
      ⟨G.keeps.trans hb,hk,h.sub,hp,hy,hr'.1,fun hh => ⟨hc hh,ho K r ⟨⟨_,h.sub z.property⟩,hc hh⟩⟩⟩
    refine ⟨.tree Y h hR G' H',?_,?_⟩
    · intro x hx y hy hxy
      have hy' : y ∈ D ∨ y ∉ K := hy.imp (fun h => G.sub h) (mt (fun h => hk.sub_compl h))
      exact N.visible hpg hd ⟨x,G.sub hx⟩ y hy' hxy (hA x (G.sub hx) y hy' hxy)
    intro i hi
    by_cases h₁ : retain L M A o i
    · exact N.audit hpg hd h₀ h hm ⟨i,G.sub hi⟩ h₁
    exact .inr fun j hj hf => (h₁ (.inr ⟨j,hj,hf⟩)).elim
  obtain ⟨U,B,new,hs,hu⟩ := clean (R:=R) h hl hk.conn hr hR
  obtain ⟨new',hs,ho⟩ := keep hs ho
  have hn (i) (hi : i ∈ D) : ¬ retain L M A o i := fun h => hm' ⟨⟨i,hi⟩,h⟩
  have hst : Stage L K U B old new' :=
    ⟨hs.progress,hs.sub,hs.within,hs.solid,hs.route,hs.updates⟩
  refine ⟨_,_,_,hst,ht.afterTrunk hm hk h.toCollapse hu
    (fun i hi j hj he => (hn i hi (hA i hi j hj he)).elim),ho,?_⟩
  intro F J hp hj hb hsub
  obtain ⟨g,hg⟩ := prepare (Q:=Q) (M:=M) hl hk hst hs (fun i hi => hn i (hu hi)) hp hj hb hsub
  refine ⟨g,fun r hi he => ⟨hg r hi he,?_,?_⟩⟩
  · intro i hi j hj he
    exact (hn _ (hu hi) (hA i (hu hi) j
      (hj.imp (fun h => hu h) (mt (fun h => hk.sub_compl h))) he)).elim
  intro i hi
  exact .inr fun j hj hf => (hn _ (hu hi) (.inr ⟨j,hj,hf⟩)).elim

structure Traced (Q : V → E → Prop) (o : V) (Z : Rail L M) (A : V → Prop) (R : Rims L) (T : Finset V)
    (old : Requests V E) (J : Finset E) : Prop where
  run : Run L T old J
  order : ∀ F, Prior L T F → J ⊆ F → ∀ init : V → ℕ,
    ∃ g : V → ℕ, (∀ i ∉ T, g i = init i) ∧ Ordered Q M A R F g T old J ∧ Logged Z R F g T ∧ ∀ i ∈ T, Detail Z o F g i

lemma Traced.next {o : V} (hk : Private (graph L) Tᶜ K)
    (hs : Stage L K U B old new) (hP : TrunkStep Q o Z A R K T U B old new)
    (h : Traced Q o Z A R (T \ U) new J) : Traced Q o Z A R T old (B ∪ J) := by
  refine ⟨.next hk hs h.run,?_⟩
  intro F hp hsub init
  have hb := subset_union_left.trans hsub
  have hj := subset_union_right.trans hsub
  obtain ⟨g,hg⟩ := hP F J hp h.run hb hj
  let m := univ.sup init + 1
  let f (i) := if i ∈ U then m + g i else init i
  obtain ⟨r,hr,ht,hlog,ha⟩ := h.order F (advance hp hk hs hb) hj f
  have hi (i) (h : i ∉ T) : r i = init i := by
    rw [hr _ (by simp [h])]
    exact ite_eq_right (mt (fun hm => hk.sub_compl (hs.sub hm)) h)
  have hu (i) (h : i ∈ U) : r i = m + g i := by
    rw [hr _ (by simp [h])]
    exact ite_eq_left h
  have prior (i) (h : i ∈ U) (j) (hj : j ∉ T) : r j < r i := by
    rw [hu _ h,hi _ hj]
    have hj' : init j ≤ univ.sup init := le_sup (s:=univ) (f:=init) (mem_univ j)
    unfold m
    omega
  obtain ⟨hs',hrec,ha'⟩ := hg r (fun i h j hj => by simp [hu i h,hu j hj]) prior
  refine ⟨r,hi,.next hk hs hs' prior (Run.disjoint hk hs h.run) ht,?_⟩
  constructor
  case right =>
    intro i hi
    by_cases h : i ∈ U
    · exact ha' _ h
    exact ha _ (mem_sdiff.mpr ⟨hi,h⟩)
  intro x hx y he
  by_cases h₁ : x ∈ U
  · by_cases h₂ : y ∈ T \ U
    · exact (hlog y h₂ x he.symm).symm
    exact hrec x h₁ y (by simp only [mem_sdiff] at h₂;tauto) he
  exact hlog _ (mem_sdiff.mpr ⟨hx,h₁⟩) _ he

theorem trunk_run {o : V} (Z : Rail L M) (hm : M ≤ graph L) (ha : Forest.Acyclic M)
    (h₀ : o ∉ T) (hprev : Prior L T univ)
    (ht : Parents L M T) (hl : ∀ e, L.a e ≠ L.b e) (hr : Valid L T old)
    (hR : ∀ x ∈ T, Adequate (R x)) (hy : ∃ y, y ∉ T) (ho : Compatible R old) :
    ∃ F, Traced Q o Z (retain L M A o) R T old F := by
  induction T using Finset.strongInductionOn generalizing old with
  | _ T ih =>
    rcases eq_empty_or_nonempty T with h|⟨i,hi⟩
    · subst T
      exact ⟨_,.done _,fun _ _ _ init => ⟨init,fun _ _ => rfl,.done _,by simp [Logged]⟩⟩
    obtain ⟨K,hi',hk⟩ := component (A:=Tᶜ) (x:=i) (by simp [hi]) (graph L)
    obtain ⟨U,F,new,hs,ht',ho',hP⟩ := trunk_stage (A:=A) (Q:=Q) Z hl hm ha h₀ hprev hk (hr _ hk.sub_compl ⟨i,hi'⟩)
      (fun _ h => hR _ (hk.sub_compl h)) ht hy ho
    have hlt : T \ U ⊂ T := by
      obtain ⟨u,hu⟩ := hs.progress
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hk.sub_compl (hs.sub hu)))).2 hu⟩
    have hv : Valid L (T \ U) new := by
      intro H hh hn
      rcases hs.updates H with he|hh'
      · rw [← he]
        exact hr _ (hh.trans sdiff_subset) hn
      exact hh'.2
    obtain ⟨y,hy⟩ := hy
    obtain ⟨J,hJ⟩ := ih _ hlt (fun h => h₀ (mem_sdiff.mp h).1) (advance hprev hk hs (subset_univ _)) ht' hv (fun _ h => hR _ (mem_sdiff.mp h).1) ⟨y,by simp [hy]⟩ ho'
    exact ⟨_,.next hk hs hP hJ⟩

end Gap.Ear.Sprout
