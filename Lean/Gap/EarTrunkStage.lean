import Gap.EarTrunkAudit

/-! # A block step retaining and crediting every visible prescribed edge -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {M : SimpleGraph V} {f : V → V} {Z : Rail L M}

def TrunkStep (o : V) (Z : Rail L M) (A : V → Prop) (R : Rims L) (K T U : Finset V)
    (B : Finset E) (old new : Requests V E) :=
  ∀ (F J : Finset E), Prior L T F → Run M A R (T \ U) new J → B ⊆ F → J ⊆ F →
    ∃ g : V → ℕ, ∀ r : V → ℕ, (∀ i ∈ U, ∀ j ∈ U, (r i < r j ↔ g i < g j)) →
      (∀ i ∈ U, ∀ j ∉ T, r j < r i) →
        Sorted M A R F K (old K) r U B ∧ Records Z R F r T U ∧ ∀ i ∈ U, Detail Z o F r i

theorem trunk_stage {o : V} (Z : Rail L M) (hl : ∀ e, L.a e ≠ L.b e) (hm : M ≤ graph L)
    (ha : Forest.Acyclic M) (h₀ : o ∉ T) (hprev : Prior L T univ)
    (hk : Private (graph L) Tᶜ K) (hr : Request L K (old K))
    (hR : ∀ x ∈ K, Adequate (R x)) (ht : Parents L M T)
    (hy : ∃ y, y ∉ T) (ho : Compatible R old) :
    ∃ U F new, Stage M (retain L M A o) R K U F old new ∧ Parents L M (T \ U) ∧
      Compatible R new ∧ TrunkStep o Z (retain L M A o) R K T U F old new := by
  obtain ⟨D,f,h⟩ := block L K
  have hA (i) (hi : i ∈ D) (j) (hj : j ∈ D ∨ j ∉ K) (he : M.Adj i j) :
      retain L M A o i := .inr ⟨j,he,faces_out hk h hprev h₀ ⟨i,hi⟩ j (hm he) hj⟩
  by_cases hm' : ∃ x : ↥D, retain L M A o x.val
  · obtain ⟨z,hz⟩ := hm'
    obtain ⟨r,hr',hc⟩ := ht.get hm hk hy
    obtain ⟨P,hP⟩ := loadTrunk Z h hk.conn hl hr hr' hm ha (fun i hi j hj => hA i hi j (.inl hj)) z hz
    obtain ⟨W,J,instW,instJ,Y,⟨N⟩⟩ := protect Z R h hk.conn hl hr hP
    refine ⟨_,_,old,⟨Y.progress,Y.used_sub.trans h.sub,Y.within,Y.solid h.sub,Y.route h.sub,
      no_updates _ _ _,.tree Y h.sub⟩,ht.afterTrunk hm hk h.toCollapse Y.used_sub
        (fun i hi j hj he => Y.mandatory ⟨i,hi⟩ (hA i hi j hj he)),ho,?_⟩
    intro F _ hp _ hb _
    refine ⟨Y.level,?_⟩
    intro g hi he
    have hd (e : Y.Index) : g (Y.stop e) < g (Y.start e) := by
      by_cases hw : Y.stop e ∈ K
      · exact (hi _ (Y.stop_used e hw) _ (Y.start_used e)).mpr (Y.descends e hw)
      exact he _ (Y.start_used _) _ (Y.early hk h.sub e hw)
    have hpg : Page Y R T F :=
      ⟨hb,hk,h.sub,hp,hy,hr'.1,fun hh => ⟨hc hh,ho K r ⟨⟨_,h.sub z.property⟩,hc hh⟩⟩⟩
    refine ⟨.tree Y h.sub hd,?_,?_⟩
    · intro x hx y hy hxy
      have hy' : y ∈ D ∨ y ∉ K := hy.imp (fun h => Y.used_sub h) (mt (fun h => hk.sub_compl h))
      exact N.visible hpg hd ⟨x,Y.used_sub hx⟩ y hy' hxy (hA x (Y.used_sub hx) y hy' hxy)
    intro i hi
    by_cases h₁ : retain L M A o i
    · exact N.audit hpg hd h₀ h hm ⟨i,Y.used_sub hi⟩ h₁
    exact .inr fun j hj hf => (h₁ (.inr ⟨j,hj,hf⟩)).elim
  obtain ⟨U,B,new,hs,hu⟩ := clean (R:=R) h hl hk.conn hr hR
  obtain ⟨new',hs,ho⟩ := keep hs ho
  have hn (i) (hi : i ∈ D) : ¬ retain L M A o i := fun h => hm' ⟨⟨i,hi⟩,h⟩
  have hst : Stage M (retain L M A o) R K U B old new' :=
    ⟨hs.progress,hs.sub,hs.within,hs.solid,hs.route,hs.updates,.ear hs (fun i hi => hn i (hu hi))⟩
  refine ⟨_,_,_,hst,ht.afterTrunk hm hk h.toCollapse hu
    (fun i hi j hj he => (hn i hi (hA i hi j hj he)).elim),ho,?_⟩
  intro F J hp hj hb hsub
  obtain ⟨g,hg⟩ := prepare hl hk hst hp hj hb hsub
  refine ⟨g,fun r hi he => ⟨hg r hi he,?_,?_⟩⟩
  · intro i hi j hj he
    exact (hn _ (hu hi) (hA i (hu hi) j
      (hj.imp (fun h => hu h) (mt (fun h => hk.sub_compl h))) he)).elim
  intro i hi
  exact .inr fun j hj hf => (hn _ (hu hi) (.inr ⟨j,hj,hf⟩)).elim

end Gap.Ear.Layer
