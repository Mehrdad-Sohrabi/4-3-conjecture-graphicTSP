import Gap.EarGuardRequests

/-! # A block step retaining and crediting every visible prescribed edge -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {M : SimpleGraph V} {f : V → V} {Z : Rail L M}

def Records (Z : Rail L M) (R : Rims L) (F : Finset E) (g : V → ℕ) (T U : Finset V) :=
  ∀ x ∈ U, ∀ y, (y ∈ U ∨ y ∉ T) → M.Adj x y → Recorded Z R F g x y

def Protects (Z : Rail L M) (A : V → Prop) (R : Rims L) (K T U : Finset V)
    (B : Finset E) (old new : Requests V E) :=
  ∀ (F J : Finset E), Prior L T F → Run M A R (T \ U) new J → B ⊆ F → J ⊆ F →
    ∃ g : V → ℕ, ∀ r : V → ℕ, (∀ i ∈ U, ∀ j ∈ U, (r i < r j ↔ g i < g j)) →
      (∀ i ∈ U, ∀ j ∉ T, r j < r i) →
        Sorted M A R F K (old K) r U B ∧ Records Z R F r T U

theorem guard_stage (Z : Rail L M) (hl : ∀ e, L.a e ≠ L.b e) (hm : M ≤ graph L)
    (ha : Forest.Acyclic M) (hA : ∀ i j, M.Adj i j → A i)
    (hk : Private (graph L) Tᶜ K) (hr : Request L K (old K))
    (hR : ∀ x ∈ K, Adequate (R x)) (ht : Parents L M T)
    (hy : ∃ y, y ∉ T) (ho : Compatible R old) :
    ∃ U F new, Stage M A R K U F old new ∧ Parents L M (T \ U) ∧
      Compatible R new ∧ Protects Z A R K T U F old new := by
  obtain ⟨D,f,h⟩ := block L K
  by_cases hm' : ∃ x : ↥D, A x.val
  · obtain ⟨z,hz⟩ := hm'
    obtain ⟨r,hr',hc⟩ := ht.get hm hk hy
    obtain ⟨P,hP⟩ := load Z h hk.conn hl hr hr' hm ha hA z hz
    obtain ⟨W,J,instW,instJ,Y,⟨N⟩⟩ := protect Z R h hk.conn hl hr hP
    refine ⟨_,_,old,⟨Y.progress,Y.used_sub.trans h.sub,Y.within,Y.solid h.sub,Y.route h.sub,
      no_updates _ _ _,.tree Y h.sub⟩,ht.after hm hk h.toCollapse Y.used_sub
        (fun i hi j he => Y.mandatory ⟨i,hi⟩ (hA i j he)),ho,?_⟩
    intro F _ hp _ hb _
    refine ⟨Y.level,?_⟩
    intro g hi he
    have hd (e : Y.Index) : g (Y.stop e) < g (Y.start e) := by
      by_cases hw : Y.stop e ∈ K
      · exact (hi _ (Y.stop_used e hw) _ (Y.start_used e)).mpr (Y.descends e hw)
      exact he _ (Y.start_used _) _ (Y.early hk h.sub e hw)
    have hpg : Page Y R T F :=
      ⟨hb,hk,h.sub,hp,hy,hr'.1,fun hh => ⟨hc hh,ho K r ⟨⟨_,h.sub z.property⟩,hc hh⟩⟩⟩
    refine ⟨.tree Y h.sub hd,?_⟩
    intro x hx y hy hxy
    exact N.visible hpg hd ⟨x,Y.used_sub hx⟩ y
      (hy.imp (fun h => Y.used_sub h) (mt (fun h => hk.sub_compl h))) hxy (hA x y hxy)
  obtain ⟨U,B,new,hs,hu⟩ := clean (R:=R) h hl hk.conn hr hR
  obtain ⟨new',hs,ho⟩ := keep hs ho
  have hn (i) (hi : i ∈ D) : ¬ A i := fun h => hm' ⟨⟨i,hi⟩,h⟩
  have hst : Stage M A R K U B old new' :=
    ⟨hs.progress,hs.sub,hs.within,hs.solid,hs.route,hs.updates,.ear hs (fun i hi => hn i (hu hi))⟩
  refine ⟨_,_,_,hst,ht.after hm hk h.toCollapse hu
    (fun i hi j he => (hn i hi (hA i j he)).elim),ho,?_⟩
  intro F J hp hj hb hsub
  obtain ⟨g,hg⟩ := prepare hl hk hst hp hj hb hsub
  exact ⟨g,fun r hi he => ⟨hg r hi he,fun i hi j _ h => (hn _ (hu hi) (hA i j h)).elim⟩⟩

end Gap.Ear.Layer
