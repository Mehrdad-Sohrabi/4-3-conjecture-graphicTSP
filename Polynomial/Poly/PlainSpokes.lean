import Poly.PlainSingle

/-! # The singleton left after all single and double candidates fail

The pair from a feasible turn witnesses the required two sides of the
request. Adding a third incidence of a fresh port preserves its route
and the cut certificate, since every arc was central in this case.
-/
namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}
variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}


theorem promote {V E : Type} [DecidableEq V]
    {L : Links.Ends V E} {K D : Finset V} {q : ↥D} {side : E → Bool}
    {R : Rim L q.val} {a b c : Live L K D}
    (A : Course L K D side q) (h₁ : A.a = a) (h₂ : A.b = b)
    (hk : K = {q.val}) (ha : hits L q.val a.val) (hb : hits L q.val b.val)
    (hc : hits L q.val c.val) (hn : R.port a.val ≠ R.port b.val)
    (hd : R.port c.val ≠ R.port a.val ∧ R.port c.val ≠ R.port b.val) :
    let F := ({c.val,a.val,b.val} : Finset E)
    Spokes L q.val R F ∧ Within L K K F ∧ Solid L K K F ∧ RouteOut L K side F := by
  subst K
  subst a b
  intro F
  have hab : A.a.val ≠ A.b.val := fun h => hn (congrArg _ h)
  have hca : c.val ≠ A.a.val := fun h => hd.1 (congrArg _ h)
  have hcb : c.val ≠ A.b.val := fun h => hd.2 (congrArg _ h)
  have hs : ∀ e ∈ F, hits L q.val e := by
    intro e he
    simp only [F,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact hc
    · exact ha
    exact hb
  have ht : A.labels ⊆ F := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    have hx := A.sub (A.used_sub (A.tail_mem i))
    rw [mem_singleton,A.central] at hx
    rcases hx with h|h <;> simp [F,Course.edge,h]
  refine ⟨⟨by simp [F,hca,hcb,hab],by simp [F,hd.1,hd.2,hn],hs⟩,?_,?_,?_⟩
  · intro e he
    refine ⟨q.val,A.sub q.property,?_⟩
    rcases hs e he with h|h
    · exact ⟨L.b e,em _,.inl ⟨h,rfl⟩⟩
    exact ⟨L.a e,em _,.inr ⟨rfl,h⟩⟩
  · have hu : {q.val} ⊆ A.used := singleton_subset_iff.mpr A.center
    exact fun p d ho hp x hx => A.solid p d ho (fun e he => hp e (ht he)) x (hu hx)
  obtain ⟨e,he,d,hd,hs,ht',i,hi,j,hj,u,hu,v,hv,hiu,hjv,h⟩ := A.route
  exact ⟨e,ht he,d,ht hd,hs,ht',i,hi,j,hj,u,hu,v,hv,hiu,hjv,
    fun p hp => h p (fun z hz => hp z (ht hz))⟩

theorem third_hit {V E : Type} [DecidableEq V] [Fintype E]
    {L : Links.Ends V E} {K D : Finset V} {q : ↥D}
    {R : Rim L q.val} {a b : Live L K D} (hk : D = K) (ht : Three R)
    (hn : R.port a.val ≠ R.port b.val) :
    ∃ c : Live L K D, Spot q c ∧ R.port c.val ≠ R.port a.val ∧ R.port c.val ≠ R.port b.val := by
  subst K
  obtain ⟨_,himg,hc'⟩ := exists_mem_notMem_of_card_lt_card
    (s := {R.port a.val,R.port b.val}) (t := mainSites D D q R)
    (by rw [full_sites,ht.2];simp [hn])
  obtain ⟨c,hc,rfl⟩ := mem_image.mp himg
  exact ⟨c,(mem_filter.mp hc).2,by simpa only [mem_insert,mem_singleton,not_or] using hc'⟩

end Poly.Plain
