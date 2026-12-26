import Gap.EarOdd

/-! # One step of ordinary attachment

Every step is either a course with its central price alternative,
or a three-spoke attachment at a singleton. A private prescription,
when made, is stored in the requests for the rest of the construction.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K D H U : Finset V}
  {q : V} {side : E → Bool} {F : Finset E} {f : V → V} {R : Rims L} {old new : Requests V E}

def Spokes (L : Ends V E) (q : V) (R : Rim L q) (F : Finset E) :=
  F.card = 3 ∧ (F.image R.port).card = 3 ∧ ∀ e ∈ F, L.a e = q ∨ L.b e = q

variable [Fintype E]

omit [Fintype E] [DecidableEq V] in
lemma singleton_route (e d : E)
    (he : boundary L {q} e) (hd : boundary L {q} d)
    (hs : side e = true) (ht : side d = false) (he' : e ∈ F) (hd' : d ∈ F) :
    RouteOut L {q} side F := by
  obtain ⟨i,hi,u,hu,ha⟩ := he
  obtain ⟨j,hj,v,hv,hb⟩ := hd
  exact ⟨_,he',_,hd',hs,ht,_,hi,_,hj,_,hu,_,hv,ha,hb,by rw [mem_singleton.mp hi,mem_singleton.mp hj];simp⟩

theorem spokes (hl : ∀ e, L.a e ≠ L.b e) (hr : Request L {q} side)
    (B : Rim L q) (ht : Three B) :
    ∃ F, Spokes L q B F ∧ Within L {q} {q} F ∧ Solid L {q} {q} F ∧ RouteOut L {q} side F := by
  let S := inc L.a L.b q
  have hs (e : E) : e ∈ S ↔ boundary L {q} e := by
    constructor
    · intro h
      rcases (mem_filter.mp h).2 with hh|hh
      · exact ⟨q,by simp,L.b e,by simpa [← hh] using (hl e).symm,.inl ⟨hh,rfl⟩⟩
      exact ⟨q,by simp,L.a e,by simpa [← hh] using hl e,.inr ⟨rfl,hh⟩⟩
    rintro ⟨i,hi,_,_,he⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [mem_singleton.mp hi] at he
    unfold Ends.joins at he
    tauto
  have opp : ∃ a ∈ S, ∃ b ∈ S, side a = true ∧ side b = false ∧ B.port a ≠ B.port b := by
    obtain ⟨a,ha,hta⟩ := hr true
    obtain ⟨b,hb,htb⟩ := hr false
    have ha' := (hs _).mpr ha
    have hb' := (hs _).mpr hb
    by_cases hn : B.port a = B.port b
    · obtain ⟨_,himg,hc'⟩ := exists_mem_notMem_of_card_lt_card (s := {B.port a}) (t := S.image B.port)
        (by rw [card_singleton,ht.2];decide)
      obtain ⟨c,hc,rfl⟩ := mem_image.mp himg
      have hn' := mt mem_singleton.mpr hc'
      cases hc'' : side c with
      | true => exact ⟨_,hc,_,hb',hc'',htb,by rwa [← hn]⟩
      | false => exact ⟨_,ha',_,hc,hta,hc'',Ne.symm hn'⟩
    exact ⟨_,ha',_,hb',hta,htb,hn⟩
  obtain ⟨a,ha,b,hb,hta,htb,hn⟩ := opp
  obtain ⟨_,himg,hc'⟩ := exists_mem_notMem_of_card_lt_card (s := {B.port a,B.port b})
    (t := S.image B.port) (by rw [ht.2];simp [hn])
  obtain ⟨c,hc,rfl⟩ := mem_image.mp himg
  simp only [mem_insert,mem_singleton,not_or] at hc'
  have hab : a ≠ b := fun h => hn (congrArg _ h)
  have hca : c ≠ a := fun h => hc'.1 (congrArg _ h)
  have hcb : c ≠ b := fun h => hc'.2 (congrArg _ h)
  let F : Finset E := {c,a,b}
  have sub : F ⊆ S := by simp [F,insert_subset_iff,hc,ha,hb]
  have hw : Within L {q} {q} F := by
    intro e he
    obtain ⟨i,hi,j,hj,h⟩ := (hs _).mp (sub he)
    exact ⟨_,hi,_,.inr hj,h⟩
  refine ⟨F,⟨by simp [F,hca,hcb,hab],by simp [F,hc'.1,hc'.2,hn],
    fun e he => (mem_filter.mp (sub he)).2⟩,hw,?_,
    singleton_route _ _ ((hs a).mp ha) ((hs b).mp hb) hta htb (by simp [F]) (by simp [F])⟩
  intro p d ho hp x hx y hy
  obtain ⟨e,he,hd⟩ : ∃ e ∈ F, e ≠ d := by
    by_cases h : a = d
    · exact ⟨b,by simp [F],by rwa [← h,ne_comm]⟩
    exact ⟨a,by simp [F],h⟩
  obtain ⟨i,hi,j,hj,he'⟩ := (hs _).mp (sub he)
  rw [mem_singleton.mp hx,← mem_singleton.mp hi]
  exact ((same_iff he' p).mp (hp _ he hd)).trans (ho _ hj _ hy)

inductive Choice (R : Rims L) (K : Finset V) (side : E → Bool) (new : Requests V E) :
    Finset V → Finset E → Prop
  | one {D : Finset V} {q : ↥D} (C : Course L K D side q) (hs : Single C (R q.val) new) :
      Choice R K side new C.used C.labels
  | two {D : Finset V} {q : ↥D} (C : Course L K D side q) (ht : Twin C R) :
      Choice R K side new C.used C.labels
  | three {q : V} {F : Finset E} (he : K = {q}) (ht : Three (R q)) (hf : Spokes L q (R q) F) :
      Choice R K side new K F

structure Step (R : Rims L) (K U : Finset V) (F : Finset E) (old new : Requests V E) : Prop where
  progress : U.Nonempty
  sub : U ⊆ K
  within : Within L K U F
  solid : Solid L K U F
  route : RouteOut L K (old K) F
  updates : Updates L K old new
  choice : Choice R K (old K) new U F

variable [Fintype V]

theorem step (hl : ∀ e, L.a e ≠ L.b e) (hk : Cohesive (graph L) K)
    (hr : Request L K (old K)) (hR : ∀ x ∈ K, Adequate (R x)) :
    ∃ U F new, Step R K U F old new := by
  obtain ⟨D,f,h⟩ := block L K
  by_cases hc : ∃ q : ↥D, Lucky K D q (R q.val)
  · obtain ⟨q,hc⟩ := hc
    obtain ⟨C,new,hu,hs⟩ := lucky_turn h hk hl hr (R q.val) (hR _ (h.sub q.property)) hc old
    exact ⟨_,_,new,⟨_,C.center⟩,C.used_sub.trans h.sub,C.within,C.solid,C.route,hu,.one C hs⟩
  obtain ⟨rfl,ht⟩ := unlucky h R hc
  by_cases hn : 1 < D.card
  · obtain ⟨q,C,hh⟩ := twin_turn h hk hl hr R ht hn
    exact ⟨_,_,old,⟨_,C.center⟩,C.used_sub,C.within,C.solid,C.route,no_updates _ _ _,.two C hh⟩
  have hp : 0 < D.card := by
    obtain ⟨_,⟨i,hi,_⟩,_⟩ := hr true
    exact card_pos.mpr ⟨_,hi⟩
  obtain ⟨q,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
  have hq := ht q (mem_singleton_self _)
  obtain ⟨F,hf,hw,hs,hh⟩ := spokes hl hr (R q) hq
  exact ⟨_,_,old,singleton_nonempty _,Subset.rfl,hw,hs,hh,no_updates _ _ _,.three rfl hq hf⟩

end Gap.Ear
