import Poly.MarkRep

/-! # Adding a specified path in the growth lemma

This is the constructive step of Ear.Sprout.Graft.more with the route
supplied as data. We keep the order of all old edges and the serial
orientation of the added route. -/
noncomputable section
namespace Poly.Layout.Mark
open Gap Gap.Ear Gap.Ear.Sprout Gap.Links Gap.Separation Finset
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {K D U A : Finset V} {B F : Finset E} {i x y z : V} {e : E} {g h r : V → ℕ}
  {allow : V → E → Prop} {f : V → V}

variable [Fintype V]
lemma graftAlong {C : Finset V} {J : Finset E} (M : Graft L K D A B r allow U F g)
    (hl : ∀ e, L.a e ≠ L.b e) (h : Block L K D f)
    (hi : i ∈ A) (hs : Open L B F g i) (ha : allow i e)
    (hj : L.joins e i x) (p : Path L K D U i x C J) :
    ∃ g', Graft L K D A B r allow (U ∪ C) (F ∪ insert e J) g' ∧
      Serial L (insert i C) (insert e J) g' ∧
      (∀ d ∈ F, ∀ v, Leads L g d v → Leads L g' d v) ∧ Leads L g' e i := by
  obtain ⟨h',hle,ht,hr⟩ := p.ordered (M.grows hi) M.sub h.sub hj hl hs.1 M.within
  have late (d) (hd : d ∈ F) (v) (hv : Leads L h' d v) : Leads L g d v := by
    obtain ⟨w,hw,hh⟩ := M.up d hd
    exact ((hr _ hd _ hh).unique hv) ▸ hh
  have in_old (d) (hd : d ∈ F) (v) (hv : Leads L h' d v) : v ∈ U := by
    obtain ⟨w,hw,hh⟩ := M.up d hd
    exact (hh.unique (late _ hd _ hv)) ▸ hw
  have active (d) (hd : d ∈ insert e J) (v) (hv : Leads L h' d v) :
      v ∈ insert i C := by
    obtain ⟨w,hw,hh⟩ := ht.bound _ hd
    exact (hh.unique hv) ▸ hw
  have eq (d) (hd : d ∈ insert e J) (v) (hv : Leads L h' d v) (hu : v ∈ U) :
      v = i ∧ d = e := by
    have hvi := (mem_insert.mp (active _ hd _ hv)).resolve_right (fun hm => (p.part _ hm).2.1 hu)
    subst v
    exact ⟨rfl,(ht.exits i (mem_insert_self _ _)).unique ⟨hd,hv⟩ ⟨mem_insert_self _ _,hle⟩⟩
  have apart (v) (d) (hd : d ∈ F) (hd' : d ∉ B) (hv : Leads L h' d v)
      (d') (hh : d' ∈ insert e J) (hv' : Leads L h' d' v) : False := by
    obtain ⟨rfl,_⟩ := eq _ hh _ hv' (in_old _ hd _ hv)
    exact hd' (hs.2 _ hd (late _ hd _ hv))
  refine ⟨h',⟨M.grows.trans subset_union_left,M.keeps.trans subset_union_left,
    union_subset M.sub (fun _ hm => (p.part _ hm).1),p.within (M.grows hi) hj M.within,
    p.solid (M.grows hi) M.sub h.sub hj M.solid,?_,?_,?_,?_,?_⟩,
    ht,hr,hle⟩
  · intro d hd
    rcases mem_union.mp hd with hd|hd
    · obtain ⟨v,hv,hh⟩ := M.up d hd
      exact ⟨v,mem_union_left _ hv,hr _ hd _ hh⟩
    obtain ⟨v,hv,hh⟩ := ht.bound _ hd
    exact ⟨v,(insert_subset (mem_union_left _ (M.grows hi)) subset_union_right) hv,hh⟩
  · exact fun d hd v hh => hr _ (M.keeps hd) _ (M.unchanged d hd v hh)
  · intro v hv d hd hn hh
    rcases mem_union.mp hd with hd|hd
    · exact M.valid v hv d hd hn (late _ hd _ hh)
    obtain ⟨rfl,rfl⟩ := eq _ hd _ hh (M.grows hv)
    exact ha
  · intro v d hd hn hh d' hd' hn' hh'
    rcases mem_union.mp hd with hd|hd <;> rcases mem_union.mp hd' with hd'|hd'
    · exact M.unique v d hd hn (late _ hd _ hh) d' hd' hn' (late _ hd' _ hh')
    · exact (apart _ _ hd hn hh _ hd' hh').elim
    · exact (apart _ _ hd' hn' hh' _ hd hh).elim
    exact (ht.exits _ (active _ hd _ hh)).unique ⟨hd,hh⟩ ⟨hd',hh'⟩
  intro v hv hn
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨d,hd,hh⟩ := M.remote _ hv hn
    exact ⟨d,mem_union_left _ hd,hr _ hd _ hh⟩
  obtain ⟨d,⟨hd,hh⟩,_⟩ := ht.exits v (mem_insert_of_mem hv)
  exact ⟨d,mem_union_right _ hd,hh⟩



end Poly.Layout.Mark
