import Gap.EarSproutAdd

/-! # Maximal augmentation before continuing to the next block -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {K D U A : Finset V} {B F : Finset E} {i x y z : V} {e : E} {g h r : V → ℕ}
  {allow : V → E → Prop} {f : V → V}

structure Graft (L : Ends V E) (K D A : Finset V) (B : Finset E)
    (r : V → ℕ) (allow : V → E → Prop) (U : Finset V) (F : Finset E) (g : V → ℕ) : Prop where
  grows : A ⊆ U
  keeps : B ⊆ F
  sub : U ⊆ D
  within : Within L K U F
  solid : Solid L K U F
  up : ∀ d ∈ F, ∃ v ∈ U, Leads L g d v
  unchanged : ∀ d ∈ B, ∀ v, Leads L r d v → Leads L g d v
  valid : ∀ v ∈ A, ∀ d ∈ F, d ∉ B → Leads L g d v → allow v d
  unique : ∀ v, ∀ d ∈ F, d ∉ B → Leads L g d v →
    ∀ e ∈ F, e ∉ B → Leads L g e v → d = e
  remote : ∀ v ∈ U, v ∉ A → ∃ d ∈ F, Leads L g d v

def Open (L : Ends V E) (B F : Finset E) (g : V → ℕ) (i : V) :=
  SourceAt L F g i ∧ ∀ d ∈ F, Leads L g d i → d ∈ B

def Done (L : Ends V E) (K D A : Finset V) (B : Finset E)
    (allow : V → E → Prop) (F : Finset E) (g : V → ℕ) :=
  ∀ i ∈ A, Open L B F g i → ∀ e ∉ B, allow i e → ∀ x, L.joins e i x → ¬(x ∈ D ∨ x ∉ K)

variable [Fintype V]
lemma Graft.more (M : Graft L K D A B r allow U F g)
    (hl : ∀ e, L.a e ≠ L.b e) (h : Block L K D f)
    (hi : i ∈ A) (hs : Open L B F g i) (he : e ∉ B) (ha : allow i e)
    (hj : L.joins e i x) (hx : x ∈ D ∨ x ∉ K) :
    ∃ U' F' g', Graft L K D A B r allow U' F' g' ∧ F ⊂ F' := by
  have hne : x ≠ i := by
    have := hl e
    unfold Ends.joins at hj
    grind
  obtain ⟨C,J,p⟩ := supply h M.sub (M.grows hi) hx hne
  obtain ⟨h',hle,ht,hr⟩ := p.ordered (M.grows hi) M.sub h.sub hj hl hs.1 M.within
  have late (d) (hd : d ∈ F) (v) (hv : Leads L h' d v) : Leads L g d v := by
    obtain ⟨w,hw,hh⟩ := M.up d hd
    exact ((hr _ hd _ hh).unique hv) ▸ hh
  have fresh : e ∉ F := fun hh => he (hs.2 _ hh (late _ hh _ hle))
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
  refine ⟨U ∪ C,F ∪ insert e J,h',⟨M.grows.trans subset_union_left,M.keeps.trans subset_union_left,
    union_subset M.sub (fun _ hm => (p.part _ hm).1),p.within (M.grows hi) hj M.within,
    p.solid (M.grows hi) M.sub h.sub hj M.solid,?_,?_,?_,?_,?_⟩,
    subset_union_left,fun h => fresh (h (mem_union_right _ (mem_insert_self _ _)))⟩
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

lemma grow [Fintype E] (hl : ∀ e, L.a e ≠ L.b e) (h : Block L K D f)
    (hA : A ⊆ D) (hw : Within L K A B) (hs : Solid L K A B)
    (hr : ∀ d ∈ B, ∃ v ∈ A, Leads L r d v) (allow : V → E → Prop) :
    ∃ U F g, Graft L K D A B r allow U F g ∧ Done L K D A B allow F g := by
  let P (F : Finset E) := ∃ U g, Graft L K D A B r allow U F g
  have hB : P B := ⟨A,r,Subset.rfl,Subset.rfl,hA,hw,hs,hr,fun _ _ _ h => h,
    fun _ _ _ h hn => (hn h).elim,fun _ _ h hn => (hn h).elim,fun _ h hn => (hn h).elim⟩
  obtain ⟨F,hF,hm⟩ := exists_max_image (univ.filter P) card ⟨B,mem_filter.mpr ⟨mem_univ _,hB⟩⟩
  obtain ⟨U,g,M⟩ := (mem_filter.mp hF).2
  refine ⟨U,F,g,M,?_⟩
  intro i hi ho e he ha x hj hx
  obtain ⟨U',F',g',M',hh⟩ := M.more hl h hi ho he ha hj hx
  exact (card_lt_card hh).not_ge (hm F' (mem_filter.mpr ⟨mem_univ _,U',g',M'⟩))

end Gap.Ear.Sprout
