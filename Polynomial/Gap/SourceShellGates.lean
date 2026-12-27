import Gap.SourceShellActive

/-! Transport any safe bundles off the member to the contracted
network. Their stem flags and pair hits project to the same labels. -/
noncomputable section
namespace Gap.Source.Shell
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {a b : E → V} {S : Finset V} {p : ↥S} (h : Shell a b S)
    {P : V → Finset E}

variable (a b S P)
def gates : Option V → Finset (Edge a b S)
  | none => ∅
  | some v => if v ∈ S then ∅ else univ.filter (fun e => e.val ∈ P v)
variable {a b S P}

omit [Fintype V] in
lemma mem {v : V} (hv : v ∉ S) (e : Edge a b S) :
    e ∈ gates a b S P (some v) ↔ e.val ∈ P v := by simp [gates,hv]

omit [Fintype V] in
lemma projection (hP : Bundle P a b) {v : V} (hv : v ∉ S) :
    (gates a b S P (some v)).image Subtype.val = P v := by
  ext d
  constructor
  · intro hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact (mem hv _).mp he
  intro hd
  have hu := (mem_filter.mp ((hP _ ⟨d,hd⟩).1 hd)).2
  have he : ¬(a d ∈ S ∧ b d ∈ S) := by grind
  exact mem_image.mpr ⟨⟨d,he⟩,(mem hv _).mpr hd,rfl⟩

omit [Fintype E] [DecidableEq E] in
lemma lift {x v : V} (hv : v ∉ S) {e : E} (he : Touch a b v e x) :
    ∃ d : Edge a b S, d.val = e ∧ Touch (h.graph p).a (h.graph p).b (some v) d (pivot S x) := by
  have hn : ¬(a e ∈ S ∧ b e ∈ S) := by unfold Touch at he; grind
  refine ⟨⟨e,hn⟩,rfl,?_⟩
  rcases he with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [Touch,graph,pivot,ha,hb,hv]

omit [Fintype E] [DecidableEq E] in
lemma lift_route {x y v : V} (ho : Outside a b v x y) :
    Outside (h.graph p).a (h.graph p).b (some v) (pivot S x) (pivot S y) := by
  intro T ht
  let U := univ.filter fun u => pivot S u ∈ T
  have hu (u) : u ∈ U ↔ pivot S u ∈ T := by simp [U]
  rw [← hu,← hu]
  apply ho
  intro e ha hb
  rw [hu,hu]
  by_cases hh : a e ∈ S ∧ b e ∈ S
  · simp [pivot,hh]
  exact ht ⟨e,hh⟩ (by simp [graph,pivot,ha]) (by simp [graph,pivot,hb])

lemma requests (hP : Bundle P a b) : Requests (h.graph p) (gates a b S P) := by
  refine ⟨?_,rfl⟩
  rintro (_|v) hn
  · simp [gates] at hn
  have hv : v ∉ S := by intro hv; simp [gates,hv] at hn
  have hp : (P v).Nonempty := projection hP hv ▸ hn.image Subtype.val
  obtain ⟨hu,⟨e,f,x,y,he,hf,ht,ht',ho⟩⟩ := hP _ hp
  constructor
  · intro d hd
    have hh := (mem_filter.mp (hu ((mem hv _).mp hd))).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hh with ha|hb
    · exact .inl (by simp [graph,pivot,ha,hv])
    exact .inr (by simp [graph,pivot,hb,hv])
  obtain ⟨d,hd,ht⟩ := h.lift (p:=p) hv ht
  obtain ⟨g,hg,ht'⟩ := h.lift (p:=p) hv ht'
  refine ⟨d,g,_,_,?_,?_,ht,ht',h.lift_route ho⟩
  · simpa [mem hv,hd] using he
  simpa [mem hv,hg] using hf

lemma equipped {I : Type} [Fintype I] {w : I → ℝ} {C : I → Edge a b S → Bool}
    {B : I → E → Bool} (hP : Bundle P a b) (he : Equipped (gates a b S P) univ w C)
    (hb : ∀ i e, B i e.val = C i e) : Equipped P Sᶜ w B := by
  constructor
  · intro i v hv hs
    have hm := projection hP (mem_compl.mp hv)
    rw [← hm,card_image_of_injective _ Subtype.val_injective] at hs
    obtain ⟨e,hh,hc⟩ := he.1 i (some v) (mem_univ _) hs
    exact ⟨e.val,(mem (mem_compl.mp hv) _).mp hh,(hb _ _).trans hc⟩
  intro v hv hn
  have hm := projection hP (mem_compl.mp hv)
  rw [← hm] at hn ⊢
  apply Eq.trans _ (he.2 (some v) (mem_univ _) (image_nonempty.mp hn))
  apply sum_congr rfl
  intro i _
  simp only [flag,card_filter,sum_image Subtype.val_injective.injOn,hb]

end Gap.Source.Shell
