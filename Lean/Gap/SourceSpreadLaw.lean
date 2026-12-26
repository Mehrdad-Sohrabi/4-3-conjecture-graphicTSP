import Gap.SourceSpread

/-! Uniform six-way conditioning for the parallel triples. -/
noncomputable section
namespace Gap.Source.Spread
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    {a b : E → V} {S : Finset V} {w : I → ℝ} {B : I → E → Bool}

def weight (w : I → ℝ) (u : I × Toss) := w u.1 / 6
def law (a b : E → V) (S : Finset V) (B : I → E → Bool) (u : I × Toss) :=
  sample a b S (B u.1) u.2

lemma reduce (f : I → ℝ) : (∑ u : I × Toss, f u.1 / 6) = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [Toss]
  ring

lemma average_cost (w f : I → ℝ) :
    ∑ u : I × Toss, weight w u * f u.1 = ∑ i, w i * f i := by
  rw [← reduce (fun i => w i * f i)]
  exact sum_congr rfl fun u _ => by unfold weight;ring

lemma average_flag (w : I → ℝ) (f : I → Bool) :
    ∑ u : I × Toss, (if f u.1 then weight w u else 0) = ∑ i, if f i then w i else 0 := by
  rw [← reduce (fun i => if f i then w i else 0)]
  exact sum_congr rfl fun u _ => by simp [weight,ite_div]

omit [Fintype V] [DecidableEq E] in
lemma full (h : OuterLaw a b S w B) :
    Law (start a b S) (stop a b S) (weight w) (law a b S B) := by
  refine ⟨fun i => div_nonneg (h.pos _) (by norm_num), (reduce w).trans h.prob,
    fun u v => chosen_even _ _ _ (h.even u.1 v),?_⟩
  have split (e : E) (k : Fin 3) :
      ∑ u : I × Toss, (if paint u.2 k (B u.1 e) then weight w u else 0) = 2/3 := by
    rw [Fintype.sum_prod_type]
    simp only [weight,average]
    rw [← sum_mul,h.prob,one_mul]
  rintro (e|⟨e,j⟩)
  · by_cases he : a e ∈ S ∧ b e ∈ S
    · simpa only [law,sample,ite_eq_left he] using split e 0
    simp only [law,sample,ite_eq_right he]
    exact (average_flag w (fun i => B i e)).trans (h.marginal e he)
  exact split e.val (if j then 1 else 2)

variable {P : V → Finset (Label a b S)}

def pull (P : V → Finset (Label a b S)) (v : V) :=
  if v ∈ S then ∅ else univ.filter fun e => Sum.inl e ∈ P v

omit [Fintype V] in
lemma mem_pull {v : V} (hv : v ∉ S) (e : E) :
    e ∈ pull P v ↔ .inl e ∈ P v := by simp [pull,hv]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma ordinary {v : V} (hv : v ∉ S) {e : Label a b S}
    (hi : start a b S e = v ∨ stop a b S e = v) :
    ∃ d, e = .inl d ∧ ¬(a d ∈ S ∧ b d ∈ S) := by
  have hn : ¬(a (origin e) ∈ S ∧ b (origin e) ∈ S) := by
    simp only [start,stop,Function.comp_apply] at hi
    grind
  cases e with
  | inl d => exact ⟨d,rfl,hn⟩
  | inr d => exact (hn d.1.property).elim

omit [Fintype V] in
lemma restrict (h : Bundle P (start a b S) (stop a b S)) :
    Bundle (pull P) a b := by
  intro v hn
  have hv : v ∉ S := by intro hv; simp [pull,hv] at hn
  obtain ⟨d,hd⟩ := hn
  obtain ⟨hsub,e,f,x,y,he,hf,ht,hu,ho⟩ := h v ⟨_,(mem_pull hv _).mp hd⟩
  constructor
  · intro d hd
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hsub ((mem_pull hv _).mp hd))).2⟩
  obtain ⟨e,rfl,_⟩ := ordinary hv (e:=e) (by unfold Touch at ht; tauto)
  obtain ⟨f,rfl,_⟩ := ordinary hv (e:=f) (by unfold Touch at hu; tauto)
  refine ⟨e,f,x,y,?_,?_,ht,hu,?_⟩
  · simpa [mem_pull hv] using he
  · simpa [mem_pull hv] using hf
  exact fun T hT => ho T (fun d => hT (origin d))

omit [Fintype V] in
lemma image_pull (h : Bundle P (start a b S) (stop a b S)) {v : V} (hv : v ∉ S) :
    (pull P v).image Sum.inl = P v := by
  ext d
  constructor
  · intro hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact (mem_pull hv _).mp he
  intro hd
  obtain ⟨e,rfl,_⟩ := ordinary hv (mem_filter.mp ((h v ⟨d,hd⟩).1 hd)).2
  exact mem_image.mpr ⟨e,(mem_pull hv _).mpr hd,rfl⟩

omit [Fintype V] [Fintype I] in
lemma agrees (h : Bundle P (start a b S) (stop a b S)) {v : V} (hv : v ∉ S)
    {e : E} (he : e ∈ pull P v) (u : I × Toss) :
    law a b S B u (.inl e) = B u.1 e := by
  have hd := (mem_pull hv _).mp he
  have hi := (mem_filter.mp ((h v ⟨_,hd⟩).1 hd)).2
  obtain ⟨d,hd,hn⟩ := ordinary hv hi
  obtain rfl := Sum.inl.inj hd
  simp [law,sample,hn]

lemma equipped (h : Bundle P (start a b S) (stop a b S)) (he : Equipped (pull P) Sᶜ w B) :
    Equipped P Sᶜ (weight w) (law a b S B) := by
  constructor
  · intro u v hv hs
    have hx := mem_compl.mp hv
    rw [← image_pull h hx,card_image_of_injective _ Sum.inl_injective] at hs
    obtain ⟨e,hh,hc⟩ := he.1 u.1 v hv hs
    exact ⟨.inl e,(mem_pull hx _).mp hh,(agrees h hx hh u).trans hc⟩
  intro v hv hn
  have hx := mem_compl.mp hv
  rw [← image_pull h hx] at hn ⊢
  apply Eq.trans _ (he.2 v hv (image_nonempty.mp hn))
  rw [← average_flag w (fun i => flag (pull P v) (B i))]
  apply sum_congr rfl
  intro u _
  have eq : flag ((pull P v).image Sum.inl) (law a b S B u) = flag (pull P v) (B u.1) := by
    simp only [flag,card_filter,sum_image Sum.inl_injective.injOn]
    congr 2
    exact sum_congr rfl fun e he => by rw [agrees h hx he u]
  rw [eq]

end Gap.Source.Spread
