import Gap.SourceConnected

/-! Isolate the two-attachment shore in the remaining case. -/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y : V} {C Y : Finset V}
    {L : Exterior X V D} {d e : D}

/-- One of the two corner directions with precisely two attachments. -/
structure Branch (G : SimpleGraph V) (p a c x : V) (Y : Finset V) : Prop where
  head : G.Adj c x
  start : Inner p a c
  inside : ∀ i ∈ Y, Inner p a i
  incoming : c ∉ Y
  outgoing : x ∈ Y
  cubic : (neigh G x).card = 3
  boundary : Shore.d G Y = 3
  only : ∀ i, Inner p a i → i ∉ Y → ∀ j ∈ Y, G.Adj i j → i = c ∧ j = x

theorem Branch.attachments (h : Branch G p a c x Y) : flow G Y {p,a} = 2 := by
  let T := ({p,a} : Finset V)ᶜ ∩ Yᶜ
  have mem (i : V) : i ∈ T ↔ Inner p a i ∧ i ∉ Y := by simp [T,Inner,and_assoc]
  have eq : Yᶜ = {p,a} ∪ T := by
    ext i
    have := h.inside i
    simp only [mem_compl,mem_union,mem_insert,mem_singleton,mem]
    unfold Inner at *
    grind
  have hd : Disjoint ({p,a} : Finset V) T :=
    disjoint_compl_right.mono_right inter_subset_left
  have ht := h.boundary
  change flow G Y Yᶜ = 3 at ht
  rw [eq,union_right G hd,swap G Y T] at ht
  have hf : flow G T Y = 1 := by
    have hct := (mem _).mpr ⟨h.start,h.incoming⟩
    unfold flow
    rw [sum_eq_single_of_mem c hct,sum_eq_single_of_mem x h.outgoing]
    · simp [m,h.head]
    · exact fun j hj hne => ite_eq_right fun he =>
        hne (h.only _ h.start h.incoming _ hj he).2
    intro i hi hne
    obtain ⟨h₁,h₂⟩ := (mem _).mp hi
    exact sum_eq_zero fun j hj => ite_eq_right fun he => hne (h.only _ h₁ h₂ _ hj he).1
  omega

theorem TwoInput.branch (h : TwoInput G p a C L.Effective) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e) (hn : ¬ BothLaw G L p a d e)
    (hc : Inner p a c) (he : L.Effective c) :
    ∃ x ∈ C, ∃ Y, Branch G p a c x Y ∧ flow G Y {p,a} = 2 := by
  obtain ⟨_,_,h₃,x,hx,y,hy,hxy,hcx,hcy,ix,iy,dx,dy,_,_⟩ := h.remaining hl ha hp hn hc he
  have hbad (x : V) (hx : G.Adj c x) (hi : Available G p a c x) :=
    hn (h.rule hc he h₃ hx hi hl ha hp)
  let U := ({p,a} : Finset V)ᶜ
  have mem (j : V) : j ∈ U ↔ Inner p a j := by simp [U,Inner]
  have hp : p ∉ U := by simp [U]
  have ha : a ∉ U := by simp [U]
  have hu : Shore.d G U ≤ 6 := by
    have hp : (neigh G p).card ≤ 3 := h.cubic p
    have ha : (neigh G a).card ≤ 3 := h.cubic a
    unfold U; rw [Shore.flip,h.total]
    omega
  obtain ⟨S,Y,hs,hsd,hcs,hxY,h₁,hY,hcross⟩ :=
    h.parts hc ix hcx dx (hbad _ hcx) U hp ha ((mem _).mpr hc) ((mem _).mpr ix)
  have u (i) : i ∈ S ∨ i ∈ Y ↔ Inner p a i := by rw [← mem_union,hs,mem]
  have hys := ((u _).mpr iy).resolve_right fun hy => hxy (hcross c hcs y hy hcy).2.symm
  have hsu : S ⊆ U := hs ▸ subset_union_left
  obtain ⟨T,Z,ht,htd,hct,hyZ,h₂,hZ,hcross'⟩ :=
    h.parts hc iy hcy dy (hbad _ hcy) S (fun he => hp (hsu he))
      (fun he => ha (hsu he)) hcs hys
  have ts : T ⊆ S := ht ▸ subset_union_left
  have zs : Z ⊆ S := ht ▸ subset_union_right
  have hlo := h.away T (fun he => hp (hsu (ts he))) (fun he => ha (hsu (ts he))) c hct h₃
  by_cases h₃' : Shore.d G Y = 3
  · have hbr : Branch G p a c x Y := by
      refine ⟨hcx,hc,fun i hi => (u _).mp (.inr hi),disjoint_left.mp hsd hcs,
        hxY,dx,h₃',?_⟩
      exact fun i hi hi' => hcross i (((u _).mpr hi).resolve_right hi')
    exact ⟨x,hx,Y,hbr,hbr.attachments⟩
  have hbr : Branch G p a c y Z := by
    refine ⟨hcy,hc,fun i hi => (u _).mp (.inl (zs hi)),disjoint_left.mp htd hct,
      hyZ,dy,by omega,?_⟩
    intro i hi hi' j hj he
    rcases (u _).mpr hi with hS|hY
    · rw [← ht] at hS
      exact hcross' i ((mem_union.mp hS).resolve_right hi') j hj he
    have hjc := (hcross j (zs hj) i hY he.symm).1
    subst j
    exact (disjoint_left.mp htd hct hj).elim
  exact ⟨y,hy,Z,hbr,hbr.attachments⟩

/-- No effective site can remain on that shore. A second effective
site would have an interior bridge into the shore. Peeling its far
side gives a two-cut enclosing the second cubic site. -/
theorem TwoInput.inactive (h : TwoInput G p a C L.Effective) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e) (hn : ¬ BothLaw G L p a d e)
    (hb : Branch G p a c x Y) : ∀ i ∈ Y, ¬ L.Effective i := by
  intro i hi he
  have ii := hb.inside _ hi
  obtain ⟨_,_,h₃,u,_,v,_,huv,hiu,hiv,iu,iv,du,dv,_,_⟩ :=
    h.remaining hl ha hp hn ii he
  have hpy : p ∉ Y := fun hy => (hb.inside _ hy).1 rfl
  have hay : a ∉ Y := fun hy => (hb.inside _ hy).2 rfl
  have outside (j : V) (ij : Inner p a j) (hj : G.Adj i j)
      (dj : (neigh G j).card = 3) : j = c := by
    by_cases hjy : j ∈ Y
    · have hn' (hx : Available G p a i j) := hn (h.rule ii he h₃ hj hx hl ha hp)
      obtain ⟨T,ht,hit,hle,_⟩ := h.peel ii ij hj dj hn' Y hpy hay hi hjy
      have := h.away T (fun he => hpy (ht he)) (fun he => hay (ht he)) i hit h₃
      rw [hb.boundary] at hle
      omega
    exact (hb.only j ij hjy i hi hj.symm).1
  exact huv ((outside u iu hiu du).trans (outside v iv hiv dv).symm)

/-- The full connected-interior source rule unless the exceptional
two-attachment shore with no effective site exists. -/
theorem TwoInput.no_branch (h : TwoInput G p a C L.Effective) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e)
    (hc : Inner p a c) (he : L.Effective c)
    (ht : ∀ x ∈ C, ∀ Y, Branch G p a c x Y → ∃ i ∈ Y, L.Effective i) :
    BothLaw G L p a d e := by
  by_contra hn
  obtain ⟨x,hx,Y,hb,_⟩ := h.branch hl ha hp hn hc he
  obtain ⟨i,hi,he⟩ := ht x hx Y hb
  exact h.inactive hl ha hp hn hb _ hi he

end Gap.Source
