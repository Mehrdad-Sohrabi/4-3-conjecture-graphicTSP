import Gap.SourceDirections

/-!
# Section 11 with connected interior

Failure of the ordinary source construction implies at least five
attachments, no edge between the two terminals, and two distinct
interior bridges from every effective interior site.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p c a x y : V} {C : Finset V}
    {effective : V → Prop} {L : Exterior X V D} {d e : D}

namespace TwoInput
variable (h : TwoInput G p a C effective)
include h

theorem single_bound (hx : ¬ Inner p a x) (hn : ¬ Available G p a c x) :
    Shore.d G {p,a} ≤ 3 := by
  obtain ⟨he,ht⟩ := h.sole_terminal hx hn
  have hp : (neigh G p).card ≤ 3 := h.cubic p
  have ha : (neigh G a).card ≤ 3 := h.cubic a
  rw [h.total,ite_eq_left he]
  have h' : x = p ∨ x = a := by unfold Inner at hx; tauto
  rcases h' with rfl|rfl <;> omega

theorem obstruction (hc : Inner p a c) (h₃ : (neigh G c).card = 3)
    (hx : G.Adj c x) (hy : G.Adj c y) (hxy : x ≠ y)
    (hxd : Inner p a x → (neigh G x).card = 3)
    (hyd : Inner p a y → (neigh G y).card = 3)
    (hxn : ¬ Available G p a c x) (hyn : ¬ Available G p a c y) :
    5 ≤ Shore.d G {p,a} ∧ ¬ G.Adj p a ∧ Inner p a x ∧ Inner p a y ∧
    ¬ Interior (breakAt G c x) p a ∧ ¬ Interior (breakAt G c y) p a := by
  let U := ({p,a} : Finset V)ᶜ
  have mem (j : V) : j ∈ U ↔ Inner p a j := by simp [U,Inner]
  have hp : p ∉ U := by simp [U]
  have ha : a ∉ U := by simp [U]
  have hcu := (mem _).mpr hc
  have hdu : Shore.d G U = Shore.d G {p,a} := flip _ _
  have forced (i j : V) (hi : G.Adj c i)
      (hid : Inner p a i → (neigh G i).card = 3)
      (hin : ¬ Available G p a c i) (hjn : ¬ Available G p a c j)
      (hij : i ≠ j) : Inner p a j := by
    by_contra hj
    have hu := h.single_bound hj hjn
    by_cases ht : Inner p a i
    · obtain ⟨S,hs,hcs,hle,_⟩ := h.peel hc ht hi (hid ht) hin U hp ha hcu ((mem _).mpr ht)
      have := h.away S (fun he => hp (hs he)) (fun he => ha (hs he)) c hcs h₃
      omega
    obtain ⟨hh,h₁⟩ := h.sole_terminal ht hin
    have h₂ := (h.sole_terminal hj hjn).2
    have hp' : p = i ∨ p = j := by unfold Inner at ht hj; grind
    have ha' : a = i ∨ a = j := by unfold Inner at ht hj; grind
    have cp : (neigh G p).card = 2 := by grind
    have ca : (neigh G a).card = 2 := by grind
    have hl := h.away U hp ha c hcu h₃
    rw [hdu,h.total,ite_eq_left hh,cp,ca] at hl
    omega
  have ix := forced y x hy hyd hyn hxn hxy.symm
  have iy := forced x y hx hxd hxn hyn hxy
  obtain ⟨S,hs,hcs,hl,hrest⟩ := h.peel hc ix hx (hxd ix) hxn U hp ha hcu ((mem _).mpr ix)
  obtain ⟨T,ht,hct,hl',_⟩ := h.peel hc iy hy (hyd iy) hyn S (fun he => hp (hs he))
    (fun he => ha (hs he)) hcs (hrest y ((mem _).mpr iy) hxy.symm hy)
  have hlo := h.away T (fun he => hp (hs (ht he))) (fun he => ha (hs (ht he))) c hct h₃
  have h₅ : 5 ≤ Shore.d G {p,a} := by omega
  refine ⟨h₅,?_,ix,iy,fun hi => hxn (.inl ⟨ix,hxd ix,hi⟩),fun hi => hyn (.inl ⟨iy,hyd iy,hi⟩)⟩
  intro he
  rw [h.total,ite_eq_left he] at h₅
  have hp : (neigh G p).card ≤ 3 := h.cubic p
  have ha : (neigh G a).card ≤ 3 := h.cubic a
  omega

end TwoInput

/-- If the two-sink law fails, the surviving case has two specified
interior bridges at every effective site away from the exits. -/
theorem TwoInput.remaining (h : TwoInput G p a C L.Effective) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e) (hn : ¬ BothLaw G L p a d e)
    (hc : Inner p a c) (he : L.Effective c) :
    5 ≤ Shore.d G {p,a} ∧ ¬ G.Adj p a ∧ (neigh G c).card = 3 ∧
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj c x ∧ G.Adj c y ∧
    Inner p a x ∧ Inner p a y ∧ (neigh G x).card = 3 ∧ (neigh G y).card = 3 ∧
    ¬ Interior (breakAt G c x) p a ∧ ¬ Interior (breakAt G c y) p a := by
  have hn₂ : ¬ ∃ i, Inner p a i ∧ L.Effective i ∧ (neigh G i).card = 2 := by
    rintro ⟨i,hi,he,h₂⟩
    exact hn (h.region.network hi he h₂ hl ha hp)
  have h₃ := h.cubic_at hn₂ hc (fun _ => he)
  obtain ⟨x,hx,y,hy,hxy,hcx,hcy⟩ := h.pair c h₃
  have hd (x : V) (hx : x ∈ C) (hi : Inner p a x) :=
    h.cubic_at hn₂ hi (h.active _ hx)
  have hbad (x : V) (hx : G.Adj c x) (hi : Available G p a c x) :=
    hn (h.rule hc he h₃ hx hi hl ha hp)
  obtain ⟨h₅,ht,ix,iy,hnx,hny⟩ :=
    h.obstruction hc h₃ hcx hcy hxy (hd _ hx) (hd _ hy) (hbad _ hcx) (hbad _ hcy)
  exact ⟨h₅,ht,h₃,x,hx,y,hy,hxy,hcx,hcy,ix,iy,hd _ hx ix,hd _ hy iy,hnx,hny⟩

theorem TwoInput.at_most_four (h : TwoInput G p a C L.Effective) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e) (ht : Shore.d G {p,a} ≤ 4) :
    BothLaw G L p a d e := by
  by_contra hn
  obtain ⟨i,hi,he⟩ := h.source
  have := (h.remaining hl ha hp hn hi he).1
  omega

theorem TwoInput.adjacent (h : TwoInput G p a C L.Effective) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e) (ht : G.Adj p a) :
    BothLaw G L p a d e := by
  by_contra hn
  obtain ⟨i,hi,he⟩ := h.source
  exact (h.remaining hl ha hp hn hi he).2.1 ht

theorem TwoInput.two_edges (h : TwoInput G p a C L.Effective) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e)
    (hc : Inner p a c) (he : L.Effective c)
    (ht : ∀ i, Inner p a i → G.Adj c i → Interior (breakAt G c i) p a) :
    BothLaw G L p a d e := by
  by_contra hn
  obtain ⟨_,_,_,x,_,_,_,_,hcx,_,ix,_,_,_,hx,_⟩ := h.remaining hl ha hp hn hc he
  exact hx (ht x ix hcx)

end Gap.Source
