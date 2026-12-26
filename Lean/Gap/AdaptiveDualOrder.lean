import Gap.SourcePatchReady

/-! An interior order with an initial vertex in a prescribed inactive shore.
Every ordered pair in the resulting orientation has a unique label. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a x q : V} {C U Y Z S : Finset V}
    {L : Exterior X V D} {d e : D}

variable {act : V → Prop} {F : Finset V}

theorem Region.orient_injective (h : Region G p a) (hc : Inner p a c) (hdeg : (neigh G c).card = 2) :
    ∃ (E : Type) (_ : Fintype E) (A B : E → V) (f : V → ℕ), Dual G c p a A B f ∧ ∀ i j, A i = A j → B i = B j → i = j := by
  obtain ⟨f,ht,hl,hu,hinj⟩ := h.order hc
  let E := {e : V × V // G.Adj e.1 e.2 ∧ f e.2 < f e.1}
  let A : E → V := fun e => e.val.1
  let B : E → V := fun e => e.val.2
  refine ⟨E,inferInstance,A,B,f,?_,fun i j hij hji => Subtype.ext (Prod.ext hij hji)⟩
  refine ⟨h,hc,fun e => e.property.1,fun e => e.property.2,?_,?_,?_,?_,?_⟩
  · intro e
    have hd : f (B e) < f (A e) := e.property.2
    exact ⟨fun he => hd.not_ge (he.symm ▸ (ht _).1),fun he => hd.not_ge (he.symm ▸ (ht _).2)⟩
  · intro i j hi he
    have hn : f i ≠ f j := hi.elim (fun h => hinj i j h he.ne)
      (fun h => (hinj j i h he.ne.symm).symm)
    rcases lt_or_gt_of_ne hn with hv|hv
    · exact ⟨⟨(j,i),he.symm,hv⟩,.inr ⟨rfl,rfl⟩⟩
    exact ⟨⟨(i,j),he,hv⟩,.inl ⟨rfl,rfl⟩⟩
  · intro i hi
    obtain ⟨j,hj,hr⟩ := hl i hi
    exact ⟨⟨(i,j),hj,hr⟩,rfl⟩
  · intro i hi hh
    obtain ⟨j,hj,hr⟩ := hu i hi hh
    exact ⟨⟨(j,i),hj.symm,hr⟩,rfl⟩
  intro i hi
  have hsub : (exits A i).image B ⊆ neigh G i := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [← (mem_filter.mp he).2]
    exact mem_neigh.mpr e.property.1
  have hin : Set.InjOn B (exits A i) := by
    intro e he d hd heq
    exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) heq)
  rw [← card_image_of_injOn hin]
  by_cases he : i = c
  · subst i; exact (card_le_card hsub).trans hdeg.le
  obtain ⟨j,hj,hr⟩ := hu i he hi
  have hlt : ((exits A i).image B).card < (neigh G i).card := by
    apply card_lt_card
    refine ⟨hsub,fun hs => ?_⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hs (mem_neigh.mpr hj))
    rw [← (mem_filter.mp he).2] at hr
    exact hr.not_ge e.property.2.le
  have := hlt.trans_le (h.cubic i)
  omega

theorem Quiet.dual_order (h : Quiet G act Z)
    (pair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ F, ∃ k ∈ F, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hd : Subcubic G) (hp : p ∉ Z) (hq : q ∉ Z) (hne : p ≠ q) (hi : Interior G p q) :
    ∃ (H : SimpleGraph V), H ≤ G ∧ ∃ (E : Type) (_ : Fintype E)
      (A B : E → V) (f : V → ℕ) (c : V), c ∈ Z ∧ Dual H c p q A B f ∧
        ∀ i j, A i = A j → B i = B j → i = j := by
  obtain ⟨x,_⟩ := h.terms
  obtain ⟨H,hh,hb,c,hc,h₂,_⟩ := h.shore.localize (A:=fun _ => True) hd
    (fun i _ => pair i) (by intros; trivial) ⟨x.val,x.property,trivial⟩
  have hin : Inner p q c := ⟨ne_of_mem_of_not_mem hc hp,ne_of_mem_of_not_mem hc hq⟩
  have sub := Shore.down hd hh.1
  have hg := Shore.nonseparable hb sub
  obtain ⟨U,hu,hcu⟩ := Slice.exists_of_inner H hin
  have hreg : Region H p q := by
    refine ⟨hne,sub,hh.region hb h.shore.size hi hp hq,?_,?_,?_⟩
    · obtain ⟨w,hw⟩ := hu.attached hg hne ⟨_,hcu⟩
      exact ⟨w,hu.inside _ (mem_inter.mp hw).2,mem_neigh.mp (mem_inter.mp hw).1⟩
    · obtain ⟨w,hw⟩ := hu.rev.attached hg hne.symm ⟨_,hcu⟩
      exact ⟨w,hu.inside _ (mem_inter.mp hw).2,mem_neigh.mp (mem_inter.mp hw).1⟩
    rintro S ⟨i,hi⟩ hp _
    exact hb S i (mem_univ _) hi p (mem_univ _) hp
  obtain ⟨E,inst,A,B,f,hh'⟩ := hreg.orient_injective hin h₂
  exact ⟨H,hh.1,E,inst,A,B,f,c,hc,hh'⟩

end Gap.Source
