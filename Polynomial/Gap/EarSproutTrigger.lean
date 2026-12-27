import Gap.EarSproutBypass

/-! # Maximality forces an exit at a second site or an outside connection -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation Layer
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {M : SimpleGraph V} {K D T U : Finset V} {f : V → V} {r i x o : V} {side : E → Bool}
  {A : V → Prop} {Q : V → E → Prop} [Fintype W] [Fintype J] {P : Layer.Plan L K D side A M r}
  {R : Rims L} {g h : V → ℕ} {F B : Finset E}
  {Y : Frame P W J} (Z : Extra Y R Q U F g) (hD : D ⊆ K)



variable [Fintype V]

lemma distinct_site (h : Block L K D f) (hk : Private (graph L) Tᶜ K)
    (ho : o ∉ T) (i : ↥D) (ha : Adequate (R i.val)) (d : E) :
    ∃ e x, L.joins e i.val x ∧ (x ∈ D ∨ x ∉ K) ∧ (R i.val).port d ≠ (R i.val).port e := by
  have hne : o ≠ i.val := (ne_of_mem_of_not_mem (hk.sub_compl (h.sub i.property)) ho).symm
  obtain ⟨H,h₀,hH⟩ := component (x:=o) (A:={i.val}) (by simp [hne]) (graph L)
  have ht : Attached L i.val H := ⟨⟨o,h₀⟩,fun hm => hH.outside _ hm (mem_singleton_self _),
    fun _ hm _ hn he => mem_singleton.mp ((hH.closed _ hm _ he).resolve_right hn)⟩
  obtain ⟨a,b,ha,hb,hn⟩ := ha.two H ht
  have he : ∃ e, boundary L H e ∧ (R i.val).port d ≠ (R i.val).port e := by
    by_cases hx : (R i.val).port d = (R i.val).port a
    · exact ⟨b,hb,hx.symm ▸ hn⟩
    exact ⟨a,ha,hx⟩
  obtain ⟨e,he,hh⟩ := he
  obtain ⟨x,hx,hj⟩ := ht.contact he
  refine ⟨e,x,hj.symm,faces_in hk h ho i x ⟨ne_of_mem_of_not_mem hx ht.2.1 |>.symm,e,hj.symm⟩ ?_,hh⟩
  intro c hc
  have same (u) (hu : u ∈ H) (v) (hv : v ∈ H) (hu' : c u) : c v := by
    by_contra hv'
    obtain ⟨w,hw,hw',z,hz,hz',hg⟩ := hH.conn (univ.filter c)
      ⟨u,hu,mem_filter.mpr ⟨mem_univ _,hu'⟩⟩ ⟨v,hv,by simp [hv']⟩
    exact hz' (mem_filter.mpr ⟨mem_univ _,(hc w z (ne_of_mem_of_not_mem hw ht.2.1)
      (ne_of_mem_of_not_mem hz ht.2.1) hg).mp (mem_filter.mp hw').2⟩)
  exact ⟨same _ hx _ h₀,same _ h₀ _ hx⟩

include Z in
lemma forced (h : Block L K D f) (hk : Private (graph L) Tᶜ K)
    (ho : o ∉ T) (hc : Closed Y R Q F g) (hp : Prior L T B) (hb : F ⊆ B)
    (i : ↥D) (ha : Adequate (R i.val))
    (u v : Y.Index) (hne : u ≠ v) (hu : Y.start u = i.val) (hv : Y.start v = i.val)
    (hq : Q i.val (Y.edge u))
    (he : (R i.val).port (Y.edge u) = (R i.val).port (Y.edge v))
    (hn : ∀ d ∈ F, Leads L g d i.val → d ∈ Y.labels) : Around L B g i.val := by
  have hkept := Y.pair_kept u v hne i hu hv
  refine (around_or_source Z h.sub hk hp hb i hkept ho).resolve_right ?_
  intro hs
  obtain ⟨e,x,hj,hx,hp⟩ := distinct_site h hk ho i ha (Y.edge u)
  have hnot : e ∉ Y.labels := by
    intro hm
    obtain ⟨w,rfl⟩ := Y.has_label hm
    have h₁ := original Z h.sub w
    have h₂ := Y.joins_edge w
    have hw : Y.start w = i.val := by
      by_contra hw
      apply hs (Y.edge w) (Z.keeps hm) (Y.start w)
      · unfold Ends.joins at hj h₂ ⊢;grind
      unfold Ends.joins at hj h₂
      grind
    apply hp
    by_cases hwu : u = w
    · rw [hwu]
    rw [← Y.two u v w i hu hv hw hne hwu]
    exact he
  exact hc _ (hu ▸ Y.start_used u) ⟨hs,hn⟩ _ hnot ⟨u,v,hne,hu,hv,hq,he,hp⟩ _ hj hx

end Gap.Ear.Sprout
