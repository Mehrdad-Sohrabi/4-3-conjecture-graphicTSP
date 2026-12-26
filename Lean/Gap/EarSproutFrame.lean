import Gap.EarSproutGrow
import Gap.EarTrunkLayout
import Gap.EarSproutTriple

/-! # Augment a pruned frame only at pairs on one nonplain site -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation Layer
open scoped Classical
variable {V E W J : Type} [DecidableEq V] {L : Ends V E}
  {M : SimpleGraph V} {K D T U : Finset V} {f : V → V} {r i x : V} {side : E → Bool}
  {A : V → Prop} {Q : V → E → Prop} [Fintype W] [Fintype J] {P : Layer.Plan L K D side A M r}
  {R : Rims L} {g h : V → ℕ} {F : Finset E}

def depth (Y : Frame P W J) (x : V) := if x ∈ K then Y.level x + 1 else 0

def permit (Y : Frame P W J) (R : Rims L) (Q : V → E → Prop) (x : V) (e : E) :=
  ∃ u v : Y.Index, u ≠ v ∧ Y.start u = x ∧ Y.start v = x ∧ Q x (Y.edge u) ∧
    (R x).port (Y.edge u) = (R x).port (Y.edge v) ∧ (R x).port (Y.edge u) ≠ (R x).port e

abbrev Extra (Y : Frame P W J) (R : Rims L) (Q : V → E → Prop)
    (U : Finset V) (F : Finset E) (g : V → ℕ) :=
  Graft L K D Y.used Y.labels (depth Y) (permit Y R Q) U F g

abbrev Closed (Y : Frame P W J) (R : Rims L) (Q : V → E → Prop) (F : Finset E) (g : V → ℕ) :=
  Done L K D Y.used Y.labels (permit Y R Q) F g

lemma descends (Y : Frame P W J) (hD : D ⊆ K) (e : Y.Index) :
    depth Y (Y.stop e) < depth Y (Y.start e) := by
  unfold depth
  rw [ite_eq_left (hD (Y.start_mem e))]
  split
  · exact Nat.succ_lt_succ (Y.descends _ (by assumption))
  omega

theorem extend [Fintype V] [Fintype E] (Y : Frame P W J) (R : Rims L) (Q : V → E → Prop) (hd : Block L K D f) :
    ∃ U F g, Extra Y R Q U F g ∧ Closed Y R Q F g := by
  apply grow Y.loopless hd Y.used_sub Y.within (Y.solid hd.sub)
  intro d hd'
  obtain ⟨u,rfl⟩ := Y.has_label hd'
  exact ⟨_,Y.start_used u,_,Y.joins_edge u,descends Y hd.sub u⟩

variable {Y : Frame P W J} (Z : Extra Y R Q U F g)
include Z

lemma original (hD : D ⊆ K) (e : Y.Index) : g (Y.stop e) < g (Y.start e) := by
  obtain ⟨w,hj,hh⟩ := Z.unchanged _ (Y.edge_mem e) _
    ⟨_,Y.joins_edge e,descends Y hD e⟩
  have := Y.joins_edge e
  unfold Ends.joins at hj this
  grind

lemma starts (hD : D ⊆ K) {e} (hd : e ∈ Y.labels) (he : Leads L g e x) :
    ∃ u : Y.Index, Y.edge u = e ∧ Y.start u = x := by
  obtain ⟨u,rfl⟩ := Y.has_label hd
  exact ⟨_,rfl,Leads.unique ⟨_,Y.joins_edge u,original Z hD u⟩ he⟩

variable [Fintype V]
lemma aligned (hk : Private (graph L) Tᶜ K) (hD : D ⊆ K)
    (hi : ∀ i ∈ U, ∀ j ∈ U, h i < h j ↔ g i < g j)
    (ho : ∀ i ∈ U, ∀ j ∉ T, h j < h i)
    (d) (hd : d ∈ F) (v) : Leads L h d v ↔ Leads L g d v := by
  obtain ⟨w,hw,x,hj,hh⟩ := Z.up _ hd
  have h' : h x < h w := by
    by_cases hu : x ∈ U
    · exact (hi _ hu _ hw).mpr hh
    have hne : w ≠ x := ne_of_mem_of_not_mem hw hu
    have hx : x ∉ K := by
      obtain ⟨a,ha,b,hb,hj'⟩ := Z.within _ hd
      unfold Ends.joins at hj hj'
      grind
    exact ho _ hw _ (mem_compl.mp ((hk.closed _ (hD (Z.sub hw)) _ ⟨hne,_,hj⟩).resolve_right hx))
  have h₀ : Leads L g d w := ⟨_,hj,hh⟩
  have h₁ : Leads L h d w := ⟨_,hj,h'⟩
  exact ⟨fun hv => (h₁.unique hv) ▸ h₀,fun hv => (h₀.unique hv) ▸ h₁⟩

lemma transport (hc : Closed Y R Q F g)
    (hk : Private (graph L) Tᶜ K) (hD : D ⊆ K)
    (hi : ∀ i ∈ U, ∀ j ∈ U, h i < h j ↔ g i < g j)
    (ho : ∀ i ∈ U, ∀ j ∉ T, h j < h i) :
    Extra Y R Q U F h ∧ Closed Y R Q F h := by
  have hh := aligned Z hk hD hi ho
  refine ⟨⟨Z.grows,Z.keeps,Z.sub,Z.within,Z.solid,?_,?_,?_,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨v,hv,h⟩ := Z.up _ he
    exact ⟨v,hv,(hh _ he _).mpr h⟩
  · exact fun d hd v hv => (hh _ (Z.keeps hd) _).mpr (Z.unchanged _ hd _ hv)
  · exact fun v hv d hd hn hu => Z.valid v hv d hd hn ((hh _ hd _).mp hu)
  · exact fun v d hd hn hu e he hm hw => Z.unique v d hd hn ((hh _ hd _).mp hu)
      e he hm ((hh _ he _).mp hw)
  · intro v hv hn
    obtain ⟨e,he,h⟩ := Z.remote _ hv hn
    exact ⟨e,he,(hh _ he _).mpr h⟩
  intro i hm hs
  apply hc _ hm
  refine ⟨?_,fun d hd hh' => hs.2 _ hd ((hh _ hd _).mpr hh')⟩
  intro d hd v hj hlt
  obtain ⟨u,hu,hle⟩ := (hh _ hd _).mpr ⟨_,hj,hlt⟩
  apply hs.1 _ hd _ hj
  unfold Ends.joins at hj hu
  grind

end Gap.Ear.Sprout
