import Gap.AdaptivePairMinimal

/-!
# Restoring the two cut labels in each outcome

When the virtual link is absent from the two-factor we double e.
The other cut label f inherits the multiplicity of the virtual link.
-/
noncomputable section
namespace Gap.Adaptive.Policy.Side
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} (L : Side J) (h : J.WF) {b g : J.Edge}
    (B : L.graph.Edge → Bool) (C : (L.rev h).graph.Edge → Bool)
    (D : L.graph.Edge → Prop) (E : (L.rev h).graph.Edge → Prop)

def bits (g : J.Edge) := if g ∈ L.internal then B (L.ship g) else C ((L.rev h).ship g)

def extra (g : J.Edge) :=
  if g = L.e then C (L.rev h).link = false else
    if g ∈ L.internal then D (L.ship g) else E ((L.rev h).ship g)

lemma bit_in (hg : g ∈ L.internal) : L.bits h B C g = B (L.ship g) := ite_eq_left hg

lemma bit_out (hg : g ∈ (L.rev h).internal) :
    L.bits h B C g = C ((L.rev h).ship g) :=
  ite_eq_right (fun he => L.only he hg)

lemma extra_in (hg : g ∈ L.internal) : L.extra h C D E g ↔ D (L.ship g) := by
  have hn : g ≠ L.e := fun he => L.e_out (he ▸ hg)
  simp [extra,hn,hg]

lemma extra_out (hg : g ∈ (L.rev h).internal) :
    L.extra h C D E g ↔ E ((L.rev h).ship g) := by
  have hn : g ≠ L.e := fun he => (L.rev h).e_out (he ▸ hg)
  have hn' : g ∉ L.internal := fun he => L.only he hg
  simp [extra,hn,hn']

lemma bit_e : L.bits h B C L.e = C (L.rev h).link := by
  rw [bits,ite_eq_right L.e_out,(show (L.rev h).ship L.e = _ from (L.rev h).ship_e)]

lemma bit_f : L.bits h B C L.f = C (L.rev h).link := by
  rw [bits,ite_eq_right L.f_out,(show (L.rev h).ship L.f = _ from (L.rev h).ship_f)]

lemma extra_e : L.extra h C D E L.e ↔ C (L.rev h).link = false :=
  by simp [extra]

lemma extra_f : L.extra h C D E L.f ↔ E (L.rev h).link := by
  rw [extra,ite_eq_right L.diff.symm,ite_eq_right L.f_out,
    (show (L.rev h).ship L.f = _ from (L.rev h).ship_f)]

lemma matching (H : Valid b) (hB : IsPerfectMatching L.graph (fun e => B e = false))
    (hC : IsPerfectMatching (L.rev h).graph (fun e => C e = false))
    (he : B L.link = C (L.rev h).link) :
    IsPerfectMatching J (fun f => L.bits h B C f = false) := by
  intro i hi
  by_cases hu : i ∈ L.U
  · rw [L.at_star H hu (Q:=fun e => B e = false) ?_]
    · exact hB i ((L.mem _).mpr hu)
    intro f hf
    rcases L.local_cases h hu hf with hm|⟨rfl,_⟩|⟨rfl,_⟩
    · rw [L.bit_in h B C hm]
    · rw [L.bit_e,L.ship_e,he]
    rw [L.bit_f,L.ship_f,he]
  have hw : i ∈ (L.rev h).U := (L.complement i hi).mpr hu
  rw [(L.rev h).at_star H hw (Q:=fun e => C e = false) ?_]
  · exact hC i (((L.rev h).mem _).mpr hw)
  intro f hf
  rcases (L.rev h).local_cases h hw hf with hm|⟨rfl,_⟩|⟨rfl,_⟩
  · rw [L.bit_out h B C hm]
  · rw [(L.rev h).ship_e]
    exact congrArg (· = false) (L.bit_e h B C) |>.to_iff
  rw [(L.rev h).ship_f]
  exact congrArg (· = false) (L.bit_f h B C) |>.to_iff

theorem restore (hb : b ∈ (L.rev h).internal) (hd : Run L.link B D)
    (he : Run ((L.rev h).ship b) C E) :
    Run b (L.bits h B C) (L.extra h C D E) := by
  have be : L.e ≠ b := fun he' => (L.rev h).e_out (he'.symm ▸ hb)
  have bf : L.f ≠ b := fun he' => (L.rev h).f_out (he'.symm ▸ hb)
  refine ⟨mt (L.extra_out h C D E hb).mp he.off,?_,?_⟩
  · intro f hf
    rcases L.splits f h with hm|hm|rfl|rfl
    · rw [L.bit_in h B C hm]
      exact hd.disjoint _ ((L.extra_in h C D E hm).mp hf)
    · rw [L.bit_out h B C hm]
      exact he.disjoint _ ((L.extra_out h C D E hm).mp hf)
    · rw [L.bit_e];exact (L.extra_e h C D E).mp hf
    rw [L.bit_f];exact he.disjoint _ ((L.extra_f h C D E).mp hf)
  intro P hP
  have left : constant L.graph P := by
    apply hd.connected
    intro g hg hp
    obtain ⟨f,rfl⟩ := (L.cases_label g).resolve_left hg
    have hn : f.val ≠ b := fun hh => L.only f.property (hh.symm ▸ hb)
    rw [agrees,L.ends_keep]
    apply hP _ hn
    rw [L.bit_in h B C f.property,L.extra_in h C D E f.property,L.ship_keep]
    exact hp
  have ax : P L.a ↔ P L.x := by
    apply (agrees_iff L.ax).mp
    apply hP _ be
    rw [L.bit_e,L.extra_e];cases C (L.rev h).link <;> simp
  have right : constant (L.rev h).graph P := by
    apply he.connected
    intro g hg hp
    rcases (L.rev h).cases_label g with rfl|⟨f,rfl⟩
    · have dy : P L.d ↔ P L.y := by
        apply (agrees_iff L.dy).mp
        apply hP _ bf
        rw [L.bit_f,L.extra_f];exact hp
      rw [agrees,(L.rev h).ends_link]
      exact ax.symm.trans ((left _ ((L.mem _).mpr L.left) _ ((L.mem _).mpr L.right)).trans dy)
    have hn : f.val ≠ b := fun hh => hg (((L.rev h).ship_keep f).symm.trans
      (congrArg (L.rev h).ship hh))
    rw [agrees,(L.rev h).ends_keep]
    apply hP _ hn
    rw [L.bit_out h B C f.property,L.extra_out h C D E f.property,(L.rev h).ship_keep]
    exact hp
  have full (i) (hi : i ∈ J.verts) : P i ↔ P L.x := by
    by_cases hu : i ∈ L.U
    · exact (left _ ((L.mem _).mpr hu) _ ((L.mem _).mpr L.left)).trans ax
    exact right _ (((L.rev h).mem _).mpr ((L.complement _ hi).mpr hu))
      _ (((L.rev h).mem _).mpr L.far)
  exact fun i hi j hj => (full i hi).trans (full j hj).symm

end Gap.Adaptive.Policy.Side
