import Gap.AdaptiveHeld

/-! An inactive ring with a protected pair and a distinct third exit. -/
noncomputable section

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Links Circle.Stem Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} {Z T : Finset V}
    {p q : ↥(fiber k)} {i j : X.Wire}

variable {t : X.Wire}

theorem quiet_triple (hr : C.RingMember k) (hex : ¬ C.Exceptional k)
    (ha : X.EffectiveCorners k) (hd : X.Down k) (hl : X.LinkedExits k)
    (hout : X.outs k = {i,j,t}) (hi : X.a i = p.val) (hj : X.a j = p.val) (ht : X.a t = q.val)
    (hij : i ≠ j) (hne : p ≠ q) (dp : (neigh (inside k) p).card = 2)
    (hq : ∀ v, Inner p q v → ¬X.Active k v.val) :
    X.ReadyFare k ∅ (base k) := by
  have hi' : i ∈ X.outs k := by simp [hout]
  have hj' : j ∈ X.outs k := by simp [hout]
  have ht' : t ∈ X.outs k := by simp [hout]
  have hit : i ≠ t := fun h => hne (Subtype.ext (hi.symm.trans ((congrArg X.a h).trans ht)))
  have hjt : j ≠ t := fun h => hne (Subtype.ext (hj.symm.trans ((congrArg X.a h).trans ht)))
  have he := X.linked_active C.subcubic ht' hi' ht hi hne.symm (hl _ ht' _ hi')
  have hactive : (X.face k).Effective q := X.face_active q.property he
  have hquiet (v) (hv : Inner p q v) : ¬(X.face k).Effective v :=
    fun h => hq _ hv (X.active_face C.subcubic h)
  have hs := X.terminal_strict hr hex ha hne dp hq
  obtain ⟨e,rfl,hpe,hte⟩ := X.face_exit hi'
  obtain ⟨d,rfl,hpd,htd⟩ := X.face_exit hj'
  obtain ⟨f,rfl,hqf,htf⟩ := X.face_exit ht'
  have hed : e ≠ d := fun h => hij (congrArg _ h)
  have hef : f ≠ e := fun h => hit (congrArg _ h.symm)
  have hdf : f ≠ d := fun h => hjt (congrArg _ h.symm)
  let T : Finset ↥X.labels := {e,d}
  have hp (g) (hg : g ∈ T) : Exit (X.face k) p g := by
    simp only [T,mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact ⟨hpe.incident,hpe.site.trans (Subtype.ext hi)⟩
    exact ⟨hpd.incident,hpd.site.trans (Subtype.ext hj)⟩
  have hsafe : Safe (X.face k).a (X.face k).b (X.face k).z (picked T) :=
    ⟨e,f,_,_,by simp [T,picked],by simp [T,picked,hef,hdf],hte,htf,hl _ hi' _ ht'⟩
  apply Mobile.map (Source.strict_held hp (card_pair hed) hsafe hactive hne hquiet hs)
  rintro I inst w B _ hw ⟨hbody,hsat⟩
  apply X.fare_body hd hw hbody (fun _ => false)
  · intro i _
    obtain ⟨g,hg,hbit⟩ := hsat i
    refine ⟨g,?_,.inr hbit⟩
    simp [T] at hg
    simp [hout];tauto
  have hcard : (X.outs k).card = 3 := by simp [hout,hij,hit,hjt]
  simp only [price,Bool.false_eq_true,ite_false,sum_const,hcard,nsmul_eq_mul,
    Fintype.card_coe,base]
  norm_num

end Gap.Ear.Wiring
