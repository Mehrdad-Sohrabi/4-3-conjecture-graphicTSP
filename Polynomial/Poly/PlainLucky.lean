import Poly.PlainProper

/-! # A locally payable pair in the fixed bipolar order -/
namespace Poly.Plain
open Poly.Layout Poly.Pathway Gap Gap.Links Gap.Separation Gap.Ear Finset
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {L : Ends V E} {p : Pathway.Input}
    {K D W : Finset V} {q : ↥D} {f : V → V} {s : E → Bool} {e : E}
    {I : Option (Option ↥D) → ℕ} {J : Option (Live L K D) → Link}

abbrev Spot (q : ↥D) (a : Live L K D) := hits (Ear.core L K D) (some q) a

theorem spot_iff (a : Live L K D) :
    Spot q a ↔ hits L q.val a.val := by simp only [Spot,hits,Ear.core,view_some]

def Spare (K D : Finset V) (q : ↥D) (R : Rim L q.val) (a b e : E) :=
  hits L q.val e ∧ ¬live L K D e ∧ R.port e ≠ R.port a ∧ R.port e ≠ R.port b

def Direct (q : ↥D) (R : Rim L q.val) (a b : Live L K D) :=
  R.port a.val ≠ R.port b.val ∧ (Circle.Close (R.port a.val) (R.port b.val) ∨
    R.chord (R.port a.val) (R.port b.val) ∨ ∃ e, Spare K D q R a.val b.val e)

def Candidate (p : Pathway.Input) (I : Option (Option ↥D) → ℕ)
    (J : Option (Live L K D) → Link) (q : ↥D) (a b : Live L K D) :=
  job I J (some q) a b ∈ jobs p ∧ Spot q a ∧ Spot q b

theorem off_spare {R : Rim L q.val} {a b : Live L K D}
    (hw : hanging L K D q.val W) (he : Ear.boundary L W e)
    (ho : R.port e ≠ R.port a.val ∧ R.port e ≠ R.port b.val) :
    Spare K D q R a.val b.val e := by
  obtain ⟨i,hi,hj⟩ := hw.attached.contact he
  obtain ⟨hk,hd⟩ := mem_sdiff.mp (hw.1 hi)
  refine ⟨?_,?_,ho⟩ <;> unfold Ends.joins at hj
  · unfold hits; tauto
  unfold live
  grind

variable (m : Model I J (Layer.pair L K D s) none p)
    (hl : ∀ e, L.a e ≠ L.b e) (hb : Block L K D f)
    (hr : Ear.Request L K s) (R : Rim L q.val) (ha : Adequate R)
include m hl hb hr ha

theorem any_distinct :
    ∃ a b, Candidate p I J q a b ∧ R.port a.val ≠ R.port b.val := by
  have h : PortConnected (mainSites K D q R) (fun _ _ => True) := by
    rintro _ _ ⟨i,hi⟩ ⟨j,hj⟩ _ _
    exact ⟨_,hi,_,hj,trivial⟩
  obtain ⟨a,b,hj,h₁,h₂,hn,_⟩ := feasible_job m (core_loopless hl) (Option.some_ne_none q)
    (h.allowed (port:=site R) rfl (hb.two hr q R ha))
  exact ⟨a,b,⟨hj,h₁,h₂⟩,hn⟩

theorem lucky (hc : Lucky K D q R) :
    ∃ a b, Candidate p I J q a b ∧ Direct q R a b := by
  have h₂ := hb.two hr q R ha
  by_cases ht : (mainSites K D q R).card = 2
  · obtain ⟨a,b,hj,hn⟩ := any_distinct m hl hb hr R ha
    refine ⟨a,b,hj,hn,?_⟩
    by_cases hx : Circle.Close (R.port a.val) (R.port b.val)
    · exact .inl hx
    right
    rcases ha.rescue _ _ hn hx with h|⟨e,he,hu,hv⟩
    · exact .inl h
    refine .inr ⟨e,he,?_,hu,hv⟩
    intro he'
    have heq : {R.port a.val,R.port b.val} = mainSites K D q R :=
      eq_of_subset_of_card_le (insert_subset (mem_main R a hj.2.1)
        (singleton_subset_iff.mpr (mem_main R b hj.2.2))) (by simp [ht,hn])
    have hm : R.port e ∈ mainSites K D q R := mem_main R ⟨e,he'⟩ ((spot_iff _).mpr he)
    simp [← heq,hu,hv] at hm
  rcases hc with hc|ht'|⟨W,hw⟩
  · obtain ⟨a,b,hj,hu,hv,hn,hx⟩ := feasible_job m (core_loopless hl) (Option.some_ne_none q)
      (hc.allowed (port:=site R) rfl h₂)
    exact ⟨a,b,⟨hj,hu,hv⟩,hn,.inl hx⟩
  · exact (ht ht').elim
  obtain ⟨u,v,hu,hv,hn⟩ := ha.two W hw.attached
  have h₃ : 3 ≤ (mainSites K D q R).card := by omega
  obtain ⟨a,b,hj,h₁,h₂,hne,hx⟩ := feasible_job m (core_loopless hl) (Option.some_ne_none q)
    ((connected_except_pair h₃ hn).allowed (port:=site R) rfl h₂)
  refine ⟨a,b,⟨hj,h₁,h₂⟩,hne,.inr (.inr ?_)⟩
  rcases hx with hx|hx
  · exact ⟨u,off_spare hw hu hx⟩
  exact ⟨v,off_spare hw hv hx⟩

end Poly.Plain
