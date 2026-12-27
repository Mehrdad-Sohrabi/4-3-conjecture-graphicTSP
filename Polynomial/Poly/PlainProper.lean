import Poly.PlainJobs
namespace Poly.Plain
open Poly.Layout Poly.Pathway Gap Gap.Links Gap.Separation Gap.Ear Finset
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {L : Ends V E} {p : Pathway.Input} {I : Option V → ℕ} {J : Option E → Link}
    {z q : V} {a b : E} {s : E → Bool} {j : Job} {u : Link}

theorem feasible_job (m : Model I J (Separation.split L z s) none p)
    (hl : ∀ e, L.a e ≠ L.b e) (hq : q ≠ z)
    {A : E → E → Prop} (hc : Allowed L q A) :
    ∃ a b, job I J q a b ∈ jobs p ∧ hits L q a ∧ hits L q b ∧ A a b := by
  let H := Separation.split L z s
  let f := rate p I
  let c (a : E) := decide (f (some q) < f (far L z s q a))
  have lift (x) (hx : (graph H).Adj (some q) x) :
      ∃ a, far L z s q a = x ∧ hits L q a := by
    obtain ⟨_,_|a,ha⟩ := hx
    · simp [H,Ends.joins,Separation.split,hq.symm] at ha
    exact ⟨a,far_unique hl hq ha,(at_q (side:=s) hq _).mp (by
      change H.a _ = _ ∨ H.b _ = _
      unfold Ends.joins at ha
      tauto)⟩
  have hpr : Proper L q c := by
    rintro (_|_)
    · obtain ⟨x,hx,hr⟩ := m.fit.previous (x:=some q) (Option.some_ne_none _)
      obtain ⟨a,ha,hi⟩ := lift x hx
      change f x < f (some q) at hr
      exact ⟨a,by simp [c,ha,hr.not_gt],hi⟩
    obtain ⟨x,hx,hr⟩ := m.fit.following (x:=some q) (mt Option.some.inj hq)
    obtain ⟨a,ha,hi⟩ := lift x hx
    change f (some q) < f x at hr
    exact ⟨a,by simp [c,ha,hr],hi⟩
  obtain ⟨a,b,hu,hd,ha,hb,hg⟩ := hc c hpr
  refine ⟨a,b,(jobs_iff m).mpr ⟨q,hq,a,b,rfl,ha,hb,?_⟩,ha,hb,hg⟩
  have opp (d : E) (hd : hits L q d) :
      other (I (some q)) (J (some d)) = I (far L z s q d) := m.opp ((at_q hq d).mpr hd)
  simp only [Legal,fitsTurn,opp a ha,opp b hb,Bool.and_eq_true,decide_eq_true_eq]
  have hn : far L z s q b ≠ some q := by
    have hi := far_end (side:=s) hq hb
    have hj := split_loopless (z:=z) (side:=s) hl (some b)
    unfold Ends.joins at hi
    grind
  exact ⟨of_decide_eq_true hu,lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hd))
    (m.fit.inj.ne hn)⟩

end Poly.Plain
