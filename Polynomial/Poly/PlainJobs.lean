import Poly.PlainPair
import Poly.DispatchIsolation

/-! # Enumerating all routable central pairs in one fixed bipolar order -/
namespace Poly.Plain
open Poly.Layout Poly.Pathway GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

def nearby (p : Pathway.Input) (q : ℕ) := near (p,q,[])
def jobsAt (p : Pathway.Input) (q : ℕ) : List Job :=
  (nearby p q).flatMap fun i =>
    ((nearby p q).filter fun j => fitsTurn p.1 q (i,j)).map fun j => (q,i,j)

def jobs (p : Pathway.Input) :=
  (p.1.2.filter fun q => q != p.1.1.2.1 && q != p.1.1.2.2).flatMap (jobsAt p)

variable {α : Type} {e : α ↪ List Bool} {q : α → ℕ} {p : α → Pathway.Input}

@[fun_prop] theorem nearby_time (hp : ComputableInPolyTime p e EPath)
    (hq : ComputableInPolyTime q e encUnary) :
    ComputableInPolyTime (fun x => nearby (p x) (q x)) e ET :=
  near_time.comp (hp.prod (hq.prod (const [])))

@[fun_prop] theorem jobsAt_time (hp : ComputableInPolyTime p e EPath)
    (hq : ComputableInPolyTime q e encUnary) :
    ComputableInPolyTime (fun x => jobsAt (p x) (q x)) e (encList EJ) := by
  have ht : ComputableInPolyTime (fun z : Pathway.Input × ℕ => jobsAt z.1 z.2)
      (encPair EPath encUnary) (encList EJ) := by
    unfold jobsAt fitsTurn EJ
    fun_prop
  exact ht.comp (hp.prod hq)

theorem jobs_time : ComputableInPolyTime jobs EPath (encList EJ) := by
  unfold jobs
  fun_prop

end Poly.Plain
namespace Poly.Plain
open Poly.Layout Poly.Pathway Gap Gap.Links Gap.Separation Gap.Ear Finset
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {L : Ends V E} {p : Pathway.Input} {I : Option V → ℕ} {J : Option E → Link}
    {z q : V} {a b : E} {s : E → Bool} {j : Job} {u : Link}

abbrev hits (L : Ends V E) (q : V) (a : E) := L.a a = q ∨ L.b a = q

variable (m : Model I J (Separation.split L z s) none p)
include m

theorem near_ok (hq : q ≠ z) :
    u ∈ nearby p (I (some q)) ↔ ∃ a, J (some a) = u ∧ hits L q a := by
  rw [nearby,m.nearby]
  constructor
  · rintro ⟨(_|a),rfl,h⟩
    · simp [Separation.split,hq.symm] at h
    exact ⟨a,rfl,(at_q hq _).mp h⟩
  rintro ⟨a,rfl,ha⟩
  exact ⟨_,rfl,(at_q hq _).mpr ha⟩

theorem jobs_iff :
    j ∈ jobs p ↔ ∃ q, q ≠ z ∧ ∃ a b, j = job I J q a b ∧
      hits L q a ∧ hits L q b ∧ Legal p j := by
  have h₁ : p.1.1.2.1 = I none := m.fit.first.symm
  have h₂ : p.1.1.2.2 = I (some z) := m.fit.last.symm
  simp only [jobs,List.mem_flatMap,List.mem_filter,Bool.and_eq_true,bne_iff_ne,h₁,h₂,jobsAt,
    List.mem_map]
  constructor
  · rintro ⟨i,⟨hi,hn,hz⟩,a,ha,b,⟨hb,hl⟩,rfl⟩
    obtain ⟨_|q,rfl⟩ := (m.fit.graph.names _).mp hi
    · exact (hn rfl).elim
    have hq : q ≠ z := fun h => hz (by rw [h])
    obtain ⟨a,rfl,h₁⟩ := (near_ok m hq).mp ha
    obtain ⟨b,rfl,h₂⟩ := (near_ok m hq).mp hb
    exact ⟨q,hq,a,b,rfl,h₁,h₂,hl⟩
  rintro ⟨q,hq,a,b,rfl,ha,hb,hl⟩
  refine ⟨I (some q),⟨m.fit.graph.named _,m.fit.graph.inj.ne (Option.some_ne_none _),
    m.fit.graph.inj.ne (mt Option.some.inj hq)⟩,_,(near_ok m hq).mpr ⟨a,rfl,ha⟩,
    _,⟨(near_ok m hq).mpr ⟨b,rfl,hb⟩,hl⟩,rfl⟩

end Poly.Plain
