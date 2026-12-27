import Poly.PlainNetwork

namespace Poly.Plain
open Poly.Layout Poly.Pathway GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Job := ℕ × Link × Link
abbrev EJ := encPair encUnary (encPair EK EK)
abbrev Arms := Table × Table
abbrev EA := encPair ET ET

def traceBoth (p : Pathway.Input) (j : Job) : Arms :=
  (walk (p,true) (other j.1 j.2.1) j.2.1,walk (p,false) (other j.1 j.2.2) j.2.2)

theorem trace_time : ComputableInPolyTime
    (fun t : Pathway.Input × Job => traceBoth t.1 t.2) (encPair EPath EJ) EA := by
  have ha := fst EPath EJ
  have hq := (snd EPath EJ).fst'
  have hi := (snd EPath EJ).snd'.fst'
  have hj := (snd EPath EJ).snd'.snd'
  exact (walk_time.comp ((ha.prod (const true)).prod ((other' hq hi).prod hi))).prod
    (walk_time.comp ((ha.prod (const false)).prod ((other' hq hj).prod hj)))

theorem trace_machine : RunsInPolyTime (encPair EPath EJ) EA
    (fun t : Pathway.Input × Job => traceBoth t.1 t.2) :=
  runsInPolyTime_of_computableInPolyTime trace_time

end Poly.Plain

namespace Poly.Plain
open Poly.Layout Poly.Pathway Gap Gap.Links Gap.Separation Gap.Ear Finset
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {L : Ends V E} {p : Pathway.Input} {I : Option V → ℕ} {J : Option E → Link}
    {z q : V} {a b : E} {s : E → Bool}

def Runs (J : Option E → Link) {u v : List (Option V)}
    (N : Network L z q s u v a b) (out : Arms) : Prop :=
  out.1 = ((List.ofFn (fun i => N.label (.inl i))).map (J ∘ some)).reverse ∧
  out.2 = ((List.ofFn (fun i => N.label (.inr i))).map (J ∘ some)).reverse

abbrev job (I : Option V → ℕ) (J : Option E → Link) (q : V) (a b : E) : Job :=
  (I (some q), J (some a), J (some b))

def Legal (p : Pathway.Input) (j : Job) := fitsTurn p.1 j.1 j.2 = true

theorem tracing (m : Model I J (Separation.split L z s) none p) (hq : q ≠ z)
    (ha : L.a a = q ∨ L.b a = q) (hb : L.a b = q ∨ L.b b = q)
    (hl : Legal p (job I J q a b)) :
    a ≠ b ∧ ∃ u v, Turn (graph (Separation.split L z s)) (some z) none (some q)
        (far L z s q a) (far L z s q b) u v ∧
      ∃ N : Network L z q s u v a b, Runs J N (traceBoth p (job I J q a b)) := by
  have opp (d : E) (hd : L.a d = q ∨ L.b d = q) :
      other (I (some q)) (J (some d)) = I (far L z s q d) :=
    m.opp ((at_q hq d).mpr hd)
  simp only [Legal,job,fitsTurn,opp a ha,opp b hb,Bool.and_eq_true,decide_eq_true_eq] at hl
  have hne : a ≠ b := by rintro rfl; exact hl.1.not_ge hl.2.le
  have hu : lv p I true (far L z s q a) < lv p I true (some q) := (smaller m).mpr hl.1
  have hd : lv p I false (far L z s q b) < lv p I false (some q) := hl.2
  obtain ⟨u,F,hf⟩ := arm m (far_end hq ha) hu
  obtain ⟨v,H,hh⟩ := arm m (far_end hq hb) hd
  have ht := turns m hf hh
  let f : Arc u v → Option E := Sum.elim F H
  have hj : ∀ i, (Separation.split L z s).joins (f i) (source (some q) u v i)
      (target (some q) u v i) := by
    rintro (i|i)
    · exact hf.joins i
    exact hh.joins i
  obtain ⟨N,hN⟩ := project_labels hq ht f hf.first hh.first hj
  refine ⟨hne,u,v,ht,N,?_⟩
  have hF : F = fun i => some (N.label (.inl i)) := funext fun i => hN (.inl i)
  have hH : H = fun i => some (N.label (.inr i)) := funext fun i => hN (.inr i)
  simp only [Runs,traceBoth,job,opp a ha,opp b hb,hf.output,hh.output,hF,hH,List.map_ofFn]
  exact ⟨rfl,rfl⟩

end Poly.Plain
