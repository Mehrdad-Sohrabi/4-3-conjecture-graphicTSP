import Poly.PlainArm

/-! # Labels of the computed arms survive folding the terminals
The projection argument follows Gap.Ear.network, with its label choice
replaced by the exact tables emitted in the two scans.
-/
namespace Poly.Plain
open Poly.Layout Poly.Pathway Gap Gap.Links Gap.Separation Gap.Ear Finset
open scoped Classical

variable {V E : Type} [DecidableEq V]
    {L : Ends V E} {x y s t q : V} {a b : E}
    {l r : List V} {p : Pathway.Input} {I : V → ℕ} {J : E → Link}
    {w w' : Table} {F : Fin l.length → E} {H : Fin r.length → E}

theorem turns [Fintype V] [Fintype E] [DecidableEq E] {d : E}
    (m : Model I J L d p) (h : Trace L J q x s a (lv p I true) w l F)
    (h' : Trace L J q y t b (lv p I false) w' r H) :
    Turn (graph L) s t q x y l r := by
  have hu : ∀ z ∈ l, rate p I q < rate p I z := fun z hz => (smaller m).mp (h.bound z hz)
  have hd : ∀ z ∈ r, rate p I z < rate p I q := h'.bound
  have ha : q ∉ l := fun h => (hu _ h).false
  have hb : q ∉ r := fun h => (hd _ h).false
  have hs : s ≠ q := fun he => ha (he ▸ h.path.last)
  have ht : t ≠ q := fun he => hb (he ▸ h'.path.last)
  have hj : List.Disjoint l r := fun z hz hz' => (hu _ hz).not_ge (hd _ hz').le
  have hx : (graph L).Adj q x := by
    refine ⟨fun he => ha (he.symm ▸ h.path.first),a,?_⟩
    have he := h.joins ⟨0,h.path.nonempty⟩
    rw [h.first,h.path.zero] at he
    exact he
  have hy : (graph L).Adj q y := by
    refine ⟨fun he => hb (he.symm ▸ h'.path.first),b,?_⟩
    have he := h'.joins ⟨0,h'.path.nonempty⟩
    rw [h'.first,h'.path.zero] at he
    exact he
  have pl : Route (without (graph L) s t) x s l := h.path.remove
    (.inr (fun h₁ => hj h₁ h'.path.last))
  have pr : Route (without (graph L) s t) y t r := h'.path.remove
    (.inl (fun h₁ => hj h.path.last h₁))
  have e1 : (without (graph L) s t).Adj q x := ⟨hx,fun h => hs h.1.symm,fun h => ht h.1.symm⟩
  have e2 : (without (graph L) s t).Adj q y := ⟨hy,fun h => hs h.1.symm,fun h => ht h.1.symm⟩
  refine ⟨pl,pr,hx,hy,h.simple,h'.simple,ha,hb,hj,pl.prepend e1.symm (.step e2 pr),?_⟩
  refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr h.simple,
    List.nodup_cons.mpr ⟨hb,h'.simple⟩,?_⟩
  intro u hu v hv he
  subst v
  exact (List.disjoint_reverse_left.mpr (List.disjoint_cons_right.mpr ⟨ha,hj⟩)) hu hv

section
variable {z : V} {side : E → Bool} {u v : List (Option V)}

theorem project_labels [Fintype V] (hq : q ≠ z)
    (h : Turn (graph (split L z side)) (some z) none (some q)
        (far L z side q a) (far L z side q b) u v)
    (f : Arc u v → Option E)
    (hf : f (.inl ⟨0,h.left.nonempty⟩) = some a)
    (hg : f (.inr ⟨0,h.right.nonempty⟩) = some b)
    (hh : ∀ i, (split L z side).joins (f i) (source (some q) u v i) (target (some q) u v i)) :
    ∃ N : Network L z q side u v a b, ∀ i, f i = some (N.label i) := by
  have hw : ∀ i, (real L z side).Adj (source (some q) u v i) (target (some q) u v i) := by
    rintro (i|i)
    · exact arm_edge (G:=real L z side) ⟨h.start,fun e => hq (Option.some.inj e.1),fun e => Option.some_ne_none _ e.1⟩ h.left i
    · exact arm_edge (G:=real L z side) ⟨h.finish,fun e => hq (Option.some.inj e.1),fun e => Option.some_ne_none _ e.1⟩ h.right i
  have no : ∀ i, ∃ d, f i = some d := by
    intro i
    cases hx : f i with
    | some d => exact ⟨_,rfl⟩
    | none =>
      have hy := hh i
      rw [hx] at hy
      obtain ⟨_,h1,h2⟩ := hw i
      simp only [Ends.joins,Separation.split] at hy
      grind
  choose label hj using no
  have hinj : Function.Injective label := fun i j h₁ =>
    h.label_inj hh ((hj i).trans ((congrArg some h₁).trans (hj j).symm))
  have h1 := Option.some.inj ((hj _).symm.trans hf)
  have h2 := Option.some.inj ((hj _).symm.trans hg)
  have he (i) := (hj i) ▸ hh i
  have low : Ear.level q u v z = 0 := h.order.1
  have eq (w : Option V) : Ear.level q u v (project z w) = rank (some q) u v w := by
    cases w with
    | none => exact low.trans h.order.2.1.symm
    | some => rfl
  have down (i) : Ear.level q u v (toV z q u v i) < Ear.level q u v (fromV z q u v i) := by
    unfold toV fromV
    rw [Function.comp_apply,Function.comp_apply,eq,eq]
    exact h.order.2.2 i
  have out (i) : fromV z q u v i ≠ z := by
    intro e
    have hlt := down i
    rw [e,low] at hlt
    omega
  have restore (i) : some (fromV z q u v i) = source (some q) u v i := by
    have ho := out i
    unfold fromV at ho ⊢
    rw [Function.comp_apply] at ho ⊢
    cases hh : source (some q) u v i with
    | none => rw [hh] at ho; exact (ho rfl).elim
    | some => rfl
  refine ⟨⟨label,hinj,fun i => projected (he i),low,down,?_,?_,
    ⟨⟨_,h1⟩,⟨_,h2⟩⟩,?_,h.attached (project z) rfl⟩,hj⟩
  · intro i j heq hn
    apply h.outlets
    · rw [← restore,← restore,heq]
    · rw [← restore]
      exact mt Option.some.inj hn
  · intro i
    rw [← Option.some_inj,restore,h.center]
    exact or_congr
      ⟨fun he => (congrArg label he).trans h1, fun he => hinj (he.trans h1.symm)⟩
      ⟨fun he => (congrArg label he).trans h2, fun he => hinj (he.trans h2.symm)⟩
  · rintro (_|_)
    · obtain ⟨i,hi⟩ := h.left.last_edge (some q)
      have hd : target (some q) u v (.inl i) = some z := hi
      have hj := he (.inl i)
      rw [hd] at hj
      exact ⟨.inl i,by rw [toV,Function.comp_apply,hd];rfl,split_contacts hj⟩
    · obtain ⟨i,hi⟩ := h.right.last_edge (some q)
      have hd : target (some q) u v (.inr i) = none := hi
      have hj := he (.inr i)
      rw [hd] at hj
      exact ⟨.inr i,by rw [toV,Function.comp_apply,hd];rfl,second_contact hj⟩

end
end Poly.Plain
