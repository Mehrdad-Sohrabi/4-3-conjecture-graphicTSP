import Poly.PlainRank

namespace Poly.Plain
open Poly.Layout Poly.Pathway Gap Gap.Links Gap.Separation Gap.Ear Finset

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {L : Ends V E} {p : Pathway.Input} {I : V → ℕ} {J : E → Link} {d a : E} {q x : V}
    {b : Bool} {k : ℕ}

structure Trace (L : Ends V E) (J : E → Link) (q x t : V) (a : E) (r : V → ℕ)
    (w : Table) (l : List V) (F : Fin l.length → E) : Prop where
  path : Route (graph L) x t l
  bound : ∀ y ∈ l, r y < r q
  simple : l.Nodup
  first : F ⟨0,path.nonempty⟩ = a
  joins : ∀ i, L.joins (F i) (src q l i) (dst q l i)
  output : w = ((List.ofFn F).map J).reverse

variable (m : Model I J L d p)
include m

theorem follow (h : L.joins a q x) (hr : lv p I b x < lv p I b q)
    (hs : lv p I b x ≤ k) (u : Table) :
    ∃ l F, Trace L J q x (top L d b) a (lv p I b) (((next (p,b))^[k] (I x,J a :: u)).2.take l.length) l F ∧
      ((next (p,b))^[k] (I x,J a :: u)).2 = ((List.ofFn F).map J).reverse ++ u := by
  induction k generalizing a q x u with
  | _ =>
    by_cases ht : x = top L d b
    · refine ⟨[x],fun _ => a,⟨ht ▸ Route.one x,?_,by simp,rfl,?_,?_⟩,?_⟩
      · simpa using hr
      · intro i
        have hi : i = 0 := Fin.ext (by change i.val = 0; have ht : i.val < 1 := i.isLt; omega)
        rw [hi]
        exact h
      all_goals
        simp only [Function.iterate_fixed (still m ht _),List.length_singleton]
        simp [List.ofFn_succ]
    · obtain ⟨c,y,hc,hy,he⟩ := moves m ht (J a :: u)
      first | omega | skip
      all_goals
        rename_i k ih
        rw [Function.iterate_succ_apply,he]
        obtain ⟨l,F,hf,hg⟩ := ih hc hy (by omega) (J a :: u)
        let F' : Fin (x :: l).length → E := Fin.cons a F
        have ho :
            ((next (p,b))^[k] (I y,J c :: J a :: u)).2 = ((List.ofFn F').map J).reverse ++ u := by
          rw [hg]
          simp [F']
        have hn : x ≠ y := by rintro rfl; omega
        refine ⟨x::l,F',⟨.step ⟨hn,c,hc⟩ hf.path,?_,?_,?_,?_,?_⟩,ho⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact hr
          exact (hf.bound z hz).trans hr
        · exact List.nodup_cons.mpr ⟨fun hm => (hf.bound _ hm).false,hf.simple⟩
        · exact Fin.cons_zero ..
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact h
          change L.joins (Fin.cons (α:=fun _ => E) a F j.succ) (src x l j) (dst x l j)
          rw [Fin.cons_succ]
          exact hf.joins j
        rw [ho]
        have hlen : ((List.ofFn F').map J).reverse.length = (x::l).length := by simp
        exact List.take_left' hlen
  
theorem arm (h : L.joins a q x) (hr : lv p I b x < lv p I b q) :
    ∃ l F, Trace L J q x (top L d b) a (lv p I b) (walk (p,b) (I x) (J a)) l F := by
  have hs : lv p I b x ≤ p.1.2.length := by
    cases b
    · exact bounded m x
    exact Nat.sub_le _ _
  obtain ⟨l,F,hf,hg⟩ := follow m h hr hs []
  exact ⟨l,F,{ hf with output := hg.trans (List.append_nil _) }⟩

end Poly.Plain
