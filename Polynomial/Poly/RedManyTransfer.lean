import Poly.RedManyMenu

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


private theorem sum_by_edge (E : List (ℕ × ℕ)) (h : E.Nodup)
    (x : List ℕ) (f : ℕ × ℕ → ℕ → ℕ) :
    ((List.range E.length).map fun i => f (E.getD i (0,0)) (x.getD i 0)).sum =
      ∑ e ∈ E.toFinset, f e (x.getD (E.idxOf e) 0) := by
  rw [← List.sum_toFinset _ List.nodup_range]
  symm
  refine sum_bij (fun e _ => E.idxOf e) ?_ ?_ ?_ ?_
  · intro e he
    exact List.mem_toFinset.mpr (List.mem_range.mpr
      (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp he)))
  · intro e he e' he' h₁
    have hl := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp he)
    have hr := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp he')
    calc
      e = E[E.idxOf e] := (List.getElem_idxOf hl).symm
      _ = E[E.idxOf e'] := by simp [h₁]
      _ = e' := List.getElem_idxOf hr
  · intro i hi
    have hil := List.mem_range.mp (List.mem_toFinset.mp hi)
    exact ⟨E[i],List.mem_toFinset.mpr (List.getElem_mem hil),h.idxOf_getElem i hil⟩
  · intro e he
    have hm := List.mem_toFinset.mp he
    simp [List.getD_eq_getElem?_getD,List.idxOf_lt_length_of_mem hm]

theorem put_restore3 (n : ℕ) (H J : MGraph) (hh : H.edges.Nodup) (hj : J.edges.Nodup)
    (hs : J.edges ⊆ H.edges) (x : List ℕ) :
    put n H (restore3 H J x) = put n J x := by
  unfold put mat MGraph.endsN
  apply List.map_congr_left
  intro i _
  apply List.map_congr_left
  intro j _
  let f (e : ℕ × ℕ) (v : ℕ) :=
    (if j = e.2 then if i = e.1 then v else 0 else 0) +
      (if j = e.1 then if i = e.2 then v else 0 else 0)
  refine (sum_by_edge _ hh _ f).trans (Eq.trans ?_ (sum_by_edge _ hj x f).symm)
  have eq (e) (he : e ∈ H.edges.toFinset) :
      (restore3 H J x).getD (H.edges.idxOf e) 0 =
        if J.edges.contains e then x.getD (J.edges.idxOf e) 0 else 0 := by
    have hm := List.mem_toFinset.mp he
    simp [restore3,List.getD_eq_getElem?_getD,List.idxOf_lt_length_of_mem hm]
  symm
  have hsub : J.edges.toFinset ⊆ H.edges.toFinset := fun _ hm => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hm))
  refine sum_congr rfl ?_ |>.trans (sum_subset (hsub) ?_)
  · intro e he
    rw [eq _ (hsub he)]
    simp [List.mem_toFinset.mp he]
  · intro e he hn
    rw [eq _ he]
    simp [f,show e ∉ J.edges by simpa using hn]


theorem permitted3 {level : Fin n → ℕ} {rs : Common} {S : Finset (Fin n)} {u : Station}
    (h : Permitted G S v level rs u) (t s : Trio) :
    Permitted G S v level rs ((cut3 u.1.1 s,t),u.2.1,[]) := by
  have hr := h.room
  refine ⟨⟨⟨hr.wf.1,fun e he => hr.wf.2 e (List.mem_filter.mp he).1⟩,hr.bound,hr.sites,
    fun i j he => hr.host i j (List.mem_filter.mp he).1⟩,h.root,h.crossing,h.descends,h.reserve⟩

private theorem earned3 {S : Finset (Fin n)}
    {level : Fin n → ℕ} {I : Type} [Fintype I] {rs : I → Common}
    {wt : I → ℝ} {z : ℝ} {u : Station} {t s : Trio}
    (ht : t ∈ Weave.trials u.1.1.verts)
    (hs : s ∈ skips3 u.1.1) (hn : u.1.1.edges.Nodup)
    (he : Earns G S v level rs wt ((cut3 u.1.1 s,t),u.2.1,[]) z) :
    Earns G S v level rs wt (u.1,u.2.1,u.2.2 ++ extra3 u.1.1) z := by
  let H := u.1.1
  let J := cut3 H s
  have hn' : J.edges.Nodup := hn.filter _
  obtain ⟨q,hq,hc⟩ := he
  refine ⟨q,?_,hc⟩
  intro i
  obtain ⟨A,hA,ha,hc'⟩ := hq i
  refine ⟨A,?_,ha,hc'⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hA
  refine List.mem_map.mpr ⟨restore3 H J x,?_,?_⟩
  · have hx' : x ∈ tables ((J,t),(0,0),[]) := hx
    have hxt : restore3 H J x ∈ table3 H t s :=
      List.mem_map.mpr ⟨x,hx',rfl⟩
    have hu : restore3 H J x ∈ extra3 H :=
      List.mem_flatMap.mpr ⟨t,ht,List.mem_flatMap.mpr ⟨s,hs,hxt⟩⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hu)))))
  · unfold Weave.extend
    rw [put_restore3 n H J hn hn' (fun _ hh => (List.mem_filter.mp hh).1) x]
    rfl

theorem red_three_registered {t s : Trio} {z : ℝ}
    (ht : t ∈ Weave.trials (vertices d (name d C k)))
    (hs : s ∈ skips3 (room (graphInput G,d) (name d C k)))
    (he : Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
        ((cut3 (room (graphInput G,d) (name d C k)) s,t),
          firstExit (graphInput G,d) w (name d C k),[]) z) :
    RedEarns3 d X w v l k z := by
  exact earned3 (u:=redStation (graphInput G,d) w (name d C k)) ht hs
    ((nodup_edgesOfInput _).filter _) he

end Poly.Layout.Physical
