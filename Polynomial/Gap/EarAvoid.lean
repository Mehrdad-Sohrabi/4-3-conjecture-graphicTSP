import Gap.EarMenger

/-!
# Routing from incidence labels after a vertex deletion

Each start is the far endpoint of a label at q. The far endpoints may
repeat. A pair routed in the deletion graph has disjoint vertex lists
and avoids q. The two targets can therefore be joined through q with
the prescribed turn.
-/
noncomputable section
namespace Gap.Ear
open Finset
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {s t x y z q : V} {u : I → V}
  {l : List V}

def away (G : SimpleGraph V) (q : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ≠ q ∧ y ≠ q
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma Route.mono {H : SimpleGraph V} (h : Route G x y l) (he : G ≤ H) : Route H x y l := by
  induction h with
  | one => exact .one _
  | step h _ ih => exact .step (he h) ih

lemma Route.drop (h : Route G x y l) (hz : z ∈ l) :
    ∃ m, Route G z y m ∧ m.Nodup ∧ ∀ v ∈ m, v ∈ l := by
  have simple {x y l} (h : Route G x y l) :
      ∀ z ∈ l, ∃ m, Route G z y m ∧ m.Nodup ∧ ∀ v ∈ m, v ∈ l := by
    induction h with
    | one x =>
      intro z hz
      rw [List.mem_singleton.mp hz]
      exact ⟨[x],.one _,by simp,fun _ h => h⟩
    | @step x a y l he p ih =>
      intro z hz
      by_cases hz' : z ∈ l
      · obtain ⟨m,q,hn,hs⟩ := ih z hz'
        exact ⟨m,q,hn,fun v hv => List.mem_cons_of_mem _ (hs v hv)⟩
      obtain rfl := (List.mem_cons.mp hz).resolve_right hz'
      obtain ⟨m,q,hn,hs⟩ := ih a p.first
      refine ⟨_ :: m,.step he q,List.nodup_cons.mpr ⟨fun h => hz' (hs _ h),hn⟩,?_⟩
      intro v hv
      exact List.mem_cons.mpr ((List.mem_cons.mp hv).imp_right (hs _))
  exact simple h z hz

lemma Route.avoid (h : Route G x y l) (hn : q ∉ l) : Route (away G q) x y l := by
  induction h with
  | one => exact .one _
  | step he p ih =>
    obtain ⟨hne,hrest⟩ := ((not_congr List.mem_cons).trans not_or).mp hn
    exact .step ⟨he,Ne.symm hne,fun e => hrest (e ▸ p.first)⟩ (ih hrest)

lemma Route.out (h : Route (away G q) x y l) (hx : x ≠ q) : q ∉ l := by
  induction h with
  | one => simpa using hx.symm
  | step he _ ih => exact ((not_congr List.mem_cons).trans not_or).mpr ⟨hx.symm,ih he.2.2⟩

lemma Route.prepend {m : List V} {w : V} (h : Route G x y l)
    (he : G.Adj x w) (p : Route G w z m) : Route G y z (l.reverse ++ m) := by
  induction h generalizing w m with
  | one => exact .step he p
  | step ha _ ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih ha.symm (.step he p)

variable [Fintype V] [DecidableEq V]

lemma deleting (hg : TwoConnected G) (hx : x ≠ q) (hy : y ≠ q) :
    ∃ l, Route G x y l ∧ l.Nodup ∧ q ∉ l := by
  let S := univ.filter fun v => ∃ l, Route (away G q) v y l ∧ v ≠ q
  have hq : q ∉ S := by simp [S]
  have h : x ∈ S := by
    by_contra hn
    obtain ⟨a,ha,b,hb,hbq,he⟩ := hg q S hq
      ⟨y,mem_filter.mpr ⟨mem_univ _,[y],.one _,hy⟩⟩ ⟨x,hn,hx⟩
    obtain ⟨l,p,haq⟩ := (mem_filter.mp ha).2
    exact hb (mem_filter.mpr ⟨mem_univ _,b::l,.step ⟨he.symm,hbq,haq⟩ p,hbq⟩)
  obtain ⟨l,p,_⟩ := (mem_filter.mp h).2
  obtain ⟨m,r,hn,_⟩ := p.drop p.first
  exact ⟨m,r.mono (fun _ _ h => h.1),hn,r.out hx⟩

theorem starts_unblocked (hg : TwoConnected G) (hst : s ≠ t)
    (hs : s ≠ q) (ht : t ≠ q)
    (hlabels : ∀ i, G.Adj q (u i))
    (hall : ∀ v, G.Adj q v → ∃ i, u i = v) :
    (∀ i, ToEither (away G q) s t (u i)) ∧ Unblocked (away G q) u s t := by
  have hp (i : I) : ToEither (away G q) s t (u i) := by
    obtain ⟨l,p,_,hn⟩ := deleting hg (hlabels i).ne.symm hs
    exact ⟨s,l,p.avoid hn,.inl rfl⟩
  refine ⟨hp,?_⟩
  intro r
  by_cases hr : r = q
  · subst r
    obtain ⟨l,p,_,_⟩ := deleting hg ht.symm hst
    cases p with
    | one => exact (hs rfl).elim
    | @step _ v _ _ he _ =>
      obtain ⟨i,rfl⟩ := hall v he
      obtain ⟨z,m,hp,hz⟩ := hp i
      exact ⟨i,fun h => hp.out he.ne.symm (h _ _ hp hz)⟩
  have htgt : ∃ z, (z = s ∨ z = t) ∧ z ≠ r ∧ z ≠ q := by
    by_cases h : s = r
    · exact ⟨t,.inr rfl,fun e => hst (h.trans e.symm),ht⟩
    exact ⟨s,.inl rfl,h,hs⟩
  obtain ⟨z,hz,hzr,hzq⟩ := htgt
  obtain ⟨l,p,hn,ho⟩ := deleting hg (Ne.symm hr) hzr
  cases p with
  | one => exact (hzq rfl).elim
  | @step _ v _ m he h =>
    obtain ⟨i,rfl⟩ := hall v he
    exact ⟨i,fun hb => (((not_congr List.mem_cons).trans not_or).mp ho).2
      (hb _ _ (h.avoid (List.nodup_cons.mp hn).1) hz)⟩

end Gap.Ear
