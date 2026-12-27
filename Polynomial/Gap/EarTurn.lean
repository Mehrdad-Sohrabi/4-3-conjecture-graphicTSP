import Gap.EarAvoid

/-!
# Simple first ears with prescribed turns

The certificate includes the two disjoint sides in their actual
attachment order and a repetition-free path between the two targets.
The constructed path never uses the edge between the targets.
-/
noncomputable section
namespace Gap.Ear
open Finset
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {s t x y q : V} {u : I → V}
  {l : List V}

def without (G : SimpleGraph V) (s t : V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ ¬(i = s ∧ j = t) ∧ ¬(i = t ∧ j = s)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2.2 e.symm,fun e => h.2.1 e.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma Route.edges {H : SimpleGraph V} (h : Route G x y l)
    (he : ∀ i ∈ l, ∀ j ∈ l, G.Adj i j → H.Adj i j) : Route H x y l := by
  induction h with
  | one => exact .one _
  | @step i j k l hij p ih =>
    exact .step (he i (by simp) j (List.mem_cons_of_mem _ p.first) hij)
      (ih (fun _ hi _ hj => he _ (List.mem_cons_of_mem _ hi) _ (List.mem_cons_of_mem _ hj)))

lemma Route.remove (h : Route G x y l) (hn : s ∉ l ∨ t ∉ l) : Route (without G s t) x y l := by
  refine h.edges fun i hi j hj he => ⟨he,?_,?_⟩
  · rintro ⟨rfl,rfl⟩
    tauto
  · rintro ⟨rfl,rfl⟩
    tauto

structure Turn (G : SimpleGraph V) (s t q x y : V) (l m : List V) : Prop where
  left : Route (without G s t) x s l
  right : Route (without G s t) y t m
  start : G.Adj q x
  finish : G.Adj q y
  nodup₁ : l.Nodup
  nodup₂ : m.Nodup
  avoids₁ : q ∉ l
  avoids₂ : q ∉ m
  disjoint : List.Disjoint l m
  path : Route (without G s t) s t (l.reverse ++ q :: m)
  simple : (l.reverse ++ q :: m).Nodup

lemma Pair.turn (h : Pair (away G q) s t x y)
    (hs : s ≠ q) (ht : t ≠ q) (hx : G.Adj q x) (hy : G.Adj q y) :
    ∃ l m, Turn G s t q x y l m := by
  obtain ⟨l,m,p,r,hl,hm,d⟩ := h
  have h1 := p.out hx.ne.symm
  have h2 := r.out hy.ne.symm
  have p' : Route (without G s t) x s l :=
    (p.mono (show away G q ≤ G from fun _ _ e => e.1)).remove
      (.inr (fun h => d h r.last))
  have r' : Route (without G s t) y t m :=
    (r.mono (show away G q ≤ G from fun _ _ e => e.1)).remove
      (.inl (fun h => d p.last h))
  have e1 : (without G s t).Adj q x := ⟨hx,fun h => hs h.1.symm,fun h => ht h.1.symm⟩
  have e2 : (without G s t).Adj q y := ⟨hy,fun h => hs h.1.symm,fun h => ht h.1.symm⟩
  refine ⟨l,m,p',r',hx,hy,hl,hm,h1,h2,d,p'.prepend e1.symm (.step e2 r'),?_⟩
  refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hl,List.nodup_cons.mpr ⟨h2,hm⟩,?_⟩
  intro a ha b hb he
  subst b
  exact (List.disjoint_reverse_left.mpr (List.disjoint_cons_right.mpr ⟨h1,d⟩)) ha hb

variable [Fintype V] [DecidableEq V]

/-- A nontrivial bipartition of the labels at q routes every pair
across it. The graph is only required to be nonseparable before the
dummy edge is removed. -/
theorem turn_cut (hg : TwoConnected G) (hst : s ≠ t) (hs : s ≠ q) (ht : t ≠ q)
    (hlabels : ∀ i, G.Adj q (u i)) (hall : ∀ v, G.Adj q v → ∃ i, u i = v) :
    ∃ p : I → Prop, (∃ i, p i) ∧ (∃ j, ¬p j) ∧
      ∀ i j, p i → ¬p j → ∃ l m, Turn G s t q (u i) (u j) l m := by
  obtain ⟨ha,hb⟩ := starts_unblocked hg hst hs ht hlabels hall
  obtain ⟨p,h1,h2,h⟩ := routable_cut hst ha hb
  exact ⟨p,h1,h2,fun i j hi hj => (h i j hi hj).turn hs ht (hlabels i) (hlabels j)⟩

theorem turn (hg : TwoConnected G) (hst : s ≠ t) (hs : s ≠ q) (ht : t ≠ q)
    (hlabels : ∀ i, G.Adj q (u i)) (hall : ∀ v, G.Adj q v → ∃ i, u i = v)
    {allow : I → I → Prop} (hc : Connected allow) :
    ∃ i j l m, allow i j ∧ Turn G s t q (u i) (u j) l m := by
  obtain ⟨p,h1,h2,h⟩ := turn_cut hg hst hs ht hlabels hall
  obtain ⟨i,j,hi,hj,ha⟩ := hc p h1 h2
  obtain ⟨l,m,ht⟩ := h i j hi hj
  exact ⟨i,j,l,m,ha,ht⟩

end Gap.Ear
