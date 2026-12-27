import Poly.SuppressTime

/-! # A uniform workspace bound, including malformed input graphs -/
namespace Poly.Suppress
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Cut
variable {G : MGraph} {T : Ids} {v B : ℕ}

theorem small_next (h : Small B G) (s : Smooth G T v) : Small B (erase G v) := by
  refine ⟨?_,(child_bound _ _ _).trans h.d,fun a ha => h.verts _ (s.mem_erase.mp ha).1,?_⟩
  · simpa [erase,child,s.pair,MGraph.card] using
      (show (side G [v] false).length ≤ B from (List.length_filter_le _ _).trans h.n)
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · simp only [virtuals,s.pair,ite_true] at hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨h.pin _ _ _,h.pin _ _ _⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact h.edge _

theorem address_size (h : Small B G) (v i : ℕ) : address G v i ≤ B+1 := by
  unfold address
  have hu : (away G v).length ≤ B := (List.length_filter_le _ _).trans
    ((show (ids G).length = G.edges.length from List.length_range).le.trans h.d)
  have hh := List.idxOf_le_length (a:=i) (l:=away G v)
  split <;> omega

structure Compact (B : ℕ) (a : State) : Prop where
  graph : Small B a.1
  width : a.2.length ≤ B
  names : ∀ i ∈ a.2, i ≤ B+1

theorem Compact.step {a : State} (h : Compact B a) (T : Ids) :
    Compact B (next T a) := by
  by_cases hn : candidates a.1 T = []
  · simpa [next,hn] using h
  simp only [next,List.isEmpty_iff,hn,ite_false]
  refine ⟨small_next h.graph (picked hn),?_,?_⟩
  · simpa using h.width
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact address_size h.graph _ _

theorem run_small (G : MGraph) (T : Ids) (n : ℕ) :
    Compact (encMGraph G).length (run G T n) := by
  induction n with
  | zero =>
    have h := initial G
    change Compact _ (G,ids G)
    refine ⟨h,List.length_range.le.trans h.d,?_⟩
    intro i hi
    exact (List.mem_range.mp hi).le.trans (h.d.trans (Nat.le_succ _))
  | succ n ih =>
    rw [run,Function.iterate_succ_apply']
    exact ih.step _

def bound (n : ℕ) := 2 * graphSize n + 1 + n * (2*(n+1)+1)

theorem compact_size {a : State} (h : Compact B a) : (enc a).length ≤ bound B := by
  rw [length_encPair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.graph.graph) _)
    (length_encList_unary_le _ h.names h.width)

theorem bound_time : ComputableInPolyTime bound encUnary encUnary := by
  have hn : ComputableInPolyTime (fun x : ℕ => x) encUnary encUnary := id'
  have pairS {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :=
    unary_add' (unary_mul' (const 2) hf) (const 1)
  have hv := unary_mul' hn (pairS hn)
  have he := unary_mul' hn (unary_add' (unary_mul' (const 6) hn) (const 3))
  have hg := unary_add' (pairS hv) he
  exact unary_add' (pairS hg) (unary_mul' hn (pairS (unary_add' hn (const 1))))

theorem reduce_time : ComputableInPolyTime reduce enc enc := by
  have hg := fst encMGraph Cut.E
  have hc : ComputableInPolyTime (fun a : Input => a.1.card) enc encUnary := by
    unfold MGraph.card
    polytime
  have hi : ComputableInPolyTime (fun a : Input => (a.1,ids a.1)) enc enc := by
    unfold ids
    polytime
  exact iterateWith (step:=next) (par:=Prod.snd) (snd _ _) hc hi step_time
    (bound_time.comp ((encoding_length encMGraph).comp hg)).polyBounded
    (fun a n _ => compact_size (run_small a.1 a.2 n))

theorem reduce_machine : RunsInPolyTime enc enc reduce :=
  runsInPolyTime_of_computableInPolyTime reduce_time

end Poly.Suppress
