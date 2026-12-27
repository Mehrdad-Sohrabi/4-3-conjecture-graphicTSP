import Poly.OuterMachine
import Poly.CoupleCost

/-! # Saturation on the support of a bit law

Every even row uses at most two edges at a cubic vertex. The exact
one-edge probabilities make the mean degree two, so all positive rows
must attain that upper bound simultaneously.
-/

namespace Poly.Outer
open GraphicTSP Finset Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits
variable {α : Type} {p : Law Bits.Vector} {G : MGraph}

theorem weighted_strict {r : Rows α} {f g : α → ℚ} (hp : Positive r)
    (hle : ∀ z ∈ r, f z.value ≤ g z.value)
    {z : Cell α} (hz : z ∈ r) (hlt : f z.value < g z.value) :
    weighted f r < weighted g r := by
  induction r with
  | nil => simp at hz
  | cons y ys ih =>
    rw [weighted_cons,weighted_cons]
    have hh y' (hy : y' ∈ ys) := hle y' (List.mem_cons_of_mem _ hy)
    have hpos : (0:ℚ) < y.mass := by exact_mod_cast hp y (by simp)
    rcases List.mem_cons.mp hz with rfl|hz
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hpos) (weighted_mono hh)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hle _ (by simp)) hpos.le)
      (ih (fun y' hy => hp _ (List.mem_cons_of_mem _ hy)) hh hz)

theorem sharp {q : Law α} (hq : Valid q) (f : α → ℚ) {c : ℚ}
    (hle : ∀ z ∈ q.cells, f z.value ≤ c) (he : q.mean f = c) :
    ∀ z ∈ q.cells, f z.value = c := by
  intro z hz
  by_contra hne
  have ht := weighted_strict (g:=fun _ => c) hq.positive hle hz
    (lt_of_le_of_ne (hle _ hz) hne)
  have hd : (0:ℚ) < q.den := by exact_mod_cast hq.den_pos
  have hlt : q.mean f < q.mean (fun _ => c) := div_lt_div_of_pos_right ht hd
  rw [hq.mean_const,he] at hlt
  exact (lt_irrefl _) hlt

theorem degree_mean (hp : BitLaw p G.edges.length) (v : ℕ) :
    p.mean (fun x => (G.degOf (G.ind (G.bits x)) v : ℚ)) = (G.deg v : ℚ) * (2/3) := by
  let f (e : G.Edge) (x : Bits.Vector) : ℚ :=
    if G.Incident e v then (if bit e.val x then 1 else 0) else 0
  have hi (x) : (G.degOf (G.ind (G.bits x)) v : ℚ) = ∑ e, f e x := by
    simp [MGraph.degOf,MGraph.ind,MGraph.bits,f,bit]
  have he (e : G.Edge) : p.mean (f e) = if G.Incident e v then 2/3 else 0 := by
    by_cases hv : G.Incident e v
    · simpa only [f,hv,ite_true,Law.prob_mean] using hp.marg e.val e.isLt
    simp only [f,hv,ite_false,hp.valid.mean_const]
  simp only [hi,Physical.mean_sum p f,he]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem saturated (hg : G.WF) (hp : BitLaw p G.edges.length)
    (he : ∀ z ∈ p.cells, G.IsEvenSet (G.bits z.value)) :
    ∀ z ∈ p.cells, ∀ v, G.deg v = 3 → G.degOf (G.ind (G.bits z.value)) v = 2 := by
  intro z hz v hv
  have hv' : v ∈ G.verts := by
    by_contra hn
    have := MGraph.degOf_eq_zero_of_not_mem hg 1 hn
    rw [← MGraph.deg_eq_degOf_one,hv] at this
    contradiction
  have hle (y) (hy : y ∈ p.cells) : (G.degOf (G.ind (G.bits y.value)) v : ℚ) ≤ 2 := by
    have hbound := MGraph.degOf_ind_le (G:=G) (G.bits y.value) v
    obtain ⟨j,hj⟩ := he y hy v hv'
    exact_mod_cast (show G.degOf (G.ind (G.bits y.value)) v ≤ 2 by omega)
  have hm := degree_mean hp v
  norm_num [hv] at hm
  exact_mod_cast sharp hp.valid (fun x => (G.degOf (G.ind (G.bits x)) v : ℚ)) hle hm z hz

end Poly.Outer
