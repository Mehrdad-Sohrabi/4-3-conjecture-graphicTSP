import Poly.CouplePhysical

/-!
# The primitive cost estimate implies the leaf cycle bound

For any connected multiset with given odd part, the quotient-tree
program costs no more than that multiset. To see the lower bound on the
number of doubled edges, encode an arbitrary coloring of the components by
its color at the root and the changes on the positive even edges.
-/

namespace Poly.Coupling.Physical
open GraphicTSP GraphicTSP.MGraph Finset

variable {G : MGraph}

noncomputable def classes (G : MGraph) (F : G.Edge → Bool) :=
  G.verts.toFinset.image (G.classOf F)

def extras (G : MGraph) (m : G.Edge → ℕ) :=
  univ.filter (fun e => 0 < m e ∧ G.oddPart m e = false)

noncomputable def paint {F : G.Edge → Bool} (c : ↥(classes G F) → Bool) (v : ℕ) :=
  if h : v ∈ G.verts then c ⟨_,mem_image_of_mem (G.classOf F) (List.mem_toFinset.mpr h)⟩
  else false

theorem constant_on {F : G.Edge → Bool} (c : ↥(classes G F) → Bool)
    (hG : G.WF) (e : G.Edge) (he : F e = true) :
    paint c (G.ends e).1 = paint c (G.ends e).2 := by
  have h : G.classOf F (G.ends e).1 = G.classOf F (G.ends e).2 :=
    (classOf_eq_classOf_iff (hG.snd_mem e)).mpr (linked_ends he)
  rw [paint,paint,dite_eq_left (hG.fst_mem e),dite_eq_left (hG.snd_mem e)]
  exact congrArg c (Subtype.ext h)

theorem bit_transfer (x y u v : Bool) (h : decide (x ≠ y) = decide (u ≠ v)) :
    x = u ↔ y = v := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

theorem necessary_edges (hG : G.WF) (hn : 1 ≤ G.card) (m : G.Edge → ℕ)
    (hc : G.ConnectedBy (fun e => 0 < m e)) :
    G.numClasses (G.oddPart m) ≤ (extras G m).card + 1 := by
  obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp hn
  let code (c : ↥(classes G (G.oddPart m)) → Bool) :=
    ((fun e : ↥(extras G m) => decide (paint c (G.ends e.val).1 ≠ paint c (G.ends e.val).2)),
      paint c r)
  have hinj : Function.Injective code := by
    intro c d h
    have he (e : G.Edge) (hu : 0 < m e) :
        paint c (G.ends e).1 = paint d (G.ends e).1 ↔
        paint c (G.ends e).2 = paint d (G.ends e).2 := by
      cases hf : G.oddPart m e with
      | true => rw [constant_on c hG e hf,constant_on d hG e hf]
      | false =>
        have hm : e ∈ extras G m := mem_filter.mpr ⟨mem_univ _,hu,hf⟩
        exact bit_transfer _ _ _ _ (congrFun (congrArg Prod.fst h) ⟨e,hm⟩)
    funext z
    obtain ⟨s,hs⟩ := z
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    have hvr := List.mem_toFinset.mp hv
    have hp : paint c v = paint d v :=
      ((hc r hr v hvr).iff_of_forall (P:=fun x => paint c x = paint d x) he).mp
        (congrArg Prod.snd h)
    rw [paint,paint,dite_eq_left hvr,dite_eq_left hvr] at hp
    exact hp
  have hv := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    ← pow_succ] at hv
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hv

theorem edge_budget (m : G.Edge → ℕ) :
    G.size (G.ind (G.oddPart m)) + 2 * (extras G m).card ≤ G.size m := by
  have he : 2 * (extras G m).card =
      ∑ e, if 0 < m e ∧ G.oddPart m e = false then 2 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  rw [he,size,size,← sum_add_distrib]
  refine sum_le_sum (fun e _ => ?_)
  simp only [ind,oddPart,decide_eq_true_eq,decide_eq_false_iff_not]
  split_ifs <;> omega

theorem best_for_bits {σ : Type} (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (x : Flags σ) (m : G.Edge → ℕ) (hconn : G.ConnectedBy (fun e => 0 < m e))
    (hbits : G.oddPart m = G.bits x.2) : cost (build G x) ≤ G.size m := by
  have h := cost_formula hG hc hn x
  rw [← hbits] at h
  have := necessary_edges hG hn m hconn
  have := edge_budget (G:=G) m
  omega

end Poly.Coupling.Physical
