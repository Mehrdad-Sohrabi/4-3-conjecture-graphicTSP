import Poly.SlimSolveForkLP
import Poly.SlimSolveForkMachine

/-! # A two-connected block with one degree-four vertex

An incident edge of LP weight strictly below one can be deleted.
Otherwise the vertex contributes a full unit above the usual LP lower
bound. That pays for splitting the vertex before rounding and then
contracting the extra stem.
-/
namespace Poly.Slim.Fork
open GraphicTSP GraphicTSP.Input GraphicTSP.MGraph Poly.Cut Finset Poly.Block

variable {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}

def Special (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n, (ofSimpleGraph G).deg v.val = 4 ∧
    ∀ u ∈ (ofSimpleGraph G).verts, u ≠ v.val → (ofSimpleGraph G).deg u = 3

def Eligible (G : SimpleGraph (Fin n)) : Prop :=
  Near.Eligible 1 G ∨ Special G

theorem recover (h : Gap.TwoConnected G) (hn : 4 ≤ n) (hs : Special G) :
    Near.Eligible 1 G ∨
      ∃ l ∈ menu (graphInput G), (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult l) ∧
        3 * (l.sum : ℝ) + 4 ≤ 4 * Gap.LP G := by
  obtain ⟨v,h4,hc⟩ := hs
  have hw := (isSimpleConn_ofSimpleGraph (by omega) (h.connected (by simp;omega))).1
  have hn' : 4 ≤ (ofSimpleGraph G).card := by rwa [card_ofSimpleGraph]
  obtain ⟨hx,hp,he,_⟩ := Face.Raw.Sparse.matrices_correct h hn
  rcases light_or_high hx hp hn h4 with ⟨i,hi,hd⟩|hle
  · exact .inl (.inr (.inl (Near.found_incident hw hn' i hd hi h4
      (fun j hj hj' => .inl (hc j hj hj')))))
  have hh : Valid (ofSimpleGraph G) v.val := by
    refine ⟨hw,?_,List.mem_range.mpr v.isLt⟩
    rw [card_ofSimpleGraph]
    exact fun h => (Nat.lt_irrefl n) (List.mem_range.mp h)
  obtain ⟨ht,hl⟩ := hh.split_bound (strong_host hx hp) h4 hc (intact h v) hn'
  refine .inr ⟨_,menu_trial G v,ht,?_⟩
  rw [card_ofSimpleGraph] at hl
  have hlen : 3 * ((trial (ofSimpleGraph G) v.val).sum : ℝ) ≤ 4 * n := by exact_mod_cast hl
  rw [he] at hle
  linarith

theorem offer_spec (h : Gap.TwoConnected G) (hn : 4 ≤ n) (hs : Eligible G) :
    ∃ l ∈ menu (graphInput G), (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult l) ∧
      3 * (l.sum : ℝ) + 4 ≤ 4 * Gap.LP G := by
  have f (hh : Near.Eligible 1 G) :
      ∃ l ∈ menu (graphInput G), (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult l) ∧
        3 * (l.sum : ℝ) + 4 ≤ 4 * Gap.LP G :=
    ⟨_,List.mem_cons_self,Near.select_spec h hn hh⟩
  exact hs.elim f (fun h' => (recover h hn h').elim f id)

theorem rows_spec (h : Gap.TwoConnected G) (hn : 4 ≤ n) (hs : Eligible G) :
    Gap.Tour G (tourMatrix n (rows (graphInput G))) ∧
    3 * Gap.length (tourMatrix n (rows (graphInput G))) + 4 ≤ 4 * Gap.LP G := by
  have hc := h.connected (by simp;omega)
  have hw := isSimpleConn_ofSimpleGraph (by omega) hc
  let H := ofSimpleGraph G
  obtain ⟨l,hl,ht,hp⟩ := offer_spec h hn hs
  obtain ⟨hv,hm⟩ := pick_spec hw.1.1 hw.2.1 (menu (graphInput G))
  have hlo : (choice (graphInput G)).sum ≤ l.sum := by
    rw [choice,mgraphOfInput_graphInput]
    exact hm l (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hl,(isTourB_iff hw.1.1 _).mpr ht⟩))
  have hi : H.IsTour (H.mult (choice (graphInput G))) := by
    rw [choice,mgraphOfInput_graphInput]
    exact hv
  rw [rows,mgraphOfInput_graphInput,Repair.mat_eq]
  refine ⟨Repair.unpack_tour hi,?_⟩
  rw [Repair.unpack_cost]
  have he : ((ofSimpleGraph G).size ((ofSimpleGraph G).mult (choice (graphInput G))) : ℝ) ≤ l.sum :=
    Nat.cast_le.mpr ((MGraph.size_mult_le _).trans hlo)
  linarith

end Poly.Slim.Fork
