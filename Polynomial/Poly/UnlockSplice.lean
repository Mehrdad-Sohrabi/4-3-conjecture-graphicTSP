import Poly.UnlockTransport

/-! # Expanding an actual computed row through a two-edge cut -/
namespace Poly.Unlock.Seam
open GraphicTSP Finset Sum Gap Gap.Slots Gap.Labelled Gap.Links Gap.Separation Gap.Replacement
open Poly.Outer Poly.Coupling.Source Poly.Block Poly.Trim Poly.Repair
open scoped Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {K : SimpleGraph (Fin n ⊕ Fin m)}
    {a b s t : Fin n} {u v : Fin m}

noncomputable def body (G : SimpleGraph (Fin n)) (z : Order.Row) :=
  tourMatrix n (mat (ofSimpleGraph G) z.2.tail)

def times (z : Order.Row) := z.2.getD 0 0

lemma read_body (a b : Fin n) (z : Order.Row) :
    link (body G z) a b (times z) = Order.decoded (number G a b) z := by
  rw [body,mat_eq]
  funext i j
  unfold Order.decoded Gap.Labelled.matrix
  rw [Fintype.sum_option]
  have hs (e : (ofSimpleGraph G).Edge) :
      Order.mult (number G a b) z (some e) = (ofSimpleGraph G).mult z.2.tail e := by
    change z.2.getD (e.val + 1) 0 = z.2.tail.getD e.val 0
    simp [List.getD_eq_getElem?_getD]
  have hn : Order.mult (number G a b) z none = times z := rfl
  have ht : Order.mult (number G a b) z = Terminal.aug ((ofSimpleGraph G).mult z.2.tail) (times z) := by
    funext e;cases e with
    | none => exact hn
    | some e => exact hs e
  rw [ht]
  simp only [augmented,Terminal.aug,link,unpack,Gap.Labelled.matrix]
  rw [add_assoc,add_comm]
  rfl

lemma body_support (z : Order.Row) (i j : Fin n) (h : ¬G.Adj i j) : body G z i j = 0 := by
  rw [body,mat_eq,unpack,Gap.Labelled.matrix]
  apply sum_eq_zero
  intro e _
  have hh := (ordered G e).2
  have := hh.symm
  split_ifs <;> grind

lemma exterior (z : Order.Row) (hc : Order.Complies (number G a b) s t z)
    (hz : times z ≤ 2) : ExteriorState G a b s t (body G z) (times z) z.1 := by
  refine ⟨⟨?_,body_support z,?_,hz⟩,?_,?_⟩
  · rw [body,mat_eq];exact matrix_symm _ _ _
  · rw [read_body]
    cases hh : z.1 with
    | false => exact (hc.1 hh).conn
    | true => exact (hc.2 hh).conn
  · rw [read_body]
    exact fun he => (hc.1 he).even
  rw [read_body]
  exact fun he => (hc.2 he).odd

noncomputable def linked (G : SimpleGraph (Fin n)) (a b : Fin n) (u v : Fin m) (B : Trim.Pair)
    (z : Order.Row) :=
  splice (body G z) (chooseState (tourMatrix m B.1) (tourMatrix m B.2) (times z)) a b u v (times z)

noncomputable def route (G : SimpleGraph (Fin n)) (s t a b : Fin n) : Duo :=
  (addEdge (ofSimpleGraph G) a.val b.val,s.val,t.val)

theorem selected (h : Replacement.Cut K a b u v) (hk : TwoConnected K) (hst : s ≠ t)
    (hd : ∀ i, (neigh K (inl i)).card ≤ 3) (hs : (neigh K (inl s)).card ≤ 2)
    {B : Trim.Pair} (hi : Good (K.comap inr) u v B) :
    let G := K.comap inl
    let l := Order.roll (route G s t a b)
    ∃ z ∈ l, ∃ y ∈ l,
      Tour K (linked G a b u v B z) ∧ OpenTour K (inl s) (inl t) (linked G a b u v B y) ∧
      Gap.length (linked G a b u v B z) + 2*Gap.length (linked G a b u v B y) + 6 ≤
        4*(Fintype.card (Fin n ⊕ Fin m):ℝ) := by
  let G := K.comap inl
  let d := number G a b
  let r := Order.base d s t
  let p := Kernel.weight (Order.label r)
  let f := Order.gen r
  have hp := Order.pricing d (basis h hk hst hd hs)
  have ho (i) := exterior (f i) (hp.valid i) (hp.cap i none)
  obtain ⟨hc,ht,hb⟩ := hi
  have hprice : Gap.length (tourMatrix m B.1) + 2*Gap.length (tourMatrix m B.2) ≤
      4 * (Fintype.card (Fin m):ℝ) - 6 := by
    rw [Fintype.card_fin]
    norm_num at hb
    linarith
  have hh := strict_surcharge (k:=fun i => times (f i)) (p:=p) (fun i => body G (f i))
    a b u v hp.total (hp.single none) hprice
  simp only [read_body] at hh
  have he := hh.trans (add_le_add_left hp.price _)
  obtain ⟨i,j,h₁,h₂,hl⟩ := Terminal.best_states p (fun i => (f i).1)
    (fun i => Gap.length (linked G a b u v B (f i))) hp.pos hp.total hp.open_prob
  refine ⟨f i,Order.gen_mem r _,f j,Order.gen_mem r _,
    closed h.sites (ho i).1 (state_choice hc ht _) ((ho i).2.1 h₁),
    opened h.sites (ho j).1 (state_choice hc ht _) ((ho j).2.2 h₂),?_⟩
  have hl' := hl.trans he
  rw [Fintype.card_sum,Nat.cast_add]
  linarith

end Poly.Unlock.Seam
