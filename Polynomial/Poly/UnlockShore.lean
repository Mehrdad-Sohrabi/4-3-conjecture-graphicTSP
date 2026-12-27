import Poly.UnlockAssembly

/-! # A polynomial search over the cut labels, without structural advice -/
namespace Poly.Unlock.Seam
open GraphicTSP Poly.Trim Poly.Block Poly.Repair
open Gap Gap.Slots Gap.Replacement Gap.Shore Sum Finset
open scoped Classical
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {f : Fin n ≃ V} {S : Finset V} {A : Rows} {G : SimpleGraph V}

lemma proposal_ok (ha : Codes A (G.comap f)) (hg : ConnectedOn G univ 2) (hd : Subcubic G)
    {s t a b : ↥(Sᶜ)} {u v : ↥S} (hst : s ≠ t) (hs : (neigh G s.val).card ≤ 2)
    (huv : u ≠ v) (hl : G.Adj a.val u.val) (hr : G.Adj b.val v.val)
    (hcut : ∀ x ∉ S, ∀ y ∈ S, G.Adj x y →
      (x = a.val ∧ y = u.val) ∨ (x = b.val ∧ y = v.val))
    (hp : Prepared (Blocks.part G S) u v)
    (o : Located f Sᶜ (away (argument A f a.val b.val u.val v.val)))
    (i : Located f S (within (argument A f a.val b.val u.val v.val))) :
    ∃ z ∈ proposals (argument A f a.val b.val u.val v.val,coords f s.val,coords f t.val),
      Table f G s.val t.val z := by
  let P := argument A f a.val b.val u.val v.val
  let K := G.comap (bind o i)
  let X := K.comap inl
  have hx : Codes (induced A (away P)) X := o.codes ha
  have hi : Codes (induced A (within P)) (K.comap inr) := i.codes ha
  have h₁ : pos (away P) P.2.1 = ((o.chart.symm a).val,(o.chart.symm b).val) := pos_eq o a b
  have h₂ : pos (within P) P.2.2 = ((i.chart.symm u).val,(i.chart.symm v).val) := pos_eq i u v
  have h₃ : pos (away P) (coords f s.val,coords f t.val) =
      ((o.chart.symm s).val,(o.chart.symm t).val) := pos_eq o s t
  have h₄ : lhs P = ofSimpleGraph X := graph_eq hx
  have hb : Good (K.comap inr) (i.chart.symm u) (i.chart.symm v) (inner (rhs P)) := by
    change Good _ _ _ (inner (induced A (within P),pos (within P) P.2.2))
    rw [h₂];exact inside_good hi (Prepared.names i.chart hp)
  have hc := cone o i huv hl hr hcut
  have he (w : ↥(Sᶜ)) : bind o i (inl (o.chart.symm w)) = w.val := by
    rw [bind_out,o.chart.apply_symm_apply]
  have hw := assembled o i hc hg hd (o.chart.symm.injective.ne hst) (by rw [he];exact hs) hb
  dsimp only at hw
  rw [he,he] at hw
  change ∃ z ∈ proposals (P,coords f s.val,coords f t.val), Table f G s.val t.val z
  simp only [proposals,ask,data,frame,h₁,h₂,h₃,h₄]
  exact hw

theorem shore_wins (hA : Codes A (G.comap f)) (hg : ConnectedOn G univ 2) (hd : Subcubic G)
    {s t a b : V} {u v : ↥S} (hst : s ≠ t) (hs : (neigh G s).card ≤ 2)
    (hS : d G S = 2) (ha : a ∉ S) (hb : b ∉ S) (hs' : s ∉ S) (ht : t ∉ S)
    (huv : u ≠ v) (hl : G.Adj a u.val) (hr : G.Adj b v.val)
    (hcut : ∀ x ∉ S, ∀ y ∈ S, G.Adj x y →
      (x = a ∧ y = u.val) ∨ (x = b ∧ y = v.val))
    (hp : Prepared (Blocks.part G S) u v) :
    Table f G s t (whole (A,coords f s,coords f t)) := by
  obtain ⟨i,o⟩ := locate hA hS hg ha hb u.property v.property hcut
  obtain ⟨z,hz,hw⟩ := proposal_ok (a:=⟨a,mem_compl.mpr ha⟩) (b:=⟨b,mem_compl.mpr hb⟩)
    (s:=⟨s,mem_compl.mpr hs'⟩) (t:=⟨t,mem_compl.mpr ht⟩)
    hA hg hd (fun h => hst (congrArg Subtype.val h)) hs huv hl hr hcut hp o i
  apply table_names f
  apply choose_spec hA
  exact ⟨z,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨_,in_guesses hA (f.symm a) (f.symm b) (f.symm u.val) (f.symm v.val),hz⟩),table_good hw⟩

end Poly.Unlock.Seam
