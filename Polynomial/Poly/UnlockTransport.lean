import Poly.UnlockCompress
namespace Poly.Unlock.Seam
open GraphicTSP Finset Sum Gap Gap.Slots Gap.Labelled Gap.Links Gap.Separation Gap.Replacement
open Gap.Replacement.Contract Gap.Terminal Poly.Outer Poly.Coupling.Source
open scoped Classical
noncomputable section

variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    {a b s t : Fin n} {u v : W} {K : SimpleGraph (Fin n ⊕ W)}

def physical (G : SimpleGraph (Fin n)) : Ends (Fin n) (ofSimpleGraph G).Edge :=
  ⟨leftEnd G,rightEnd G⟩

def augmented (G : SimpleGraph (Fin n)) (a b : Fin n) :
    Ends (Fin n) (Option (ofSimpleGraph G).Edge) :=
  ⟨aug (leftEnd G) a,aug (rightEnd G) b⟩

def names (G : SimpleGraph (Fin n)) :
    Encoding (physical G).a (physical G).b (ofSimpleGraph G) where
  name := tag n
  idx := Equiv.refl _
  nodup := (wf_ofSimpleGraph G).nodup
  vertices := by
    intro i
    change i ∈ List.range n ↔ _
    exact ⟨fun h => ⟨⟨i,List.mem_range.mp h⟩,rfl⟩,by rintro ⟨j,rfl⟩;exact List.mem_range.mpr j.isLt⟩
  ends := fun _ => rfl

def number (G : SimpleGraph (Fin n)) (a b : Fin n) :
    Encoding (augmented G a b).a (augmented G a b).b (addEdge (ofSimpleGraph G) a.val b.val) :=
  Order.extend (names G) a b

theorem virtual_lift (h : Replacement.Cut K a b u v) {d : Label K (squash a)}
    (hd : (old K (squash a)).joins d (inl b) (inr v))
    (hb : Order.Basis (contracted K (squash a)) s t) :
    Order.Basis (augmented (K.comap inl) a b) s t := by
  let G := K.comap inl
  let L := old K (squash a)
  let H := contracted K (squash a)
  have hh (e : (ofSimpleGraph G).Edge) :
      ∃ j, L.joins j (inl (leftEnd G e)) (inl (rightEnd G e)) :=
    Contract.lift (K:=K) (r:=squash a) (x:=inl _) (y:=inl _)
      (ordered G e).2 (ordered G e).2.ne
  choose g hg using hh
  let f : Option (ofSimpleGraph G).Edge → Label K (squash a) := aug g d
  have hd' (e) : g e ≠ d := by
    intro he
    have hx := hg e
    rw [he] at hx
    change L.joins d (inl b) (inr v) at hd
    unfold Ends.joins at hd hx
    grind
  have hi : Function.Injective g := by
    intro i j hij
    have hy := hg i
    rw [hij] at hy
    have hz := hg j
    unfold Ends.joins at hy hz
    apply (labels G).unique
    change (leftEnd G i = leftEnd G j ∧ rightEnd G i = rightEnd G j) ∨
      (leftEnd G i = rightEnd G j ∧ rightEnd G i = leftEnd G j)
    grind
  refine transfer f ⟨?_,?_⟩ ?_ hb
  · intro i j he
    cases i <;> cases j <;> simp only [f,aug] at he
    · rfl
    · exact (hd' _ he.symm).elim
    · exact (hd' _ he).elim
    exact congrArg some (hi he)
  · intro e
    by_cases he : e = d
    · exact ⟨none,he.symm⟩
    obtain ⟨hx,hy⟩ := physical_label h hd e he
    have ha : K.Adj (L.a e) (L.b e) := e.property.1
    change L.a e = inl (H.a e) at hx
    change L.b e = inl (H.b e) at hy
    rw [hx,hy] at ha
    obtain ⟨i,hi⟩ := (labels G).full (H.a e) (H.b e) ha
    refine ⟨some i,Contract.unique (hg i) ?_⟩
    change L.joins e _ _
    change (leftEnd G i = H.a e ∧ rightEnd G i = H.b e) ∨
      (leftEnd G i = H.b e ∧ rightEnd G i = H.a e) at hi
    unfold Ends.joins
    grind
  intro e
  cases e with
  | none => exact (show H.joins d b a from projects hd).symm
  | some i => exact projects (hg i)

theorem basis (h : Replacement.Cut K a b u v) (hk : TwoConnected K) (hst : s ≠ t)
    (hd : ∀ i, (neigh K (inl i)).card ≤ 3) (hs : (neigh K (inl s)).card ≤ 2) :
    Order.Basis (augmented (K.comap inl) a b) s t := by
  have hab : b ≠ a := by
    intro he
    let S := univ.filter fun i : Fin n ⊕ W => i.isRight
    have he' : ∃ j : Fin n, j ≠ a := by
      by_cases ha : s = a
      · exact ⟨t,ha ▸ hst.symm⟩
      · exact ⟨s,ha⟩
    obtain ⟨j,hj⟩ := he'
    obtain ⟨i,hi,k,hk,hka,hik⟩ := hk (inl a) S (by simp [S])
      ⟨inr u,by simp [S]⟩ ⟨inl j,by simp [S], by simpa⟩
    cases i with
    | inl i => simp [S] at hi
    | inr i =>
      cases k with
      | inr k => simp [S] at hk
      | inl k =>
        have ht := h.only k i hik.symm
        grind
  have hn : 3 ≤ Fintype.card (Fin n ⊕ W) := by
    have ha := card_le_univ ({s,t} : Finset (Fin n))
    rw [card_pair hst] at ha
    have hb : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨u⟩
    rw [Fintype.card_sum]
    omega
  let r : Fin n ⊕ W → Fin n := squash a
  let L := contracted K r
  have hr : Function.Surjective r := fun i => ⟨inl i,rfl⟩
  obtain ⟨d,hd'⟩ := Contract.lift (r:=r) h.right hab
  have hconn := Contract.connected (hk.connected hn) hr
  have hb := Contract.bridgeless (hk.bridgeless hn) r
  exact virtual_lift h hd' ⟨hst,Contract.loopless,hconn,hb,
    fun i => (small h hd' i).trans (hd i),(small h hd' s).trans hs⟩

end
end Poly.Unlock.Seam
