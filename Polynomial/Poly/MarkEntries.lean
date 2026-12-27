import Poly.MarkSpokes

/-! # Routing each selected virtual link from its unique tail to an actual interior pin -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}
    {a : Rows} {d : T.KeptV D}
variable {h : Carved I vs A G w T D} {H : (T.pieces D G site).Centers h.trunk.regrade}
    {C : Coupon h H d} {l : Slate}

noncomputable section

def foot (H : (T.pieces D G site).Centers h.trunk.regrade) (i : T.Group D G) :
    T.PiecePoint D G site := ⟨i,_,H.inside i⟩

def tooth (H : (T.pieces D G site).Centers h.trunk.regrade) (p : H.Virtual) :
    T.PiecePoint D G site := ⟨p.val.1,_,p.property.1⟩

def pin (C : Coupon h H d) (f : Spoke C) : T.PiecePoint D G site :=
  if C.tail f.val = H.hub ((Pieces.stars C).index f)
    then foot (h:=h) H ((Pieces.stars C).index f)
    else tooth (h:=h) H (Pieces.label C f)

theorem pin_group (C : Coupon h H d) (f : Spoke C) :
    (pin C f).fst = (Pieces.stars C).index f := by
  unfold pin
  split <;> rfl

theorem contact (C : Coupon h H d) (f : Spoke C) :
    G.Adj (C.tail f.val).val (pin C f).snd.val := by
  unfold pin
  by_cases he : C.tail f.val = H.hub ((Pieces.stars C).index f)
  · rw [ite_eq_left he,he]; exact H.attached _
  rw [ite_eq_right he]
  rw [((in_order C f).resolve_right (fun hh => he hh.1)).1]
  exact (Pieces.label C f).property.2.1

theorem key_read (hc : CentersOK h H) (C : Coupon h H d)
    (f : Spoke C) (b : Bool) (ht : C.tail f.val = Ballot.tail H.ends f.val.val b) :
    landingKey (A,vs,w,l) ((h.link H f.val.val).1,b) =
      (I (C.tail f.val).val,I (pin C f).snd.val) := by
  let p := Pieces.label C f
  have ht' := ht
  rw [witness C f] at ht' ⊢
  unfold pin
  cases b
  · change C.tail f.val = H.hub ((Pieces.stars C).index f) at ht'
    rw [ite_eq_left ht',ht']
    exact center hc p
  change C.tail f.val = p.val.2.1 at ht'
  have hn : C.tail f.val ≠ H.hub ((Pieces.stars C).index f) :=
    fun hh => p.property.2.2 (ht'.symm.trans hh)
  rw [ite_eq_right hn,ht']
  rfl

theorem Elected.inward (he : Elected h H C l) (hc : CentersOK h H) (z : Pair) :
    z ∈ entries (A,vs,w,l) ↔
      ∃ f : Spoke C, (I (C.tail f.val).val,I (pin C f).snd.val) = z := by
  constructor
  · intro hz
    obtain ⟨⟨q,b⟩,hm,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hl,hk⟩ := List.mem_filter.mp hm
    obtain ⟨e,rfl,ht,hh⟩ := (he _ _).mp hl
    have hv : ¬Pieces.real C e :=
      mt (he.marked e b).mpr ((Bool.not_eq_true _).mpr ((Bool.not_eq_true' _).mp hk))
    exact ⟨⟨e,hv⟩,(key_read hc C ⟨e,hv⟩ b ht).symm⟩
  rintro ⟨f,rfl⟩
  obtain ⟨b,hb,ht,hh⟩ := he.forth f.val
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hb,(Bool.not_eq_true' _).mpr
    ((Bool.not_eq_true _).mp (mt (he.marked f.val b).mp f.property))⟩,key_read hc C f b ht⟩

end
end Poly.Layout.Mark
