import Poly.MarkEntries

/-! # Reading flipped spokes separately for each interior component. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}
    {a : Rows} {d : T.KeptV D}
variable {h : Carved I vs A G w T D} {H : (T.pieces D G site).Centers h.trunk.regrade}
    {C : Coupon h H d} {l : Slate}

open Finset
noncomputable section
variable [Fintype V]

include h in
theorem group_iff (x : T.Remote D) (p : H.Virtual) :
    I p.val.2.2 ∈ groupAt A vs w (I x.val) ↔ p.val.1 = T.group D G x := by
  obtain ⟨hy,he⟩ := p.property.1
  let y : T.Remote D := ⟨p.val.2.2,hy⟩
  exact (h.same x y).trans (by rw [show T.group D G y = p.val.1 from he])

theorem Elected.outward (he : Elected h H C l) (x : T.Remote D) (z : Pair) :
    z ∈ reversed (A,vs,w,l) (I x.val) ↔
      ∃ f : Spoke C, (Pieces.stars C).index f = T.group D G x ∧
        C.tail f.val = H.hub ((Pieces.stars C).index f) ∧
        (I (C.head f.val).val,I (Pieces.label C f).val.2.2) = z := by
  constructor
  · intro hz
    obtain ⟨⟨key,b⟩,hm,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hl,hk⟩ := List.mem_filter.mp hm
    obtain ⟨hb,hg⟩ := Bool.and_eq_true _ _ |>.mp hk
    change (!b) = true at hb
    rw [Bool.not_eq_true'] at hb
    obtain rfl := hb
    obtain ⟨e,rfl,ht,hh⟩ := (he _ _).mp hl
    have hs : I (h.tip H e.val) ∈ groupAt A vs w (I x.val) := List.contains_iff_mem.mp hg
    have hv : ¬ Pieces.real C e := by
      rintro ⟨p,hp⟩
      rw [hp] at hs
      exact ((h.off _).mp (component_sub hs)) p.val.2.property
    let f : Spoke C := ⟨e,hv⟩
    have hw : e.val = .inr (Pieces.label C f) := witness C f
    rw [hw] at ht hh hs ⊢
    refine ⟨f,(group_iff (h:=h) (H:=H) x (Pieces.label C f)).mp hs,ht,?_⟩
    exact Prod.ext (congrArg (fun v : T.KeptV D => I v.val) hh) rfl
  rintro ⟨f,hi,ht,rfl⟩
  obtain ⟨b,hb,hb',hh⟩ := he.forth f.val
  have heq : b = false := by
    cases b
    · rfl
    rw [witness C f] at hb'
    exact ((Pieces.label C f).property.2.2 (hb'.symm.trans ht)).elim
  subst b
  rw [witness C f] at hb hh
  refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hb,?_⟩,?_⟩
  · exact (Bool.and_eq_true _ _).mpr ⟨rfl,List.contains_iff_mem.mpr ((group_iff
      (h:=h) (H:=H) x (Pieces.label C f)).mpr hi)⟩
  exact Prod.ext (congrArg (fun v : T.KeptV D => I v.val) hh.symm) rfl

theorem component_filter (A : Rows) (s : List ℕ) (i : ℕ) :
    s.filter (component A s i).contains = component A s i := by
  let p : Query := ((A,i),s)
  have h (l) : ∃ f : ℕ → Bool, List.foldl (step p) [] l = s.filter f := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨fun _ => false,by simp⟩
    | append_singleton l x ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, component A s i = s.filter f := h s
  rw [hf]
  apply List.filter_congr
  intro j hj
  exact Bool.eq_iff_iff.mpr (by simp [hj])

theorem same_region (h : Carved I vs A G w T D) (x y : T.Remote D)
    (he : T.group D G x = T.group D G y) :
    groupAt A vs w (I x.val) = groupAt A vs w (I y.val) := by
  rw [groupAt,groupAt,←component_filter A (remote vs w) (I x.val),
    ←component_filter A (remote vs w) (I y.val)]
  apply List.filter_congr
  intro j hj
  obtain ⟨z,rfl⟩ := (h.deleted.names _).mp hj
  exact Bool.eq_iff_iff.mpr (by
    rw [List.contains_iff_mem,List.contains_iff_mem]
    exact (h.same x z).trans ((by rw [he] : (T.group D G z = T.group D G x) ↔
      (T.group D G z = T.group D G y)).trans (h.same y z).symm))

end
end Poly.Layout.Mark
