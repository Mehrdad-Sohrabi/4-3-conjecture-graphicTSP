import Poly.MarkRound

/-! # Computing internal gate requests for an arbitrary set of terminal members -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Gap.Missing Gap.Labelled
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def stays (H : MGraph) (d : Record) (v : ℕ) :=
  (Outer.indices H).filter fun i => Mandate.touches H v i &&
    (leader d (Mandate.away H v i) == leader d v)

def innerRows (H : MGraph) (d : Record) :=
  (List.range H.verts.length).map fun v =>
    let s := stays H d v
    if Mandate.safe H v s then s else []

def innerGates : Book := fun a => innerRows (graph a.1 a.2.1) a.1.2

section
variable {α : Type} {e : α ↪ List Bool} {M : α → MGraph} {D : α → Record} {v : α → ℕ}

@[fun_prop] theorem stays_time (hm : ComputableInPolyTime M e encMGraph)
    (hd : ComputableInPolyTime D e ERecord) (hv : ComputableInPolyTime v e encUnary) :
    ComputableInPolyTime (fun u => stays (M u) (D u) (v u)) e EL := by
  unfold stays Outer.indices EL
  fun_prop

theorem innerRows_time (hm : ComputableInPolyTime M e encMGraph)
    (hd : ComputableInPolyTime D e ERecord) :
    ComputableInPolyTime (fun u => innerRows (M u) (D u)) e ER := by
  unfold innerRows ER EL
  fun_prop

theorem innerGates_time : ComputableInPolyTime innerGates EBookInput Outer.encTable := by
  have hp := fst EI ESol
  have hw := snd EI ESol
  exact innerRows_time (graph_time.comp (hp.prod hw.fst')) hp.snd'
end

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Trim.Record} {w : Solution} {k : C.Piece} {v : Fin n}

theorem lists_stays (h : Recorded d C) (hw : Written d C X w) (hv : v ∈ fiber k) :
    (tape h hw).Lists (stays (graph (graphInput G,d) w.1) d v.val) (X.insideAt k v) := by
  let D := tape h hw
  have hv' : C.owner v = k := mem_fiber.mp hv
  have he (i : Fin n) : leader d i.val = leader d v.val ↔ i ∈ fiber k := by
    rw [←name_owner h,←name_owner h,(name_inj h).eq_iff,hv',mem_fiber]
    rfl
  intro i
  simp only [stays,List.mem_filter,D.positions,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨e,rfl⟩,ht,hl⟩
    obtain ⟨j,hj,hc⟩ := D.at_site ht
    rw [hj,he] at hl
    refine ⟨e,?_,rfl⟩
    rcases hc with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl ha⟩,ha.symm ▸ hv,hb.symm ▸ hl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inr ha⟩,hb.symm ▸ hl,ha.symm ▸ hv⟩
  rintro ⟨e,he',rfl⟩
  obtain ⟨hi,ha,hb⟩ := mem_filter.mp he'
  rcases (mem_filter.mp hi).2 with hx|hx
  · obtain ⟨ht,he'⟩ := (D.contact (v:=v) (e:=e) (i:=X.b e)).mpr (.inl ⟨hx,rfl⟩)
    exact ⟨⟨e,rfl⟩,ht,by rw [he',he]; exact hb⟩
  obtain ⟨ht,he'⟩ := (D.contact (v:=v) (e:=e) (i:=X.a e)).mpr (.inr ⟨hx,rfl⟩)
  exact ⟨⟨e,rfl⟩,ht,by rw [he',he]; exact ha⟩

noncomputable def internalsAt (X : Wiring C.packing G) (i : Fin n) :=
  X.requestAt (C.owner i) i

theorem internals_eq (X : Wiring C.packing G) (hv : v ∈ fiber k) :
    internalsAt X v = X.requestAt k v := by
  rw [internalsAt,show C.owner v = k from mem_fiber.mp hv]

theorem innerGates_spec (h : Recorded d C) (hw : Written d C X w) :
    Outer.Requests (encoding h hw) (innerGates ((graphInput G,d),w)) (internalsAt X) ∧
    Bundle (internalsAt X) X.a X.b := by
  refine ⟨⟨?_⟩,fun i hi => X.bundle (C.owner i) i hi⟩
  intro v
  let D := tape h hw
  let H := graph (graphInput G,d) w.1
  have hh : H.verts.length = n := by rw [D.verts]; simp
  have hs := lists_stays h hw (v:=v) (k:=C.owner v) (mem_fiber.mpr rfl)
  change D.Lists (row (innerRows H d) v.val) (internalsAt X v)
  rw [innerRows,hh,row_range]
  have hh' : Mandate.safe H v.val (stays H d v.val) = true ↔ X.Active (C.owner v) v :=
    D.safe_iff hs
  simp only [internalsAt,Wiring.requestAt,hh']
  split
  · exact hs
  simp [Mandate.Tape.Lists]

end Poly.Layout.Physical
