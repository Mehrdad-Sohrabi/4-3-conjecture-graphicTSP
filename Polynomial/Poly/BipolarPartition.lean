import Poly.BipolarAllowed

/-! # A turn selected from an incidence bipartition
The marked set may be a singleton, forcing a particular outgoing label. -/
namespace Poly.Pathway
open Poly.Layout GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Colors := Input × ℕ × Table
abbrev EC := encPair EPath (encPair encUnary ET)

def near (t : Colors) := t.1.2.filter fun z => z.2.1 == t.2.1 || z.2.2 == t.2.1
def pairs (t : Colors) :=
  (near t).flatMap fun d => ((near t).filter fun j =>
    t.2.2.contains d != t.2.2.contains j).map fun j => (d,j)

def assign (t : Colors) : Request := (t.1,t.2.1,pairs t)
def route (t : Colors) := turn (assign t)

theorem near_time : ComputableInPolyTime near EC ET := by
  unfold near
  fun_prop

theorem pairs_time : ComputableInPolyTime pairs EC ETurns := by
  have hh {α : Type} {e : α ↪ List Bool} {t : α → Colors} (ht : ComputableInPolyTime t e EC) :
      ComputableInPolyTime (fun x => near (t x)) e ET := near_time.comp ht
  unfold pairs
  fun_prop

theorem assign_time : ComputableInPolyTime assign EC ERequest :=
  (fst _ _).prod ((snd _ _).fst'.prod pairs_time)

theorem route_time : ComputableInPolyTime route EC ET := turn_time.comp assign_time

theorem route_machine : RunsInPolyTime EC ET route :=
  runsInPolyTime_of_computableInPolyTime route_time

end Poly.Pathway

namespace Poly.Pathway
open Poly.Layout Poly.Trim Gap Gap.Links Gap.Separation Finset
variable {V E : Type} [DecidableEq V] {L : Ends V E} {u v w : V} {A : Finset E} {e : E}
variable [Fintype V] [Fintype E] [DecidableEq E]
    {p : Input} {I : V → ℕ} {J : E → Link} {l : Table} {d : E}

namespace Model
variable (m : Model I J L e p)
include m

theorem nearby (q : V) (l : Table) (z : Link) :
    z ∈ near (p,I q,l) ↔ ∃ d, J d = z ∧ (L.a d = q ∨ L.b d = q) := by
  simp only [near,List.mem_filter,m.keys,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨d,rfl⟩,h⟩
    exact ⟨_,rfl,m.endpoint.mp h⟩
  rintro ⟨d,rfl,h⟩
  exact ⟨⟨d,rfl⟩,m.endpoint.mpr h⟩

theorem code_pairs (q : V) (l : Table) :
    Catalog L J q (fun a b => l.contains (J a) ≠ l.contains (J b)) (pairs (p,I q,l)) := by
  intro z
  simp only [pairs,List.mem_flatMap,List.mem_map,List.mem_filter,bne_iff_ne,m.nearby]
  constructor
  · rintro ⟨_,⟨a,rfl,ha⟩,_,⟨⟨b,rfl,hb⟩,h⟩,rfl⟩
    exact ⟨a,b,rfl,ha,hb,h⟩
  rintro ⟨a,b,rfl,ha,hb,h⟩
  exact ⟨_,⟨_,rfl,ha⟩,_,⟨⟨_,rfl,hb⟩,h⟩,rfl⟩

theorem cut_turn (h : Nonseparable L) {q : V} (ha : q ≠ L.a e) (hb : q ≠ L.b e)
    (hs : Proper L q (fun d => l.contains (J d))) :
    let A := setOfLinks J (route (p,I q,l))
    e ∉ A ∧ Path L A (L.a e) (L.b e) ∧
      ∃ d ∈ A, ∃ k ∈ A, d ≠ k ∧ (L.a d = q ∨ L.b d = q) ∧
        (L.a k = q ∨ L.b k = q) ∧ l.contains (J d) ≠ l.contains (J k) := by
  apply m.allowed h ha hb _ (m.code_pairs q l)
  intro c hc
  obtain ⟨d,hd,hdq⟩ := hc true
  obtain ⟨k,hk,hkq⟩ := hc false
  by_cases hdk : l.contains (J d) = l.contains (J k)
  · obtain ⟨j,hj,hjq⟩ := hs (!l.contains (J d))
    cases he : c j
    · exact ⟨d,j,hd,he,hdq,hjq,by grind⟩
    · exact ⟨j,k,he,hk,hjq,hkq,by grind⟩
  exact ⟨d,k,hd,hk,hdq,hkq,hdk⟩

end Model
end Poly.Pathway
