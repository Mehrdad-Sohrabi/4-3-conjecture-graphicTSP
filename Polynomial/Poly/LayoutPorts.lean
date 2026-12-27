import Poly.LayoutTags
import Poly.LayoutAnchor

/-! # Computing the equivalence relation on the mixed rim ports

Physical sites suffice at nonsingletons. At a singleton the full label
is retained. Equality therefore agrees with the mathematical ports
despite the arbitrary numbering of an ordinary wheel.
-/
namespace Poly.Layout
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

def hits (d : Record) (s : List ℕ) (z : Pair) :=
  s.contains (leader d z.1) != s.contains (leader d z.2)

def boundary (p : Input) (s : List ℕ) := (exterior p).filter (hits p.2 s)

def outside (d : Record) (s : List ℕ) (z : Pair) :=
  if s.contains (leader d z.1) then z.2 else z.1

def key (d : Record) (s : List ℕ) (z : Pair) : ℕ × Pair :=
  let x := outside d s z
  (x,if plain d (leader d x) then z else (0,0))

def request (p : Input) (s : List ℕ) (z : Pair) :=
  key p.2 s z == key p.2 s ((boundary p s).headD (0,0))

variable {α : Type} {e : α ↪ List Bool}
    {a : α → Record} {b : α → List ℕ} {p : α → Input} {z : α → Pair}

@[fun_prop] theorem exterior' (hp : ComputableInPolyTime p e EI) :
    ComputableInPolyTime (fun t => exterior (p t)) e EE := exterior_time.comp hp

@[fun_prop] theorem host' (hp : ComputableInPolyTime p e EI) :
    ComputableInPolyTime (fun t => host (p t)) e ER := host_time.comp hp

@[fun_prop] theorem hits_time (ha : ComputableInPolyTime a e ERecord)
    (hb : ComputableInPolyTime b e EL) (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun t => hits (a t) (b t) (z t)) e encBool := by
  unfold hits
  fun_prop

@[fun_prop] theorem boundary_time (hp : ComputableInPolyTime p e EI)
    (hb : ComputableInPolyTime b e EL) :
    ComputableInPolyTime (fun t => boundary (p t) (b t)) e EE := by
  unfold boundary EE
  fun_prop

@[fun_prop] theorem outside_time (ha : ComputableInPolyTime a e ERecord)
    (hb : ComputableInPolyTime b e EL) (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun t => outside (a t) (b t) (z t)) e encUnary := by
  unfold outside
  fun_prop

@[fun_prop] theorem key_time (ha : ComputableInPolyTime a e ERecord)
    (hb : ComputableInPolyTime b e EL) (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun t => key (a t) (b t) (z t)) e (encPair encUnary EP) := by
  unfold key
  dsimp only
  fun_prop

@[fun_prop] theorem request_time (hp : ComputableInPolyTime p e EI)
    (hb : ComputableInPolyTime b e EL) (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun t => request (p t) (b t) (z t)) e encBool := by
  unfold request
  fun_prop

open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s : List ℕ} {i j : C.Piece} {u v : Edge C.packing G}

theorem cut_ends {X Z : Type} (L : Ends X Z) (S : Finset X) (z : Z) :
    Ear.boundary L S z ↔ ¬(L.a z ∈ S ↔ L.b z ∈ S) := by
  constructor
  · rintro ⟨i,hi,j,hj,⟨ha,hb⟩|⟨ha,hb⟩⟩
    · exact fun hh => hj (hb ▸ hh.mp (ha.symm ▸ hi))
    exact fun hh => hj (ha ▸ hh.mpr (hb.symm ▸ hi))
  intro he
  by_cases h₁ : L.a z ∈ S
  · exact ⟨_,h₁,_,fun h₂ => he (iff_of_true h₁ h₂),.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,by_contra (fun h₂ => he (iff_of_false h₁ h₂)),_,h₁,.inr ⟨rfl,rfl⟩⟩

theorem hits_iff (h : Recorded d C) (s : List ℕ) (u : Edge C.packing G) :
    hits d s (code u) ↔ Ear.boundary C.exterior (decode (name d C) s) u := by
  rw [cut_ends]
  change _ ↔ ¬(C.owner u.val.1 ∈ decode (name d C) s ↔ C.owner u.val.2 ∈ decode (name d C) s)
  simp only [in_decode,name_owner h]
  have hh (a b : ℕ) : (s.contains a != s.contains b) ↔ ¬(a ∈ s ↔ b ∈ s) := by
    rw [bne_iff_ne,ne_eq,Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
  unfold hits code sorted
  split
  · exact hh _ _
  exact (hh _ _).trans (not_congr iff_comm)

theorem boundary_mem (h : Recorded d C) (s : List ℕ) (u : Edge C.packing G) :
    code u ∈ boundary (graphInput G,d) s ↔ Ear.boundary C.exterior (decode (name d C) s) u := by
  simp only [boundary,List.mem_filter,code_mem h u,true_and,hits_iff h]

theorem out_contact (h : Recorded d C) (hi : i ∈ decode (name d C) s)
    (hj : j ∉ decode (name d C) s) (hu : C.exterior.joins u i j) :
    outside d s (code u) = (C.contact j u).val ∧ C.owner (C.contact j u) = j := by
  have hn := ne_of_mem_of_not_mem hi hj
  change (C.owner u.val.1 = i ∧ C.owner u.val.2 = j) ∨
    (C.owner u.val.1 = j ∧ C.owner u.val.2 = i) at hu
  have hit (v : Fin n) : leader d v.val ∈ s ↔ C.owner v ∈ decode (name d C) s :=
    by rw [in_decode,name_owner h]
  change _ = (if C.owner u.val.1 = j then u.val.1 else u.val.2).val ∧
    C.owner (if C.owner u.val.1 = j then u.val.1 else u.val.2) = j
  unfold outside code sorted
  rcases hu with ⟨h1,h2⟩|⟨h1,h2⟩ <;> split <;> simp only [List.contains_iff_mem,hit,h1,h2,hi,hj,hn,ite_true,ite_false,eq_self_iff_true,and_self]

theorem ports_iff (hj : C.owner (C.contact j u) = j)
    (hk : C.owner (C.contact j v) = j) (hn : ¬Contraction.Plain j) :
    (C.mixed j).port u = (C.mixed j).port v ↔ C.contact j u = C.contact j v := by
  by_cases ho : C.Ordinary j
  · rw [C.mixed_ordinary ho,C.coordinates_ordinary ho]
    let W := C.ordinary_wheel ho
    have he (z : Edge C.packing G) : W.port z = W.pos (C.contact j z) := by
      unfold Ear.Wheel.port Cover.contact
      split <;> rfl
    change W.port u = W.port v ↔ _
    rw [he,he]
    refine ⟨fun h => ?_,fun h => congrArg _ h⟩
    exact (W.point_pos hj).symm.trans ((congrArg W.point h).trans (W.point_pos hk))
  rw [Cover.mixed,ite_eq_right ho,ite_eq_right hn]
  change Cover.code _ = Cover.code _ ↔ _
  exact ⟨Ear.Wiring.code_eq,congrArg _⟩

theorem key_iff (h : Recorded d C) (ha : Ear.Attached C.exterior j (decode (name d C) s))
    (hu : Ear.boundary C.exterior (decode (name d C) s) u)
    (hv : Ear.boundary C.exterior (decode (name d C) s) v) :
    key d s (code u) = key d s (code v) ↔ (C.mixed j).port u = (C.mixed j).port v := by
  obtain ⟨a,h1,h2⟩ := ha.contact hu
  obtain ⟨b,h3,h4⟩ := ha.contact hv
  obtain ⟨h5,h6⟩ := out_contact h h1 ha.2.1 h2
  obtain ⟨h7,h8⟩ := out_contact h h3 ha.2.1 h4
  unfold key
  dsimp only
  rw [h5,h7,← name_owner h,← name_owner h,h6,h8]
  simp only [plain_iff h]
  by_cases hp : Contraction.Plain j
  · rw [C.mixed_plain hp]
    simp only [hp,ite_true,Prod.mk.injEq]
    exact ⟨fun hr => congrArg _ (code_inj hr.2),fun he => by rw [Ear.free_distinct _ _ he];simp⟩
  simp only [hp,ite_false,Prod.mk.injEq,and_true,Fin.val_inj,ports_iff h6 h8 hp]

end Poly.Layout
