import Poly.MarkCuts

/-! # The generated requirements coincide with the duties from the ear proof. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {V K E : Type} {B : Links.Tree V} {I : V → ℕ} {w : Wood} {a : Rows}
    {s : V → K} {d u v : V}

/-- Only comparisons between children of the same parent are read. -/
def Siblings (I : V → ℕ) (B : Links.Tree V) (s : V → K) (a : Rows) : Prop :=
  ∀ v z, v ≠ B.root → z ≠ B.root → B.parent z = B.parent v →
    (I z ∈ row a (I v) ↔ s z = s v)

abbrev Task (B : Links.Tree V) (s : V → K) (d : V) :=
  {q : V × Kind K // B.Duties s d q.1 q.2}
def base (r : Task B s d) : V := r.val.1
def kind (r : Task B s d) : Kind K := r.val.2

noncomputable def tests (B : Links.Tree V) (s : V → K) (d : V) (L : Ends V E) :=
  B.tests s (B.mark s L) (base (B:=B) (s:=s) (d:=d)) kind

theorem standard : B.complete (base (B:=B) (s:=s) (d:=d)) kind := by
  intro u hu
  by_cases h : B.hasChild u
  · exact ⟨⟨(u,.internal),hu,h⟩,rfl,(ite_eq_left h).symm⟩
  exact ⟨⟨(u,.leaf),hu,h⟩,rfl,(ite_eq_right h).symm⟩

theorem nonfixed (h : v ≠ B.root) : v ≠ B.parent v :=
  fun he => (B.down v h).ne (congrArg B.depth he.symm)

variable (h : TreeRead I w B)
include h

theorem others (x : V) : I x ∈ avoid w.2.2 w.1 ↔ x ≠ B.root := by
  simp [avoid,h.named,h.root,h.inj.eq_iff]

theorem children (x y : V) : I y ∈ kids w (I x) ↔ y ≠ x ∧ B.parent y = x := by
  simp [kids,h.parent,h.named,h.inj.eq_iff]

theorem parenthood (x : V) : (!(kids w (I x)).isEmpty) ↔ B.hasChild x := by
  rw [populated]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨y,rfl⟩ := (h.names _).mp (List.mem_filter.mp hi).1
    exact ⟨y,(children h x y).mp hi⟩
  rintro ⟨y,hy⟩
  exact ⟨_,(children h x y).mpr hy⟩

theorem lower (u x : V) :
    I x ∈ (basic w (I u)).1 ↔ B.Below u x ∧ (x ≠ u ∨ ¬ B.hasChild u) := by
  simp only [basic,List.mem_filter,h.named,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,
    ne_eq,h.inj.eq_iff,h.under,←parenthood h,true_and]
  simp

theorem upper (u x : V) :
    I x ∈ (basic w (I u)).2 ↔ ¬ B.Below u x := by
  simp only [basic,List.mem_filter,h.named,true_and,←Bool.not_eq_true,Bool.not_eq_true',h.under]

theorem trunk (L : Ends V E) (r : Task B s d)
    (hb : kind r = .leaf ∨ kind r = .internal) :
    Represents I (tests B s d L) L r (basic w (I (base r))) := by
  apply guard_cut B s (base (B:=B) (s:=s) (d:=d)) kind
  · intro x
    have hd : B.Duties s d (base r) (kind r) := r.property
    rcases hb with hb|hb <;> rw [hb] at hd ⊢
    · simp [Links.Tree.shore,lower h,hd.2]
    simp [Links.Tree.shore,lower h,hd.2]
  intro x
  rcases hb with hb|hb <;> rw [hb] <;> simp [Links.Tree.shore,upper h]; tauto

variable (ha : Siblings I B s a)
include ha

theorem member (hv : v ≠ B.root) (x : V) :
    belongs w a (I v) (I x) ↔ x ∈ B.shore s (B.parent v) (.site (s v)) := by
  simp only [belongs,h.parent,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨j,hj,hj',hjx⟩
    obtain ⟨z,rfl⟩ := (h.names _).mp (List.mem_filter.mp hj).1
    obtain ⟨hz,hp⟩ := (children h _ z).mp hj
    have hh : z ≠ B.root := fun he => hz (he.trans ((B.fixed.symm.trans
      (congrArg B.parent he.symm)).trans hp))
    exact ⟨z,hz,hp,(ha v z hv hh hp).mp hj',(h.under _ _).mp hjx⟩
  rintro ⟨z,hz,hp,hs,hx⟩
  have hh : z ≠ B.root := (show B.Site s (B.parent v) (s v) z from ⟨hz,hp,hs⟩).apart
  exact ⟨_,(children h _ z).mpr ⟨hz,hp⟩,(ha _ _ hv hh hp).mpr hs,(h.under _ _).mpr hx⟩

theorem other_side (hv : v ≠ B.root) (x : V) :
    I x ∈ (shores w a (I v)).2 ↔ x ≠ B.parent v ∧
      x ∉ B.shore s (B.parent v) (.site (s v)) := by
  rw [shores,List.mem_filter,and_iff_right (h.named _),Bool.and_eq_true,bne_iff_ne,h.parent,
    ne_eq,h.inj.eq_iff,←member h ha hv]
  simp

theorem admitted (hv : v ≠ B.root) :
    admit w a (I d) (I v) ↔ B.Duties s d (B.parent v) (.site (s v)) := by
  rw [admit,Bool.and_eq_true,populated,Bool.not_eq_true',←Bool.not_eq_true,member h ha hv]
  constructor
  · rintro ⟨hd,i,hi⟩
    obtain ⟨x,rfl⟩ := (h.names _).mp (List.mem_filter.mp hi).1
    exact ⟨⟨⟨v,nonfixed hv,rfl,rfl⟩,x,(other_side h ha hv x).mp hi⟩,hd⟩
  rintro ⟨⟨_,x,hx⟩,hd⟩
  exact ⟨hd,_,(other_side h ha hv x).mpr hx⟩

theorem window (L : Ends V E) (r : Task B s d) (hv : v ≠ B.root)
    (hp : base r = B.parent v) (hs : kind r = .site (s v)) :
    Represents I (tests B s d L) L r (shores w a (I v)) := by
  apply guard_cut B s (base (B:=B) (s:=s) (d:=d)) kind
  · intro x
    rw [hp,hs,shores,List.mem_filter,and_iff_right (h.named x),member h ha hv]
  intro x
  rw [hp,hs,other_side h ha hv]
  simp [and_comm]

end Poly.Layout.Mark
