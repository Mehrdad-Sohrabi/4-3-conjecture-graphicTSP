import Poly.MatchReset

/-! # One maximal matching extraction -/
namespace Poly.Matching
open Finset
variable {E : Type} [DecidableEq E]
variable [Fintype E] {H : System E} {O : Oracle E} {x : Point E} {D : ℕ}

structure Extraction (E : Type) where
  edges : Finset E
  t : ℚ
  q : ℕ

def extract (O : Oracle E) (x : Point E) (D : ℕ) : Run (Extraction E) :=
  let d := Fintype.card E
  let a := search O x D [] (d+1)
  let b := reset O x a.out ⟨cap x a.out,1⟩ d
  ⟨⟨a.out,b.out.t,b.out.q⟩,a.weighted+b.weighted,a.separated+b.separated⟩

def residual (x : Point E) (a : Extraction E) := x.sub a.edges a.t

structure Extracted (H : System E) (x : Point E) (D : ℕ) (a : Run (Extraction E)) : Prop where
  perfect : Perfect H a.out.edges
  pos : 0 < a.out.t
  qpos : 0 < a.out.q
  qle : a.out.q ≤ Fintype.card E
  grid : Grid (D*a.out.q) a.out.t
  feasible : Feasible H (residual x a.out)
  scaled : Scaled (D*a.out.q) (residual x a.out)
  maximal : ∀ s, Feasible H (x.sub a.out.edges s) → s ≤ a.out.t
  descent : 0 < (residual x a.out).mass →
    dim (residual x a.out) (Tight H (residual x a.out)) < dim x (Tight H x)
  weighted : a.weighted ≤ Fintype.card E + 1
  separated : a.separated ≤ 2 * Fintype.card E + 1

theorem extract_ok (ho : Correct H O) (hd : 1 ≤ Fintype.card E)
    (hx : Feasible H x) (hs : Scaled D x) (hp : 0 < x.mass) :
    Extracted H x D (extract O x D) := by
  have a := find_ok ho hx hp hs
  have b := reset_ok ho hx hs a.passed (eps_pos hs.pos _)
    (initial (H:=H) hd hs hp a.supported) (Fintype.card E) (fun C _ _ => hits_le _ C)
  have c := b.trial
  refine ⟨a.perfect,c.pos,c.qpos,c.qle,c.grid,hx.sub a.perfect c.cap_le b.passed,
    hs.sub c.qpos c.grid _,fun _ => c.maximal,
    face_drop a.perfect a.supported a.passed (eps_pos hs.pos _) c.blocked,?_,?_⟩
  · exact (add_le_add a.calls b.calls.le).trans (by simp)
  exact (add_le_add a.tests b.tests).trans (by omega)

end Poly.Matching
