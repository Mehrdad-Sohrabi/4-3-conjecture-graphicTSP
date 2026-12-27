import Poly.UnlockRender
/-! # Detecting the arms without the red labels

On rejection of both trim menus only the endpoints of the two
triangles are needed. Their four other vertices run through the
fourth Cartesian power of the host. -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Poly.Trim Poly.PrismCost
open Gap Gap.Adaptive Gap.Slots Finset SimpleGraph

abbrev Corners := Edge × Edge
abbrev EC := encPair encE encE

def strip (r : Route) (u : Corners) : Rows :=
  let S := [r.2.1,u.1.1,u.1.2]
  let T := [r.2.2,u.2.1,u.2.2]
  (List.range r.1.length).map fun i => (List.range r.1.length).filter fun j =>
    (row r.1 i).contains j && !(S.contains i && S.contains j) && !(T.contains i && T.contains j)

def frame (r : Route) (u : Corners) : Frame :=
  let A := strip r u
  (arm (A,r.2), arm (A,u.1.1,u.2.1), arm (A,u.1.2,u.2.2))

def prism (r : Route) (u : Corners) := render (r.1.length,frame r u)

theorem strip_time : ComputableInPolyTime (fun p : Route × Corners => strip p.1 p.2)
    (encPair ERoute EC) Trim.ER := by
  unfold strip ERoute ER EL EC encE
  dsimp only
  polytime

theorem frame_time : ComputableInPolyTime (fun p : Route × Corners => frame p.1 p.2)
    (encPair ERoute EC) encFrame := by
  have hr := fst ERoute EC
  have hu := snd ERoute EC
  have h₁ := arm_time.comp (strip_time.prod hr.snd')
  have h₂ := arm_time.comp (strip_time.prod (hu.fst'.fst'.prod hu.snd'.fst'))
  have h₃ := arm_time.comp (strip_time.prod (hu.fst'.snd'.prod hu.snd'.snd'))
  exact h₁.prod (h₂.prod h₃)

theorem prism_time : ComputableInPolyTime (fun p : Route × Corners => prism p.1 p.2)
    (encPair ERoute EC) EP :=
  render_time.comp (((length_list EL).comp (fst ERoute EC).fst').prod frame_time)

variable {n : ℕ} {G F : SimpleGraph (Fin n)} {C : Finset (Fin n)}
  {A : Rows} {p a x b y c i j : Fin n}

theorem inside_triangle (u : Pick F p x b) (h : F.Adj x b)
    (hi : i = p ∨ i = x ∨ i = b) (hj : j = p ∨ j = x ∨ j = b)
    (he : i ≠ j) : F.Adj i j := by
  have h₁ := u.cut
  have h₂ := u.keep
  have h₃ := h₁.symm
  have h₄ := h₂.symm
  have h₅ := h.symm
  grind

theorem strip_spec (ha : Codes A G) (h : TwoRings G p a C F)
    (hn : TwoRings.Stuck G F p a) (u : Pick F p x b) (v : Pick F a y c) :
    Codes (strip (A,p.val,a.val) ((x.val,b.val),y.val,c.val)) (G \ F) := by
  refine ⟨by simp [strip,ha.1],?_⟩
  intro i j
  simp only [strip,ha.1,row_range,List.mem_filter,List.mem_range,j.isLt,true_and,
    Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,List.contains_iff_mem,
    List.mem_cons,List.not_mem_nil,or_false,Fin.val_inj,ha.2]
  change (_ ∧ _) ∧ _ ↔ G.Adj i j ∧ ¬ F.Adj i j
  constructor
  · rintro ⟨⟨he,hu⟩,hv⟩
    refine ⟨he,fun hf => ?_⟩
    rcases h.cover i (h.red _ _ hf) with hi|hi
    · exact hu ⟨h.threeChecked u hn hi,h.threeChecked u hn (hi.trans hf.reachable)⟩
    exact hv ⟨h.rev.threeChecked v hn.flip hi,h.rev.threeChecked v hn.flip (hi.trans hf.reachable)⟩
  rintro ⟨he,hf⟩
  exact ⟨⟨he,fun hh => hf (inside_triangle u (h.triangleChecked u hn) hh.1 hh.2 he.ne)⟩,
    fun hh => hf (inside_triangle v (h.rev.triangleChecked v hn.flip) hh.1 hh.2 he.ne)⟩

theorem walk_read (h : TwoRings G p a C F) (ha : Codes A (G \ F)) (hi : i ∈ C)
    (hj : j ∈ C) (he : i ≠ j) (hr : (G \ F).Reachable i j) :
    ∃ W : G.Walk i j, W.support.Nodup ∧ (∀ v, v ∈ W.support ↔ (G \ F).Reachable i v) ∧
      arm (A,i.val,j.val) = packArm (tag n) W := by
  obtain ⟨W,hW⟩ := hr.exists_isPath
  have hs : (G \ F) ≤ G := fun _ _ he => he.1
  have hh : (W.mapLe hs).support = W.support := by simp [SimpleGraph.Walk.mapLe]
  refine ⟨W.mapLe hs,hh.symm ▸ hW.support_nodup,by rw [hh]; exact h.whole hi hj he hW,?_⟩
  have hd (k) : (neigh (G \ F) k).card ≤ 2 := by rw [h.arms_degree];split <;> decide
  have ht : (neigh (G \ F) i).card ≤ 1 := by rw [h.arms_degree,ite_eq_left hi]
  have hp : ∀ {s t} (P : (G \ F).Walk s t), trace (tag n) P = trace (tag n) (P.mapLe hs) := by
    intro s t P
    induction P with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  rw [found_arm ha hd ht W hW.support_nodup,packArm,packArm,hp]

end Poly.Unlock
