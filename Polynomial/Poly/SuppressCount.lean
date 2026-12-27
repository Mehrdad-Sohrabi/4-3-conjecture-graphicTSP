import Poly.SuppressAddress

/-! # Selected components before and after suppression -/

namespace Poly.Suppress
open GraphicTSP Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source
open Cut

def restore (G : MGraph) (v : ℕ) (x : List Bool) :=
  Bits.read ((ids G).map (address G v)) x

def name (G : MGraph) (v : ℕ) (w : Option (Site G [v] false)) :=
  w.elim v Subtype.val

theorem joined_count {V E : Type} [Finite V] (M : Multi V E) (p q : V) :
    (M.hub p q).count = (M.add p q).count := by
  let e : (M.hub p q).Coloring ≃ (M.add p q).Coloring := {
    toFun := fun c => ⟨fun i => c.val (some i),by
      rintro (_|i)
      · exact (c.property none).trans (c.property (some none)).symm
      exact c.property (some (some i))⟩
    invFun := fun c => ⟨fun i => i.elim (c.val p) c.val,by
      rintro (_|_|i)
      · rfl
      · exact (c.property none).symm
      exact c.property (some i)⟩
    left_inv := fun c => by
      apply Subtype.ext
      funext i
      cases i with
      | none => exact c.property none
      | some => rfl
    right_inv := fun c => rfl }
  apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
  change 2^(M.hub p q).count = 2^(M.add p q).count
  rw [← Multi.color_count,← Multi.color_count,Nat.card_congr e]

namespace Smooth
variable {G : MGraph} {T : Ids} {v i j : ℕ} {x : List Bool}
variable (s : Smooth G T v)
include s

theorem weigh (hw : G.WF) (hc : cuts G [v] = [i,j]) (x : List Bool)
    (f : Cost) (hf : ∀ a b, f a b = f b a) :
    marks G (restore G v x) f =
      (if bit 0 x then f (pin G [v] false i) v + f (pin G [v] false j) v else 0) +
      interior G [v] false x f := by
  have ih : i ∈ cuts G [v] := by simp [hc]
  have jh : j ∈ cuts G [v] := by simp [hc]
  have hl : [bit 0 x].length = (child G [v] true).edges.length :=
    by simp [child_edges,s.front_one,inner_empty hw]
  have he : interior G [v] true [bit 0 x] f = 0 := by simp [Source.interior,inner_empty hw]
  have hb : bit 0 [bit 0 x] = bit 0 x := rfl
  rw [restore,s.blend_eq hw,marks_parent hl x f hf,join_hits,hits_pair s.pair,hb,he,
    zero_add,hc]
  split <;> simp [from_true hw ih,from_true hw jh,hf]

theorem weigh_erase (hc : cuts G [v] = [i,j]) (x : List Bool) (f : Cost) :
    marks (erase G v) x f =
      (if bit 0 x then f (pin G [v] false i) (pin G [v] false j) else 0) +
      interior G [v] false x f := by
  rw [erase,marks_child]
  simp [virtuals,hc,s.pair,amount,List.range_succ]

theorem present {E : Type} [Fintype E] {M : Multi (Option (Site G [v] false)) E}
    (hh : ∀ f : Cost, (∀ a b, f a b = f b a) →
      marks G (restore G v x) f = total M (name G v) f) :
    Display G (restore G v x) M (name G v) := by
  have hv (w : Site G [v] false) : w.val ≠ v := by simpa using (in_U.mp w.property).2
  refine ⟨?_,?_,?_,hh⟩
  · rintro (_|a) (_|b) h
    · rfl
    · exact (hv b h.symm).elim
    · exact (hv a h).elim
    exact congrArg some (Subtype.ext h)
  · rintro (_|a)
    · exact s.mem
    exact (in_U.mp a.property).1
  intro a ha
  by_cases he : a = v
  · exact ⟨none,he.symm⟩
  exact ⟨some ⟨a,in_U.mpr ⟨ha,by simpa⟩⟩,rfl⟩

theorem count (hw : G.WF) (x : List Bool) :
    components G (restore G v x) =
      components (erase G v) x + (if bit 0 x then 0 else 1) := by
  obtain ⟨i,j,hc⟩ := List.length_eq_two.mp (show (cuts G [v]).length = 2 from
    beq_iff_eq.mp s.pair)
  have hi : i ∈ cuts G [v] := by simp [hc]
  have hj : j ∈ cuts G [v] := by simp [hc]
  let M := shore hw [v] false x
  unfold components erase
  cases hb : bit 0 x
  · have hd : Display G (restore G v x) M.missing (name G v) := by
      apply s.present
      intro f hf
      rw [s.weigh hw hc x f hf,← total_shore hw]
      simp [hb,Source.total,Multi.missing,name,M]
    have hc' := show_off hw s.pair hb false
    rw [hd.count hw,hc'.count (s.good hw),Multi.missing_count]
    rfl
  let p := terminalSite hw false hi
  let q := terminalSite hw false hj
  have hd : Display G (restore G v x) (M.hub p q) (name G v) := by
    apply s.present
    intro f hf
    rw [s.weigh hw hc x f hf,← total_shore hw]
    simp [hb,Source.total,Multi.hub,Multi.add,Fintype.sum_option,name,M,p,q,terminalSite,add_assoc]
  have hc' := show_on hw s.pair hb false hi hj hc
  rw [hd.count hw,hc'.count (s.good hw),joined_count]
  rfl

end Smooth
end Poly.Suppress
