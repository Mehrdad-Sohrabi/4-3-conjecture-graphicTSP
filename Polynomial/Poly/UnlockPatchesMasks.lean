import Poly.UnlockPatchesReady

/-! # Computing the exterior menu directly from bipolar rows -/
namespace Poly.Unlock.Patches
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

open GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Coupling.Source Poly.Repair

def erase (n : ℕ) (M : Rows) (l k : List ℕ) :=
  fill n fun i j =>
    if (l.contains i && l.contains j) || (k.contains i && k.contains j) then 0
    else matrixEntry M i j

def rows (p : Duo) := (Order.roll p).map (Basic.convertRows p.1)
def mask (p : Trim.Pair) := (couples (sheets p.1)).map fun z =>
  erase p.1.length p.2 z.1.1 z.2.1
def via (g : Route → List Rows) (r : Route) := (g r).flatMap fun M => mask (r.1,M)
def initial := rows ∘ Basic.query
def menus := via initial
def run (r : Route) := solve (r,menus r)

theorem rows_by_time {g : Duo → List Order.Row} (h : ComputableInPolyTime g encDuo Order.EL) :
    ComputableInPolyTime (fun p : Duo => (g p).map (Basic.convertRows p.1))
      encDuo (encList Trim.ER) :=
  mapWithInput (f:=fun p : Duo => Basic.convertRows p.1) h
    (Basic.convert_time.comp ((fst encDuo Order.ER).fst'.prod (snd _ _)))

theorem erase_time : ComputableInPolyTime
    (fun p : ℕ × Rows × Sheet × Sheet => erase p.1 p.2.1 p.2.2.1.1 p.2.2.2.1)
    (encPair encUnary (encPair Trim.ER ED)) Trim.ER := by
  unfold erase
  apply fill_time
  · exact fst _ _
  unfold matrixEntry ED ES Trim.ER EL
  fun_prop

theorem mask_by_time {g : Rows → List (Sheet × Sheet)} (hg : ComputableInPolyTime g Trim.ER (encList ED)) :
    ComputableInPolyTime (fun p : Trim.Pair => (g p.1).map fun z =>
      erase p.1.length p.2 z.1.1 z.2.1) Trim.EP (encList Trim.ER) := by
  have hp := fst Trim.EP ED
  exact mapWithInput (f:=fun p : Trim.Pair => fun z : Sheet × Sheet =>
      erase p.1.length p.2 z.1.1 z.2.1) (hg.comp (fst _ _))
    (erase_time.comp (((length_list EL).comp hp.fst').prod (hp.snd'.prod (snd _ _))))

theorem mask_time : ComputableInPolyTime mask Trim.EP (encList Trim.ER) :=
  mask_by_time (couples_time.comp (pool_time.comp Detached.list_time))

theorem menus_by_time {g : Route → List Rows} (h : ComputableInPolyTime g ERoute (encList Trim.ER)) :
    ComputableInPolyTime (via g)
      ERoute (encList Trim.ER) :=
  flatMapWithInput (f:=fun r : Route => fun M => mask (r.1,M)) h
    (mask_time.comp ((fst ERoute Trim.ER).fst'.prod (snd _ _)))

theorem rows_time : ComputableInPolyTime rows encDuo (encList Trim.ER) := rows_by_time Order.roll_time

theorem full_time : ComputableInPolyTime initial ERoute (encList Trim.ER) :=
  rows_time.comp Basic.query_time


theorem menus_time : ComputableInPolyTime menus ERoute (encList Trim.ER) :=
  menus_by_time (g:=initial) full_time

theorem run_time : ComputableInPolyTime run ERoute Trim.EP :=
  solve_time.comp (id'.prod menus_time)

theorem run_machine : RunsInPolyTime ERoute Trim.EP run :=
  runsInPolyTime_of_computableInPolyTime run_time

end Poly.Unlock.Patches

/-! # The exterior retains every cut respecting both substituted shores -/
namespace Poly.Unlock.Patches
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

def outside (S T : Finset V) (m : Mat V) : Mat V := fun i j =>
  if (i ∈ S ∧ j ∈ S) ∨ (i ∈ T ∧ j ∈ T) then 0 else m i j

def inside (S : Finset V) (m : Mat V) : Mat ↥S := fun i j => m i.val j.val

theorem restore (h : Disjoint S T) (m : Mat V) :
    joined (outside S T m) (inside S m) (inside T m) = m := by
  funext i j
  have hs : i ∈ S → i ∉ T := fun hi => disjoint_left.mp h hi
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S <;> simp [joined,outside,inside,Blocks.extend,hi,hj,hs hi]
  by_cases ht : i ∈ T
  · by_cases hj : j ∈ T <;> simp [joined,outside,inside,Blocks.extend,hi,hj,ht]
  simp [joined,outside,Blocks.extend,hi,ht]

lemma read_erase (hA : Codes A (G.comap f)) {L K : List ℕ} (s : Located f S L)
    (t : Located f T K) (M : Rows) :
    back f (erase A.length M L K) = outside S T (back f M) := by
  have hc (x : V) : coords f x = (f.symm x).val := rfl
  funext i j
  simp only [erase,hA.1,back,read_fill,← hc,Bool.or_eq_true,Bool.and_eq_true,
    List.contains_iff_mem,s.match',t.match',outside]
  rfl

lemma reflected {U : Finset V} {i j : V} (hi : i ∈ U) (hj : j ∉ U) (hs : ¬ Split S U) :
    ¬(i ∈ S ∧ j ∈ S) := by
  rintro ⟨h₁,h₂⟩
  refine hs ⟨⟨⟨i,h₁⟩,mem_shore.mpr hi⟩,fun he => hj ?_⟩
  exact mem_shore.mp (show (⟨j,h₂⟩ : ↥S) ∈ shore S U by rw [he];exact mem_univ _)

theorem exterior (S T : Finset V) {m : Mat V} (hm : Physical G m) : Exterior G S T (outside S T m) := by
  constructor
  · intro i j
    simp only [outside,hm.symm i j,and_comm]
  · intro i j hij
    simp [outside,hm.supp i j hij]
  intro U hu hn hs ht
  refine (hm.conn U hu hn).trans_eq ?_
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hj' := mem_compl.mp hj
  exact (ite_eq_right (not_or.mpr ⟨reflected hi hj' hs,reflected hi hj' ht⟩)).symm

variable {L K : List ℕ} {B D : Trim.Pair}

theorem printed (s : Ticket f G A S u v L B) (t : Ticket f G A T a b K D)
    {x y : V} {M : Rows} (hm : M ∈ rows (Basic.query (A,coords f x,coords f y))) :
    erase A.length M L K ∈ menus (A,coords f x,coords f y) := by
  unfold menus via initial Function.comp
  apply List.mem_flatMap.mpr
  refine ⟨M,hm,?_⟩
  unfold mask
  apply List.mem_map.mpr
  refine ⟨((L,select B true),(K,select D true)),?_,rfl⟩
  unfold couples
  exact List.mem_flatMap.mpr ⟨_,s.listed true,List.mem_map.mpr ⟨_,t.listed true,rfl⟩⟩

end Poly.Unlock.Patches

/-! # A sufficient condition on the original bipolar distribution
The solver handles membership, all internal witnesses, charging, cut
transfer, parity transfer and the final choice of the two rows. -/
namespace Poly.Unlock.Patches
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

variable {x y : V} {I : Type} [Fintype I] {w : I → ℝ} {M : I → Rows}
    {p q d : I → Bool} {L K : List ℕ} {B D : Trim.Pair}

structure Source (f : Fin n ≃ V) (G : SimpleGraph V) (A : Rows) (x y : V)
    (u v : ↥S) (a b : ↥T) (w : I → ℝ) (M : I → Rows) (p q d : I → Bool) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  unit : (∑ i, w i) = 1
  left : Earning w p
  right : Earning w q
  target : Earning w d
  member : ∀ i, M i ∈ rows (Basic.query (A,coords f x,coords f y))
  valid : ∀ i, Physical G (back f (M i))
  odd : ∀ i z, Odd (deg (back f (M i)) z) ↔ d i = true ∧ (z = x ∨ z = y)
  south : ∀ i z, Even (deg (Blocks.extend (inside S (back f (M i)))) z + charge u v (p i) z)
  north : ∀ i z, Even (deg (Blocks.extend (inside T (back f (M i)))) z + charge a b (q i) z)
  price : (∑ i, w i * (3 * Gap.length (back f (M i)))) ≤
    4 * (Fintype.card V : ℝ) - 2
  lowerS : 4 * (S.card : ℝ) - 4 ≤
    ∑ i, w i * (3 * Gap.length (inside S (back f (M i))))
  lowerT : 4 * (T.card : ℝ) - 4 ≤
    ∑ i, w i * (3 * Gap.length (inside T (back f (M i))))

lemma exterior_bound (hd : Disjoint S T) (h : Source f G A x y u v a b w M p q d) :
    (∑ i, w i * (3 * Gap.length (outside S T (back f (M i))))) ≤
      4 * ((Fintype.card V : ℝ) - S.card - T.card) + 6 := by
  have he (i : I) := size (outside S T (back f (M i))) (inside S (back f (M i)))
    (inside T (back f (M i)))
  simp only [restore hd] at he
  have hp := h.price
  simp only [he,mul_add,sum_add_distrib] at hp
  linarith only [hp,h.lowerS,h.lowerT]

theorem project (hd : Disjoint S T) (h : Source f G A x y u v a b w M p q d)
    (hA : Codes A (G.comap f)) (s : Ticket f G A S u v L B) (t : Ticket f G A T a b K D) :
    Schedule f G x y u v a b (menus (A,coords f x,coords f y)) w
      (fun i => erase A.length (M i) L K) p q d := by
  refine ⟨h.nonneg,h.unit,h.left,h.right,h.target,fun i => printed s t (h.member i),?_,?_,?_⟩
  · intro i
    rw [read_erase hA s.numbering t.numbering]
    exact exterior S T (h.valid i)
  · intro i z
    rw [read_erase hA s.numbering t.numbering,← h.odd]
    have he := degree (M:=outside S T (back f (M i))) (N:=inside S (back f (M i)))
      (O:=inside T (back f (M i))) z
    rw [restore hd] at he
    have hs := h.south i z
    have ht := h.north i z
    rw [Nat.even_iff] at hs ht
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  simp only [read_erase hA s.numbering t.numbering]
  exact exterior_bound hd h

theorem from_rows (hd : Disjoint S T) (h : Source f G A x y u v a b w M p q d)
    (hA : Codes A (G.comap f)) (s : Ticket f G A S u v L B) (t : Ticket f G A T a b K D) :
    Table f G x y (run (A,coords f x,coords f y)) :=
  ready s t hA (project hd h hA s t)

end Poly.Unlock.Patches
