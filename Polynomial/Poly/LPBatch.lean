import Poly.LPAdaptive

/-! Compile the adaptive program into an initial matrix and batches of tagged inequalities. -/
namespace Poly.Face.Adaptive
open Cslib.Complexity
variable {V : Type} [DecidableEq V]

def baseLabels (a : Index V) : Index (Label V) :=
  ((a.pair a).pair (Index.fin 4)).either
    ((a.pair (Index.fin 5)).either (a.pair (a.pair a)))

def trial (a : Index V) (p : Goal V × ℕ) : Trial :=
  (p.2,⟨coeffs a.cols.atIndex (extraRow p).1, (extraRow p).2⟩)

def batch (a : Index V) (M : ℕ) (g : Goal V) : Batch :=
  (trial a (g,0), (List.range (cap M g + 1)).map (fun n => trial a (g,n)))

def base (a : Index V) (c : Mask V) : Instance :=
  (a.cols.size, render (baseLabels a).atIndex a.cols.atIndex (baseRow a.size c))

def encode (a : Index V) (c : Mask V) (D : List (V × V)) : Input :=
  (base a c, (stages D).map (batch a (limit a.size D)))

def system (a : Index V) (c : Mask V) (rows : Rows V) : Instance :=
  (a.cols.size, (base a c).2 ++ (rows.map (trial a)).map Prod.snd)

def firstHit (test : Test V) (g : Goal V) (rows : Rows V) (ns : List ℕ) : ℕ :=
  (ns.find? fun n => test ((g,n)::rows)).getD 0

omit [DecidableEq V] in
theorem scan_hit (test : Test V) (g : Goal V) (rows : Rows V) (k : ℕ → Program V)
    (ns : List ℕ) :
    (scan g rows k ns).eval test = (k (firstHit test g rows ns)).eval test := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases h : test ((g,n)::rows) <;> simp [firstHit,scan,Program.eval,h] at ih ⊢
    exact ih

variable (a : Index V) (c : Mask V) (f : Check)

theorem winner_eq (M : ℕ) (g : Goal V) (rows : Rows V) :
    chooseTrial f (base a c) (rows.map (trial a)) (batch a M g) =
    trial a (g,firstHit (f ∘ system a c) g rows (List.range (cap M g + 1))) := by
  simp only [chooseTrial,batch,List.find?_map,firstHit]
  change ((List.find? (fun n => f (system a c ((g,n)::rows))) _).map
    (fun n => trial a (g,n))).getD _ = trial a (g, (List.find?
      (fun n => f (system a c ((g,n)::rows))) _).getD _)
  cases (List.range (cap M g + 1)).find? (fun n => f (system a c ((g,n)::rows))) <;> rfl

theorem fold_program (M : ℕ) (gs : List (Goal V)) (rows : Rows V) :
    (gs.map (batch a M)).foldl (advance f (base a c)) (rows.map (trial a)) =
      ((program M gs rows).eval (f ∘ system a c)).map (trial a) := by
  induction gs generalizing rows with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.foldl_cons,advance,winner_eq,program,scan_hit]
    exact ih ((g, firstHit (f ∘ system a c) g rows (List.range (cap M g + 1))) :: rows)

theorem run_plan (D : List (V × V)) :
    run f (encode a c D) =
      ((plan a.size D).eval (f ∘ system a c)).map (trial a) :=
  fold_program a c f _ _ []


variable [Fintype V]

theorem sat_system (rows : Rows V) (w : Fin a.cols.size → ℝ) :
    sat (system a c rows).2 w ↔
      satisfies (matrix (Fintype.card V) c rows) (w ∘ a.cols.atIndex.symm) := by
  let y := w ∘ a.cols.atIndex.symm
  have initial : sat (base a c).2 w ↔ ∀ i, holds y (baseRow (Fintype.card V) c i) := by
    unfold base
    simp only [render_sat]
    rw [a.size_eq]
    rfl
  have additional (p : Goal V × ℕ) :
      (∑ j : Fin a.cols.size, ((trial a p).2.coeffs.getD j.val 0 : ℝ) * w j) ≤
        ((trial a p).2.bound : ℝ) ↔ holds y (extraRow p) := by
    simp only [trial,linear_eq]
    rfl
  rw [sat_iff] at initial ⊢
  constructor
  · intro h
    rintro (i|i)
    · exact initial.mp (fun l hl => h l (List.mem_append_left _ hl)) i
    exact (additional _).mp (h _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨_,rows.get_mem i,rfl⟩,rfl⟩)))
  intro h l hl
  rcases List.mem_append.mp hl with h₁|h₂
  · exact initial.mpr (fun i => h (.inl i)) l h₁
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h₂
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact (additional _).mpr (h (.inr i))

def Sound (f : Check) : Prop :=
  ∀ n C, f (n,C) = true ↔ ∃ x : Fin n → ℝ, sat C x

theorem answers (hf : Sound f) {x : Mat V} (hn : 2 ≤ Fintype.card V) (hc : Describes c x) :
    Answers x (f ∘ system a c) := by
  intro rows
  rw [Function.comp_apply,← projection hn hc]
  change f (a.cols.size,(system a c rows).2) = true ↔ _
  rw [hf]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,(sat_system a c rows w).mp hw⟩
  rintro ⟨z,hz⟩
  refine ⟨z ∘ a.cols.atIndex, (sat_system a c rows _).mpr ?_⟩
  simpa [Function.comp_def] using
    (show satisfies (matrix (Fintype.card V) c rows) z from hz)

end Poly.Face.Adaptive
