import GraphicTSP.PolyTime
import GraphicTSP.Found.Matching.TruncPolyTime
import Gap.Prism

/-! # List implementations of the three prism responses from Gap.Prism

Each arm stores its ordered endpoints, its designated break edge, and all
remaining edges. The three endpoint pairs are (s,t), (a,c), (b,d).
Every output entry contributes one undirected traversal. The list order
is an enumeration of the multiset, not the Euler order.
-/
namespace Poly.PrismCost
open GraphicTSP GraphicTSP.Matching
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Edge := ℕ × ℕ
abbrev Edges := List Edge
abbrev Arm := Edge × Edge × Edges
abbrev Frame := Arm × Arm × Arm
abbrev encE := encPair encUnary encUnary
abbrev encArm := encPair encE (encPair encE encEdges)
abbrev encFrame := encPair encArm (encPair encArm encArm)

def full (a : Arm) := a.2.1 :: a.2.2
def broken (a : Arm) := a.2.2 ++ a.2.2

def closed (f : Frame) : Edges :=
  let (s,t) := f.1.1
  let (a,c) := f.2.1.1
  let (b,d) := f.2.2.1
  (s,b) :: (a,b) :: (t,d) :: (c,d) ::
    (full f.1 ++ full f.2.1 ++ broken f.2.2)

def first (f : Frame) : Edges :=
  let (s,t) := f.1.1
  let (a,c) := f.2.1.1
  let (b,d) := f.2.2.1
  (s,a) :: (a,b) :: (t,c) :: (c,d) ::
    (broken f.1 ++ broken f.2.1 ++ full f.2.2)

def second (f : Frame) : Edges :=
  let (s,_) := f.1.1
  let (a,c) := f.2.1.1
  let (b,d) := f.2.2.1
  (s,a) :: (s,b) :: (c,d) ::
    (full f.1 ++ full f.2.1 ++ full f.2.2)

def shorter (z : Edges × Edges) :=
  if z.1.length ≤ z.2.length then z.1 else z.2

def solve (f : Frame) := (closed f,shorter (first f,second f))

theorem closed_time : ComputableInPolyTime closed encFrame encEdges := by
  unfold closed full broken encFrame encArm encE encEdges
  dsimp
  polytime

theorem first_time : ComputableInPolyTime first encFrame encEdges := by
  unfold first full broken encFrame encArm encE encEdges
  dsimp
  polytime

theorem second_time : ComputableInPolyTime second encFrame encEdges := by
  unfold second full encFrame encArm encE encEdges
  dsimp
  polytime

theorem shorter_time :
    ComputableInPolyTime shorter (encPair encEdges encEdges) encEdges := by
  unfold shorter encEdges
  polytime

theorem solve_time : ComputableInPolyTime solve encFrame (encPair encEdges encEdges) :=
  closed_time.prod (shorter_time.comp (first_time.prod second_time))

theorem machine : RunsInPolyTime encFrame (encPair encEdges encEdges) solve :=
  runsInPolyTime_of_computableInPolyTime solve_time

theorem costs (f : Frame) :
    let p := (full f.1).length
    let q := (full f.2.1).length
    let r := (full f.2.2).length
    (closed f).length = 4 + p + q + (2*r-2) ∧
    (first f).length = 4 + (2*p-2) + (2*q-2) + r ∧
    (second f).length = 3 + p + q + r := by
  simp only [closed,first,second,full,broken,List.length_cons,List.length_append]
  omega

def order (f : Frame) :=
   (full f.1).length + (full f.2.1).length + (full f.2.2).length + 3

theorem total_cost (f : Frame) :
    (closed f).length + (first f).length + (second f).length + 7 = 4 * order f := by
  simp only [order,closed,first,second,full,broken,List.length_cons,List.length_append]
  omega

theorem selection (f : Frame) :
    (solve f).2.length = min (first f).length (second f).length ∧
    (solve f).1.length + 2*(solve f).2.length + 7 ≤ 4*order f := by
  have h := total_cost f
  simp only [solve,shorter]
  split <;> omega


/-! The following certificate is about the actual output lists.
It allows the designated break to occur anywhere along an arm. -/

inductive Chain : ℕ → ℕ → Edges → Prop where
  | nil (a : ℕ) : Chain a a []
  | step {a b c : ℕ} {l : Edges} : Chain b c l → Chain a c ((a,b) :: l)

def Path (a : Arm) : Prop :=
  ∃ l r, a.2.2 = l ++ r ∧ Chain a.1.1 a.2.1.1 l ∧ Chain a.2.1.2 a.1.2 r

def point (v w : ℕ) := if v = w then 1 else 0

def degree (v : ℕ) : Edges → ℕ
  | [] => 0
  | (a,b) :: l => point v a + point v b + degree v l

@[simp] theorem deg_cons (v : ℕ) (e : Edge) (l : Edges) :
    degree v (e :: l) = point v e.1 + point v e.2 + degree v l := by
  cases e; rfl

@[simp] theorem deg_append (v : ℕ) (l r : Edges) :
    degree v (l ++ r) = degree v l + degree v r := by
  induction l with
  | nil => simp [degree]
  | cons e l ih => simp [ih,add_assoc]

theorem Chain.mod {s t : ℕ} {l : Edges} (h : Chain s t l) (v : ℕ) :
    degree v l % 2 = (point v s + point v t) % 2 := by
  induction h with
  | nil => simp only [degree]; omega
  | step _ ih => rw [deg_cons]; dsimp; omega

theorem Path.parity {a : Arm} (h : Path a) (v : ℕ) :
    degree v (full a) % 2 = (point v a.1.1 + point v a.1.2) % 2 := by
  obtain ⟨l,r,eq,h₁,h₂⟩ := h
  have h₃ := h₁.mod v
  have h₄ := h₂.mod v
  rw [full,eq,deg_cons,deg_append]
  omega

theorem parities (f : Frame) (hp : Path f.1) (hq : Path f.2.1) (hr : Path f.2.2) (v : ℕ) :
    degree v (closed f) % 2 = 0 ∧
    degree v (first f) % 2 = (point v f.1.1.1 + point v f.1.1.2) % 2 ∧
    degree v (second f) % 2 = (point v f.1.1.1 + point v f.1.1.2) % 2 := by
  rcases f with ⟨⟨⟨s,t⟩,p⟩,⟨⟨a,c⟩,q⟩,⟨⟨b,d⟩,r⟩⟩
  have h₁ := hp.parity v
  have h₂ := hq.parity v
  have h₃ := hr.parity v
  simp only [closed,first,second,deg_cons,deg_append,broken] at *
  omega

def Quiet (P : ℕ → Prop) (E : Edges) := ∀ e ∈ E, P e.1 ↔ P e.2

@[simp] theorem quiet_append (P : ℕ → Prop) (l r : Edges) :
    Quiet P (l ++ r) ↔ Quiet P l ∧ Quiet P r := by
  simp [Quiet, or_imp, forall_and]

@[simp] theorem quiet_cons (P : ℕ → Prop) (e : Edge) (l : Edges) :
    Quiet P (e :: l) ↔ (P e.1 ↔ P e.2) ∧ Quiet P l := by
  simp [Quiet]

theorem Chain.span {s t : ℕ} {l : Edges} {P : ℕ → Prop} (h : Chain s t l)
    (he : Quiet P l) : (P s ↔ P t) ∧ ∀ e ∈ l, P e.1 ↔ P t := by
  induction h with
  | nil => simp
  | step _ ih =>
    obtain ⟨ha,hb⟩ := (quiet_cons _ _ _).mp he
    obtain ⟨hc,hd⟩ := ih hb
    exact ⟨ha.trans hc, by simpa only [List.forall_mem_cons] using And.intro (ha.trans hc) hd⟩

def nodes (a : Arm) := a.1.2 :: (full a).map Prod.fst

theorem Path.join {a : Arm} {P : ℕ → Prop} (h : Path a)
    (he : Quiet P (full a)) :
    (P a.1.1 ↔ P a.1.2) ∧ ∀ v ∈ nodes a, P v ↔ P a.1.2 := by
  obtain ⟨l,r,eq,h₁,h₂⟩ := h
  rw [full,eq,quiet_cons,quiet_append] at he
  obtain ⟨hs,hl⟩ := h₁.span he.2.1
  obtain ⟨ht,hr⟩ := h₂.span he.2.2
  have hx := he.1.trans ht
  refine ⟨hs.trans hx,?_⟩
  intro v hv
  simp only [nodes,full,eq,List.map_cons,List.map_append,List.mem_cons,
    List.mem_append,List.mem_map] at hv
  rcases hv with rfl|rfl|⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · rfl
  · exact hx
  · exact (hl e he).trans hx
  · exact hr e he

theorem Path.restore {a : Arm} {P : ℕ → Prop} (h : Path a)
    (he : Quiet P (broken a)) (hu : P a.1.1 ↔ P a.1.2) : Quiet P (full a) := by
  obtain ⟨l,r,eq,h₁,h₂⟩ := h
  rw [broken,eq,quiet_append,quiet_append] at he
  have hs := (h₁.span he.1.1).1
  have ht := (h₂.span he.1.2).1
  rw [full,eq,quiet_cons,quiet_append]
  exact ⟨hs.symm.trans (hu.trans ht.symm),he.1⟩


def vertices (f : Frame) := nodes f.1 ++ nodes f.2.1 ++ nodes f.2.2

theorem vertices_length (f : Frame) : (vertices f).length = order f := by
  simp only [vertices,nodes,List.length_append,List.length_cons,List.length_map,order]
  omega

def Spanning (f : Frame) (l : Edges) : Prop :=
  ∀ P : ℕ → Prop, Quiet P l → ∀ v ∈ vertices f, P v ↔ P f.1.1.2

variable {f : Frame} {P : ℕ → Prop}

theorem span_frame (hp : Path f.1) (hq : Path f.2.1) (hr : Path f.2.2)
    (h₁ : Quiet P (full f.1)) (h₂ : Quiet P (full f.2.1)) (h₃ : Quiet P (full f.2.2))
    (hc : P f.1.1.2 ↔ P f.2.1.1.2) (hd : P f.1.1.2 ↔ P f.2.2.1.2) :
    ∀ v ∈ vertices f, P v ↔ P f.1.1.2 := by
  intro v hv
  simp only [vertices,List.mem_append] at hv
  rcases hv with (hv|hv)|hv
  · exact (hp.join h₁).2 v hv
  · exact ((hq.join h₂).2 v hv).trans hc.symm
  · exact ((hr.join h₃).2 v hv).trans hd.symm

theorem closed_spans (hp : Path f.1) (hq : Path f.2.1) (hr : Path f.2.2) :
    Spanning f (closed f) := by
  intro P he
  simp only [closed,quiet_cons,quiet_append] at he
  obtain ⟨hsb,_,htd,hcd,⟨h₁,h₂⟩,h₃⟩ := he
  have hbd := hsb.symm.trans (((hp.join h₁).1).trans htd)
  exact span_frame hp hq hr h₁ h₂ (hr.restore h₃ hbd) (htd.trans hcd.symm) htd

theorem first_spans (hp : Path f.1) (hq : Path f.2.1) (hr : Path f.2.2) :
    Spanning f (first f) := by
  intro P he
  simp only [first,quiet_cons,quiet_append] at he
  obtain ⟨hsa,hab,htc,hcd,⟨h₁,h₂⟩,h₃⟩ := he
  have hac := hab.trans ((hr.join h₃).1.trans hcd.symm)
  exact span_frame hp hq hr (hp.restore h₁ (hsa.trans (hac.trans htc.symm)))
    (hq.restore h₂ hac) h₃ htc (htc.trans hcd)

theorem second_spans (hp : Path f.1) (hq : Path f.2.1) (hr : Path f.2.2) :
    Spanning f (second f) := by
  intro P he
  simp only [second,quiet_cons,quiet_append] at he
  obtain ⟨hsa,_,hcd,⟨h₁,h₂⟩,h₃⟩ := he
  have htc := (hp.join h₁).1.symm.trans (hsa.trans (hq.join h₂).1)
  exact span_frame hp hq hr h₁ h₂ h₃ htc (htc.trans hcd)

def triangles (f : Frame) : Edges :=
  let (s,t) := f.1.1
  let (a,c) := f.2.1.1
  let (b,d) := f.2.2.1
  [(s,a),(s,b),(a,b),(t,c),(t,d),(c,d)]

def wires (f : Frame) := triangles f ++ full f.1 ++ full f.2.1 ++ full f.2.2

theorem supported (f : Frame) :
    closed f ⊆ wires f ∧ first f ⊆ wires f ∧ second f ⊆ wires f := by
  refine ⟨?_,?_,?_⟩ <;> intro e he <;>
    simp only [wires,triangles,closed,first,second,full,broken,List.mem_cons,
      List.mem_append,List.not_mem_nil] at * <;> tauto


theorem spec (hp : Path f.1) (hq : Path f.2.1) (hr : Path f.2.2) :
    (solve f).1 ⊆ wires f ∧ (solve f).2 ⊆ wires f ∧
    Spanning f (solve f).1 ∧ Spanning f (solve f).2 ∧
    (∀ v, degree v (solve f).1 % 2 = 0) ∧
    (∀ v, degree v (solve f).2 % 2 = (point v f.1.1.1 + point v f.1.1.2) % 2) ∧
    (solve f).1.length + 2*(solve f).2.length + 7 ≤ 4*order f := by
  obtain ⟨h₀,h₁,h₂⟩ := supported f
  refine ⟨h₀,?_,closed_spans hp hq hr,?_,fun v => (parities f hp hq hr v).1,?_,
    (selection f).2⟩
  · simp only [solve,shorter]
    split
    · exact h₁
    · exact h₂
  · simp only [solve,shorter]
    split
    · exact first_spans hp hq hr
    · exact second_spans hp hq hr
  · intro v
    simp only [solve,shorter]
    split
    · exact (parities f hp hq hr v).2.1
    · exact (parities f hp hq hr v).2.2

section Hosts
open Gap Gap.Segments

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {tag : V ↪ ℕ}

def Supported (G : SimpleGraph V) (tag : V ↪ ℕ) (l : Edges) :=
  ∀ e ∈ l, ∃ x y, G.Adj x y ∧ e = (tag x,tag y)

def side (tag : V ↪ ℕ) (S : Finset V) (i : ℕ) := ∃ x ∈ S, tag x = i

omit [Fintype V] [DecidableEq V] in
@[simp] theorem tag_side (x : V) (S : Finset V) : side tag S (tag x) ↔ x ∈ S := by
  simp [side,tag.injective.eq_iff]

theorem realize {l : Edges} (h : Supported G tag l) :
    Realizes G (l.length : ℝ) (fun x => degree (tag x) l)
      (fun S => Quiet (side tag S) l) := by
  induction l with
  | nil =>
    exact ⟨0, by simp, by simp, by simp [Gap.length,Gap.deg],
      by simp [Gap.deg,degree], by simp [Quiet]⟩
  | cons e l ih =>
    obtain ⟨x,y,hxy,rfl⟩ := h e (by simp)
    have h' : Supported G tag l := fun e he => h e (List.mem_cons_of_mem _ he)
    apply ((Gap.Segments.edge hxy).add (ih h')).change
    · simp [add_comm]
    · intro i
      simp [ind,point,tag.injective.eq_iff]
    · intro S hs
      simpa only [quiet_cons,tag_side] using hs

omit [DecidableEq V] in
theorem reaches {l : Edges} (h : Spanning f l) (hc : ∀ v, tag v ∈ vertices f) :
    Joined (fun S => Quiet (side tag S) l) := by
  intro S hs hn
  obtain ⟨x,hx⟩ := hn
  refine Finset.eq_univ_of_forall fun y => ?_
  have hx' := (h _ hs _ (hc x)).mp ((tag_side x S).mpr hx)
  exact (tag_side y S).mp ((h _ hs _ (hc y)).mpr hx')

/-- The two list lengths are attained by closed and open realizations on
the original labelled host. The arm vertices are required to enumerate
the vertex set exactly once. -/
theorem strict {s t : V} (hp : Path f.1) (hq : Path f.2.1) (hr : Path f.2.2)
    (hw : Supported G tag (wires f)) (hc : ∀ v, tag v ∈ vertices f)
    (hn : (vertices f).Nodup) (hv : ∀ i ∈ vertices f, ∃ v, tag v = i)
    (hs : tag s = f.1.1.1) (ht : tag t = f.1.1.2) (hst : s ≠ t) :
    ∃ x y, Tour G x ∧ OpenTour G s t y ∧
      Gap.length x = ((solve f).1.length : ℝ) ∧
      Gap.length y = ((solve f).2.length : ℝ) ∧
      Gap.length x + 2 * Gap.length y ≤ 4 * (Fintype.card V : ℝ) - 7 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := spec hp hq hr
  have hx : Supported G tag (solve f).1 := fun e he => hw e (h₀ he)
  have hy : Supported G tag (solve f).2 := fun e he => hw e (h₁ he)
  obtain ⟨x,xt,xl⟩ := Gap.Segments.closed (realize hx) (reaches h₂ hc) (fun v => h₄ _)
  obtain ⟨y,yt,yl⟩ := Gap.Segments.opened (realize hy) (reaches h₃ hc) hst
    (fun v => by simpa [← hs,← ht,ind,point,tag.injective.eq_iff] using h₅ (tag v))
  have hsub : (vertices f).toFinset ⊆ Finset.univ.map tag := by
    intro i hi
    obtain ⟨v,rfl⟩ := hv i (List.mem_toFinset.mp hi)
    exact Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn,vertices_length,Finset.card_map,Finset.card_univ] at hcard
  have hnat : (solve f).1.length + 2*(solve f).2.length + 7 ≤ 4 * Fintype.card V := by omega
  refine ⟨x,y,xt,yt,xl,yl,?_⟩
  rw [xl,yl,le_sub_iff_add_le]
  exact_mod_cast hnat

end Hosts

/-- The raw three lists can also be retained as a single polynomial output. -/
theorem candidates_machine :
    RunsInPolyTime encFrame (encPair encEdges (encPair encEdges encEdges))
      (fun f => (closed f,first f,second f)) :=
  runsInPolyTime_of_computableInPolyTime (closed_time.prod (first_time.prod second_time))

/-- A false bit requests the even response, a true bit the chosen open response. -/
def response (z : Frame × Bool) : Edges :=
  if z.2 then (solve z.1).2 else (solve z.1).1

theorem response_time :
    ComputableInPolyTime response (encPair encFrame encBool) encEdges := by
  have h := solve_time.comp (fst encFrame encBool)
  exact ComputableInPolyTime.ite (snd _ _) h.snd' h.fst'

theorem response_machine : RunsInPolyTime (encPair encFrame encBool) encEdges response :=
  runsInPolyTime_of_computableInPolyTime response_time

theorem response_spec (hp : Path f.1) (hq : Path f.2.1) (hr : Path f.2.2) (b : Bool) :
    response (f,b) ⊆ wires f ∧ Spanning f (response (f,b)) ∧
    ∀ v, degree v (response (f,b)) % 2 =
      if b then (point v f.1.1.1 + point v f.1.1.2) % 2 else 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := spec hp hq hr
  cases b
  · exact ⟨h₁,h₃,h₅⟩
  · exact ⟨h₂,h₄,h₆⟩

/-- Only the marginal of this one flag is used. -/
theorem response_price {I : Type} [Fintype I] (f : Frame) (w : I → ℝ) (b : I → Bool)
    (hw : ∑ i, w i = 1) (hb : (∑ i, if b i then w i else 0) = 2/3) :
    (∑ i, w i * (3 * (response (f,b i)).length)) ≤ 4 * (order f : ℝ) - 7 := by
  let x : ℝ := (solve f).1.length
  let y : ℝ := (solve f).2.length
  have hxy : x + 2 * y + 7 ≤ 4 * (order f : ℝ) := by
    unfold x y
    exact_mod_cast (selection f).2
  have he (i : I) : w i * (3 * ((response (f,b i)).length : ℝ)) =
      w i * (3 * x) + (if b i then w i else 0) * (3 * (y-x)) := by
    cases hh : b i <;> simp [response,x,y]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hw,hb]
  linarith

end Poly.PrismCost
