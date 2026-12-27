import Gap.EarFirst
import Gap.Pair

/-!
# The two non-close ports in Section 7

If deleting the two ports cannot create three components, the two
nonempty arc interiors communicate through a chord or through a private
component. The witness persists after enlarging the reached set by
any vertices outside the private component.
-/
noncomputable section
namespace Gap.Ear
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B K H : Finset V}
  {x y z p a : V}

lemma Private.sub (h : Private G A K) (g : Private G A H)
    (hx : x ∈ K) (hx' : x ∈ H) : K ⊆ H := by
  intro y hy
  by_contra hno
  obtain ⟨i,_,hi,j,hj,hj',he⟩ := h.conn H ⟨x,hx,hx'⟩ ⟨y,hy,hno⟩
  exact (g.closed i hi j he).elim (h.outside _ hj) hj'

lemma Private.same (h : Private G A K) (g : Private G A H)
    (hx : x ∈ K) (hx' : x ∈ H) : K = H :=
  Subset.antisymm (h.sub g hx hx') (g.sub h hx' hx)

/-- A private component remains whole during the induction. -/
lemma Private.enlarge (h : Private G A K) (hs : A ⊆ B) (hd : Disjoint K B) :
    Private G B K :=
  ⟨fun _ hi => disjoint_left.mp hd hi,fun _ hi _ he =>
    (h.closed _ hi _ he).imp_left (@hs _),h.conn⟩

def touches (G : SimpleGraph V) (K U : Finset V) := ∃ i ∈ K, ∃ j ∈ U, G.Adj i j

variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma Private.second (h : Private G A K) (hg : TwoConnected G)
    (hk : K.Nonempty) (hp : p ∈ A) (ha : a ∈ A) (hne : a ≠ p) :
    ∃ i ∈ K, ∃ j ∈ A, j ≠ p ∧ G.Adj i j := by
  obtain ⟨i,hi,j,hj,hjp,he⟩ := hg p K (fun h' => h.outside _ h' hp) hk
    ⟨a,fun h' => h.outside _ h' ha,hne⟩
  exact ⟨i,hi,j,(h.closed _ hi _ he).resolve_right hj,hjp,he⟩

omit [Fintype V] in
lemma Private.bipartition (h : Private G A K) (hg : TwoConnected G)
    (hp : p ∈ A) (ha : a ∈ A) (hne : a ≠ p) (hx : x ∈ K) (he : G.Adj x p) :
    ∃ side : V → Bool, side p = true ∧ (∀ v, side v = true → v = p) ∧
      ∀ b : Bool, ∃ i ∈ K, ∃ j ∈ A, side j = b ∧ G.Adj i j := by
  obtain ⟨i,hi,j,hj,hjp,hij⟩ := h.second hg ⟨_,hx⟩ hp ha hne
  refine ⟨fun v => decide (v = p),by simp,by simp,?_⟩
  rintro (_|_)
  · exact ⟨i,hi,j,hj,by simp [hjp],hij⟩
  exact ⟨x,hx,p,hp,by simp,he⟩

/-- A side comprises one interior and the components outside the cycle
that attach to it. -/
def side (G : SimpleGraph V) (A U : Finset V) (v : V) :=
  v ∈ U ∨ ∃ K, Private G A K ∧ touches G K U ∧ v ∈ K

variable {U W : Finset V}

omit [Fintype V] [DecidableEq V] in
lemma side_disjoint (hu : U ⊆ A) (hw : W ⊆ A) (hd : Disjoint U W)
    (hn : ∀ K, Private G A K → touches G K U → ¬touches G K W)
    (h : side G A U x) : ¬side G A W x := by
  rintro (hx|⟨K,hK,ht,hx⟩)
  · rcases h with h|⟨H,hH,_,h⟩
    · exact disjoint_left.mp hd h hx
    exact hH.outside x h (hw hx)
  · rcases h with h|⟨H,hH,ht',h⟩
    · exact hK.outside x hx (hu h)
    obtain rfl := hK.same hH hx h
    exact hn _ hK ht' ht

lemma side_step (_hu : U ⊆ A)
    (hA : ∀ v ∈ A, v ≠ p → v ≠ a → v ∈ U ∨ v ∈ W)
    (hn : ∀ K, Private G A K → touches G K U → ¬touches G K W)
    (hc : ¬touches G U W) (hy : y ≠ p) (hy' : y ≠ a)
    (h : side G A U x) (he : G.Adj x y) : side G A U y := by
  rcases h with hx|⟨K,hk,ht,hx⟩
  · by_cases hya : y ∈ A
    · exact .inl ((hA _ hya hy hy').resolve_right fun h => hc ⟨x,hx,y,h,he⟩)
    obtain ⟨K,hK,hp⟩ := component hya G
    exact .inr ⟨K,hp,⟨y,hK,x,hx,he.symm⟩,hK⟩
  · rcases hk.closed x hx y he with hyA|hyK
    · exact .inl ((hA _ hyA hy hy').resolve_right fun h => hn K hk ht ⟨x,hx,y,h,he⟩)
    exact .inr ⟨K,hk,ht,hyK⟩

/-- With two ports p and a and no other contacts to the root component,
a direct chord or a single component outside the rim meets both arcs. -/
theorem chord_or_private (hs : PairSafe G p a)
    (hu : U ⊆ A) (hw : W ⊆ A) (hd : Disjoint U W) (hu' : U.Nonempty) (hw' : W.Nonempty)
    (hA : ∀ v, v ∈ U ∨ v ∈ W ↔ v ∈ A ∧ v ≠ p ∧ v ≠ a)
    (hz : z ∉ A) (hp : p ∈ A) (ha : a ∈ A)
    (hroot : ∀ K, Private G A K → z ∈ K → ¬touches G K U ∧ ¬touches G K W) :
    touches G U W ∨ ∃ K, Private G A K ∧ z ∉ K ∧ touches G K U ∧ touches G K W := by
  by_contra! hn
  have sep (K) (hk : Private G A K) (h : touches G K U) : ¬touches G K W :=
    hn.2 K hk (fun hh => (hroot K hk hh).1 h) h
  let c (v) : Fin 3 := if side G A U v then 0 else if side G A W v then 1 else 2
  obtain ⟨u,hU⟩ := hu'
  obtain ⟨w,hW⟩ := hw'
  have x (v) (hv : v ∈ U ∨ v ∈ W) := ((hA v).mp hv).2
  have use : ∀ k, ∃ v, v ≠ p ∧ v ≠ a ∧ c v = k := by
    intro k
    fin_cases k
    · have h : side G A U u := .inl hU
      exact ⟨u,(x _ (.inl hU)).1,(x _ (.inl hU)).2,by simp [c,h]⟩
    · have h : side G A W w := .inl hW
      have h' : ¬side G A U w := fun g => side_disjoint hu hw hd sep g h
      exact ⟨w,(x _ (.inr hW)).1,(x _ (.inr hW)).2,by simp [c,h,h']⟩
    · have h : ¬side G A U z := by
        rintro (h|⟨K,hk,ht,hz'⟩)
        · exact hz (hu h)
        exact (hroot _ hk hz').1 ht
      have h' : ¬side G A W z := by
        rintro (h|⟨K,hk,ht,hz'⟩)
        · exact hz (hw h)
        exact (hroot _ hk hz').2 ht
      exact ⟨z,ne_of_mem_of_not_mem hp hz |>.symm,ne_of_mem_of_not_mem ha hz |>.symm,
        by simp [c,h,h']⟩
  obtain ⟨i,j,hip,hia,hjp,hja,hij,hne⟩ := hs c use
  have huA := fun v hv hp ha => (hA v).mpr ⟨hv,hp,ha⟩
  have hwA := fun v hv hp ha => Or.symm (huA v hv hp ha)
  have sep' := fun K hk hw hu => sep K hk hu hw
  have nc : ¬touches G W U := by
    rintro ⟨v,hv,w,hw,he⟩
    exact hn.1 ⟨w,hw,v,hv,he.symm⟩
  have e₁ : side G A U i ↔ side G A U j :=
    ⟨fun h => side_step hu huA sep hn.1 hjp hja h hij,
     fun h => side_step hu huA sep hn.1 hip hia h hij.symm⟩
  have e₂ : side G A W i ↔ side G A W j :=
    ⟨fun h => side_step hw hwA sep' nc hjp hja h hij,
     fun h => side_step hw hwA sep' nc hip hia h hij.symm⟩
  exact hne (by simp [c,e₁,e₂])

end Gap.Ear
