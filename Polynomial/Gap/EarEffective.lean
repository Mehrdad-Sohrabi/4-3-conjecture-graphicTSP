import Gap.EarCover
import Gap.CircleStem

/-! # Effective sites in the finished auxiliary graph

The outside witnesses use the chosen labels only. At a private
prescription the two contacts are supplied by a later step. The
certificate is stated directly in the interface of the stem lemma.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled Circle.Stem
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {K T H U D : Finset V}
  {side : E → Bool} {F J : Finset E} {R : Rims L} {old new : Requests V E} {q : ↥D}

def startF (L : Ends V E) (F : Finset E) (e : ↥F) := L.a e.val
def stopF (L : Ends V E) (F : Finset E) (e : ↥F) := L.b e.val

def Effective {x : V} (F : Finset E) (R : Rim L x) (p : Fin R.n) :=
  Safe (startF L F) (stopF L F) x (fun e => decide (R.port e.val = p))

/-- All earlier vertices can communicate without the new center. -/
def Prior (L : Ends V E) (T : Finset V) (F : Finset E) :=
  ∀ q ∈ T, ∀ c : V → Prop, (∀ e ∈ F, L.a e ≠ q → L.b e ≠ q → Same L c e) →
    ∀ x ∉ T, ∀ y ∉ T, c x ↔ c y

omit [DecidableEq V] in
lemma effective_pair {x i j : V} (B : Rim L x) {e d : E} (he : e ∈ F) (hd : d ∈ F)
    (he' : L.joins e x i) (hd' : L.joins d x j) (hne : B.port e ≠ B.port d)
    (ho : ∀ c : V → Prop, (∀ a ∈ F, L.a a ≠ x → L.b a ≠ x → Same L c a) → (c i ↔ c j)) :
    Effective F B (B.port e) ∧ Effective F B (B.port d) := by
  have hh {e : E} {u : V} (he : e ∈ F) (h : L.joins e x u) :
      Touch (startF L F) (stopF L F) x ⟨e,he⟩ u := by
    simp only [Touch,startF,stopF,Ends.joins] at *
    tauto
  have hout : Outside (startF L F) (stopF L F) x i j :=
    fun S h => ho (· ∈ S) (fun a ha => h ⟨a,ha⟩)
  exact ⟨⟨_,_,_,_,by simp,by simp [hne.symm],hh he he',hh hd hd',hout⟩,
    ⟨_,_,_,_,by simp,by simp [hne],hh hd hd',hh he he',fun S h => (hout S h).symm⟩⟩

namespace Course

variable (C : Course L K D side q)

lemma head_ne (i : C.Index) : C.head i ≠ q.val := by
  intro hn
  have he := (C.view_head i).symm.trans ((view_some (q:=q)).mpr hn)
  change project none (target _ _ _ i) = some q at he
  have hh : target (some (some q)) C.p C.r i = some (some q) := by
    cases hg : target (some (some q)) C.p C.r i <;> rw [hg] at he
    · contradiction
    exact congrArg some he
  cases i with
  | inl j => exact C.turn.avoids₁ (hh ▸ dst_mem _ _ j)
  | inr j => exact C.turn.avoids₂ (hh ▸ dst_mem _ _ j)

variable [Fintype V]

lemma active (hk : Private (graph L) Tᶜ K) (hp : Prior L T F) (hs : C.labels ⊆ F)
    (B : Rim L q.val) (hn : B.port C.a.val ≠ B.port C.b.val) :
    Effective F B (B.port C.a.val) ∧ Effective F B (B.port C.b.val) := by
  obtain ⟨i,hi⟩ := C.net.occurs.1
  obtain ⟨j,hj⟩ := C.net.occurs.2
  have ha : C.edge i = C.a.val := congrArg Subtype.val hi
  have hb : C.edge j = C.b.val := congrArg Subtype.val hj
  rw [← ha,← hb] at hn ⊢
  have hei := C.joins i
  have hej := C.joins j
  rw [(C.central _).mpr (.inl hi)] at hei
  rw [(C.central _).mpr (.inr hj)] at hej
  refine effective_pair B (hs (C.edge_mem _)) (hs (C.edge_mem _)) hei hej hn ?_
  intro c hc
  have ho := hp q.val (hk.sub_compl (C.sub q.property)) c hc
  obtain ⟨k,hk',_⟩ := C.net.contacts true
  have hhead (l) (h : C.head l ∉ K) : C.head l ∉ T :=
    mem_compl.mp ((hk.closed _ (C.sub (C.used_sub (C.tail_mem l))) _
      ⟨ne_of_mem_of_not_mem (C.sub (C.used_sub (C.tail_mem l))) h,_,C.joins l⟩).resolve_right h)
  let g (x) := if x ∈ K then c x else c (C.head k)
  have color (l) : g (C.head l) ↔ c (C.head l) := by
    by_cases h : C.head l ∈ K
    · simp [g,h]
    simp only [g,ite_eq_right h]
    exact ho _ (hhead _ ((C.head_none _).mp hk')) _ (hhead _ h)
  have hg : ∀ l, g (C.head l) ↔ g (C.head k) := by
    refine C.outside g _ ((C.head_none _).mp hk') (by intro u hu v hv; simp [g,hu,hv]) ?_
    intro l hl
    have he := C.joins l
    have hh := C.head_ne l
    have hs' : Same L c (C.edge l) := by
      apply hc _ (hs (C.edge_mem l)) <;> unfold Ends.joins at he <;> grind
    refine (same_iff he g).mpr ?_
    have ht : g (C.tail l) ↔ c (C.tail l) := by simp [g,C.sub (C.used_sub (C.tail_mem l))]
    exact ht.trans (((same_iff he c).mp hs').trans (color _).symm)
  exact (color i).symm.trans ((hg i).trans ((hg j).symm.trans (color j)))

end Course

omit [DecidableEq V] in
lemma extra_effective {v : V} (B : Rim L v) (hh : Attached L v H) (hr : RouteOut L H side J)
    (hsub : J ⊆ F) {p : Fin B.n} (he : ∀ e, side e = true ↔ B.port e = p) :
    Effective F B p := by
  obtain ⟨e,he',d,hd',ht,hf,i,hi,j,hj,u,hu,w,hw,hea,hda,hc⟩ := hr
  have hn : B.port e ≠ B.port d := fun h => Bool.false_ne_true
    (hf.symm.trans ((he _).mpr (h.symm.trans ((he _).mp ht))))
  obtain rfl := hh.2.2 _ hi _ hu ⟨ne_of_mem_of_not_mem hi hu,e,hea⟩
  obtain rfl := hh.2.2 _ hj _ hw ⟨ne_of_mem_of_not_mem hj hw,d,hda⟩
  rw [← (he _).mp ht]
  refine (effective_pair B (hsub he') (hsub hd') hea.symm hda.symm hn ?_).1
  exact fun c h => hc c (fun a ha h₁ h₂ => h _ (hsub ha)
    (ne_of_mem_of_not_mem h₁ hh.2.1) (ne_of_mem_of_not_mem h₂ hh.2.1))

end Gap.Ear
