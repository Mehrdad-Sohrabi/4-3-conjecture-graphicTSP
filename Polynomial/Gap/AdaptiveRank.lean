import Gap.AdaptiveZones

/-! # The adaptive orientation on the unsubdivided kernel -/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP
open scoped Classical
variable {J : MGraph} {S T : Finset ℕ} {z c u v : ℕ} {b : J.Edge}

def rear (r : ℕ → ℕ) (f : J.Edge) :=
  if r (J.ends f).2 < r (J.ends f).1 then (J.ends f).1 else (J.ends f).2

def front (r : ℕ → ℕ) (f : J.Edge) :=
  if r (J.ends f).2 < r (J.ends f).1 then (J.ends f).2 else (J.ends f).1

def outgoing (J : MGraph) (r : ℕ → ℕ) (v : ℕ) :=
  univ.filter fun f : J.Edge => rear r f = v

lemma ends_oriented (r : ℕ → ℕ) (f : J.Edge) : Joins f (rear r f) (front r f) := by
  unfold rear front Joins
  split <;> simp

lemma rear_eq {r : ℕ → ℕ} {f : J.Edge} (he : Joins f u v) (hh : r v < r u) :
    rear r f = u := by
  rcases he with he|he <;> simp [rear,he,hh,hh.not_gt]

lemma mem_out {r : ℕ → ℕ} {f : J.Edge} :
    f ∈ outgoing J r v ↔ rear r f = v := by simp [outgoing]

lemma incident (r : ℕ → ℕ) (f : J.Edge) (i) :
    J.Incident f i ↔ i = rear r f ∨ i = front r f :=
  Obstruction.incident_ends (ends_oriented r f) i

namespace Plan
variable (P : Plan J z c S T) (x : Meet S z) (y : Fork T c)

def within (v : ℕ) : ℕ := if v ∈ S then P.src x v else if v ∈ T then P.dst y v else 0
def gap := 1 + ∑ i ∈ J.verts.toFinset, P.within x y i
def rank (v : ℕ) := P.gap x y * P.h v + P.within x y v

lemma monotone (hu : u ∈ J.verts) (hh : P.h u < P.h v) : P.rank x y u < P.rank x y v := by
  have h := Nat.mul_le_mul_left (P.gap x y) (show P.h u + 1 ≤ P.h v from hh)
  rw [Nat.mul_add,Nat.mul_one] at h
  have hb : P.within x y u < P.gap x y := by
    have := single_le_sum (s := J.verts.toFinset) (f := P.within x y)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hu)
    unfold gap
    omega
  unfold rank
  omega

variable (A : Zones J b z c S T)
include A

lemma src_eq (hu : u ∈ S) : P.h u = P.h z :=
  (P.outer.eq _ (List.mem_toFinset.mpr (A.src_vert hu)) _
    (List.mem_toFinset.mpr (A.src_vert A.src_mem))).mpr
      (((A.first _).mpr hu).trans ((A.first _).mpr A.src_mem).symm)

lemma dst_eq (hu : u ∈ T) : P.h u = P.h c :=
  (P.outer.eq _ (List.mem_toFinset.mpr (A.dst_vert hu)) _
    (List.mem_toFinset.mpr (A.dst_vert A.dst_mem))).mpr
      (((A.last _).mpr hu).trans ((A.last _).mpr A.dst_mem).symm)

lemma higher (hu : u ∈ S) (hv : v ∉ S) (hv' : v ∈ J.verts) :
    P.rank x y v < P.rank x y u := by
  apply P.monotone x y hv'
  rw [P.src_eq A hu]
  apply P.outer.high _ (List.mem_toFinset.mpr hv')
  rw [(A.first _).mpr A.src_mem]
  exact mt (A.first _).mp hv

lemma lower (hu : u ∈ T) (hv : v ∉ T) (hv' : v ∈ J.verts) :
    P.rank x y u < P.rank x y v := by
  apply P.monotone x y (A.dst_vert hu)
  rw [P.dst_eq A hu]
  apply P.outer.low _ (List.mem_toFinset.mpr hv')
  rw [(A.last _).mpr A.dst_mem]
  exact mt (A.last _).mp hv

lemma src_lt (hu : u ∈ S) (hv : v ∈ S) :
    P.rank x y u < P.rank x y v ↔ P.src x u < P.src x v := by
  simp [rank,within,P.src_eq A hu,P.src_eq A hv,hu,hv]

lemma dst_lt (hu : u ∈ T) (hv : v ∈ T) :
    P.rank x y u < P.rank x y v ↔ P.dst y u < P.dst y v := by
  simp [rank,within,P.dst_eq A hu,P.dst_eq A hv,hu,hv,disjoint_left.mp A.separate.symm hu,
    disjoint_left.mp A.separate.symm hv]

lemma extreme_high (hu : u ∈ J.verts) (hn : u ≠ z) : P.rank x y u < P.rank x y z := by
  by_cases h : u ∈ S
  · exact (P.src_lt x y A h A.src_mem).mpr ((P.inner₁ x).high _ h hn)
  exact P.higher x y A A.src_mem h hu

lemma extreme_low (hu : u ∈ J.verts) (hn : u ≠ c) : P.rank x y c < P.rank x y u := by
  by_cases h : u ∈ T
  · exact (P.dst_lt x y A A.dst_mem h).mpr ((P.inner₂ y).low _ h hn)
  exact P.lower x y A A.dst_mem h hu

lemma injective (hu : u ∈ J.verts) (hv : v ∈ J.verts) (heq : P.rank x y u = P.rank x y v) :
    u = v := by
  have he : P.h u = P.h v := by
    rcases lt_trichotomy (P.h u) (P.h v) with h|h|h
    · exact ((P.monotone x y hu h).ne heq).elim
    · exact h
    exact ((P.monotone x y hv h).ne heq.symm).elim
  have hc := (P.outer.eq _ (List.mem_toFinset.mpr hu) _ (List.mem_toFinset.mpr hv)).mp he
  by_cases hs : v ∈ S
  · have hu' := (A.first u).mp (hc.trans ((A.first v).mpr hs))
    simp [rank,within,hu',hs,he] at heq
    exact ((P.inner₁ x).eq u hu' v hs).mp heq
  by_cases ht : v ∈ T
  · have hu' := (A.last u).mp (hc.trans ((A.last v).mpr ht))
    simp [rank,within,disjoint_left.mp A.separate.symm hu',hs,hu',ht,he] at heq
    exact ((P.inner₂ y).eq u hu' v ht).mp heq
  exact (A.outside hs ht _).mp hc

lemma down (e : J.Edge) :
    P.rank x y (front (P.rank x y) e) < P.rank x y (rear (P.rank x y) e) := by
  have hn : P.rank x y (J.ends e).1 ≠ P.rank x y (J.ends e).2 :=
    fun he => A.kernel.wf.fst_ne_snd e (P.injective x y A (A.kernel.wf.fst_mem _)
      (A.kernel.wf.snd_mem _) he)
  unfold front rear
  split <;> omega

end Plan
end Gap.Adaptive.Peripheral
