module

public import Statement
public import Proofs.ShotFlow
public import Proofs.PlaneHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The first physical hit or survival up to the requested right section -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}

structure Stage (S : Shot s) : Prop where
  admissible : S.D.Admissible S.fromU
  length : 0 < S.T₁
  coord : S.D.P.Coordinate S.D.n S.T₁ S.D.X
  pos : 0 < S.δ

namespace Stage
variable (h : S.Stage)
include h

theorem regular : S.D.P.Regular S.D.n := h.admissible.1

theorem endpoints : -S.T₁ ≤ S.T₁ := (neg_lt_self h.length).le

theorem left_mem : S.left ∈ Ioo S.D.P.u S.D.P.b := h.coord.left h.length

theorem ordered : S.start ≤ S.left := by
  rw [start]
  split_ifs
  · exact h.left_mem.1.le
  exact le_rfl

theorem mono : StrictMonoOn S.D.X (Icc (-S.T₁) S.T₁) := h.coord.2.2.2.1

theorem span (ht : t ∈ Icc (-S.T₁) S.T₁) : S.D.X t ∈ Icc S.left S.right :=
  ⟨h.mono.monotoneOn (left_mem_Icc.mpr h.endpoints) ht ht.1,
    h.mono.monotoneOn ht (right_mem_Icc.mpr h.endpoints) ht.2⟩

theorem left_le : S.left ≤ S.right := (h.span (right_mem_Icc.mpr h.endpoints)).1

theorem full (ht : t ∈ Icc (-S.T₁) S.T₁) : S.D.X t ∈ Icc S.start S.right :=
  ⟨h.ordered.trans (h.span ht).1,(h.span ht).2⟩

theorem subset : Icc S.start S.right ⊆ Icc S.D.P.u S.D.P.v := by
  refine Icc_subset_Icc ?_ (h.coord.mem (right_mem_Icc.mpr h.endpoints)).2.le
  rw [start]
  split_ifs
  · exact le_rfl
  exact h.left_mem.1.le

theorem cover (hx : x ∈ Icc S.left S.right) :
    ∃ t ∈ Icc (-S.T₁) S.T₁, S.D.X t = x :=
  h.coord.cover (left_mem_Icc.mpr h.endpoints) (right_mem_Icc.mpr h.endpoints)
    h.endpoints hx

end Stage

theorem StopAt.mem (h : S.StopAt e d t) (hs : S.Stage) : t ∈ Icc (-S.T₁) S.T₁ := by
  rcases h with h|⟨rfl,_⟩
  · exact Ioc_subset_Icc_self h.1
  exact right_mem_Icc.mpr hs.endpoints

theorem StopAt.lives (h : S.StopAt e d t) : S.Lives e d (S.D.X t) := by
  rcases h with h|h
  · exact h.2.1
  exact h.2.1

theorem StopAt.bound (h : S.StopAt e d t) (hx : x ∈ Icc S.start (S.D.X t)) :
    ‖S.y e d x‖ ≤ S.δ := by
  rcases h with h|h
  · rcases hx.2.eq_or_lt with rfl|hh
    · exact h.2.2.1.2.1.le
    exact (h.2.2.1.2.2 _ ⟨hx.1,hh⟩).le
  exact (h.2.2.2.1 _ hx).le

namespace Model
variable (F : S.Model e)

theorem of_lives (hx : x ≤ S.right) (hl : S.Lives e d x)
    (hb : ∀ u ∈ Icc S.start x, ‖S.y e d u‖ ≤ S.δ) : F.Valid d x := by
  refine F.flow.valid_of_solution hl.2.1.1 hl.2.1.2 ?_
  intro u hu
  rw [uIcc_of_le hl.1] at hu
  exact F.cover u ⟨hu.1,hu.2.trans hx⟩ _ (hb _ hu)

theorem of_stop (hs : S.Stage) (h : S.StopAt e d t) : F.Valid d (S.D.X t) :=
  F.of_lives (hs.span (h.mem hs)).2 h.lives (fun _ hx => h.bound hx)

theorem of_clear (hs : S.Stage) (h : S.NoHit e d (-S.T₁)) : F.Valid d S.left :=
  F.of_lives hs.left_le h.1 (fun _ hx => (h.2.2.1 _ hx).le)

theorem no_hit (hs : S.Stage) (ht : t ∈ Icc (-S.T₁) S.T₁)
    (hb : ∀ x ∈ Icc S.start (S.D.X t), ‖F.path d x‖ < S.δ) : S.NoHit e d t := by
  have hv : F.Safe d (S.D.X t) := ⟨hs.full ht,fun _ hx => (hb _ hx).le⟩
  refine ⟨hv.valid.lives hv.1.1,stays_of_bound hv.1.1 ?_⟩
  intro x hx
  rw [(hv.valid.mono (Icc_subset_uIcc hx)).eq]
  exact hb _ hx


theorem hit (hs : S.Stage) (ht : t ∈ Ioc (-S.T₁) S.T₁)
    (he : ‖F.path d (S.D.X t)‖ = S.δ)
    (hb : ∀ x ∈ Ico S.start (S.D.X t), ‖F.path d x‖ < S.δ) : S.Hit e d t := by
  have ht' := Ioc_subset_Icc_self ht
  have hv : F.Safe d (S.D.X t) := by
    refine ⟨hs.full ht',?_⟩
    intro x hx
    rcases hx.2.eq_or_lt with rfl|h
    · exact he.le
    exact (hb _ ⟨hx.1,h⟩).le
  have hx : S.start < S.D.X t := hs.ordered.trans_lt
    (hs.mono (left_mem_Icc.mpr hs.endpoints) ht' ht.1)
  refine ⟨ht,hv.valid.lives hx.le,LocalHit.arrives ⟨hx,by rwa [hv.valid.eq],?_⟩⟩
  intro u hu
  rw [(hv.valid.mono (Icc_subset_uIcc (Ico_subset_Icc_self hu))).eq]
  exact hb _ hu

theorem by_or_clear (F : S.Model e) (hs : S.Stage) (h : S.NoHit e d (-S.T₁))
    (ht : t ∈ Icc (-S.T₁) S.T₁) : S.By t e d ∨ S.NoHit e d t := by
  have hv := F.of_clear hs h
  have hl (x) (hx : x ∈ Icc S.start S.left) : ‖F.path d x‖ < S.δ := by
    rw [← (hv.mono (Icc_subset_uIcc hx)).eq]
    exact h.2.2.1 _ hx
  by_cases hb : ∀ x ∈ Icc S.start (S.D.X t), ‖F.path d x‖ < S.δ
  · exact Or.inr (F.no_hit hs ht hb)
  push Not at hb
  obtain ⟨y,hy,hb⟩ := hb
  obtain ⟨x,hx,he,hx'⟩ := first_equality hy.1 (F.cont d).continuousOn.norm
    (hl _ (left_mem_Icc.mpr hs.ordered)) hb
  have hx₀ : S.left < x := lt_of_not_ge fun hle => (hl _ ⟨hx.1.le,hle⟩).ne he
  obtain ⟨z,hz,rfl⟩ := hs.cover ⟨hx₀.le,hx.2.trans (hy.2.trans (hs.span ht).2)⟩
  have hz' : -S.T₁ < z := hz.1.lt_of_ne fun hh => hx₀.ne (congrArg S.D.X hh)
  exact Or.inl ⟨z,(hs.mono.le_iff_le hz ht).mp (hx.2.trans hy.2),F.hit hs ⟨hz',hz.2⟩ he hx'⟩

theorem stop (F : S.Model e) (hs : S.Stage) (h : S.NoHit e d (-S.T₁)) :
    ∃ t, S.StopAt e d t := by
  rcases F.by_or_clear hs h (right_mem_Icc.mpr hs.endpoints) with ⟨t,_,ht⟩|hn
  · exact ⟨t,.inl ht⟩
  exact ⟨S.T₁,.inr ⟨rfl,hn⟩⟩

end Model

theorem Hit.excludes (h : S.Hit e d t) (hs : S.Stage) (hu : u ∈ Icc (-S.T₁) S.T₁)
    (h₀ : S.NoHit e d u) : u < t := by
  by_contra! hle
  have htl := hs.full (Ioc_subset_Icc_self h.1)
  exact (h₀.2.2.1 _ ⟨htl.1,hs.mono.monotoneOn (Ioc_subset_Icc_self h.1) hu hle⟩).ne
    h.2.2.1.2.1

end Shot
end ReturnLaws

