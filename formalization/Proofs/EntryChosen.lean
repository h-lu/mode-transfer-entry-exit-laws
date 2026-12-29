module

public import Statement
public import Proofs.EntryDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Identification of the selected physical entrance orbit -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
namespace Walk
variable (F : H.Walk X)


def Follows (X Z : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ s ≥ 0, X (e*s) = Z (e*s) ∧ 0 ≤ X (e*s)

theorem actual_stop (hx : Stop X H.r) (he : 0 ≤ e) :
    Follows (Stop.reflect X H.r) X e := by
  intro s hs
  rw [Stop.pos_arg X (mul_nonneg he hs)]
  exact ⟨rfl,(hx.2.1 (mul_nonneg he hs)).1⟩

theorem frozen_stop (hx : X 0 = 0) : Follows X (fun _ => 0) 0 := by
  intro s _
  simp [hx]

variable {Z : ℝ → ℝ}

theorem tube (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t) :
    (F.W i δ e t,F.Y i δ e t) ∈ (D i).nearby ρ := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ((F.interior hi hδ he ht).trans_le H.sub)
  exact ⟨mem_ball.mpr (by rwa [dist_eq_norm]),mem_ball.mpr (by rwa [dist_zero_right])⟩

include F in
theorem loc_actual (hi : i ∈ K) (hz : Follows X Z e) (ht : 0 ≤ t) :
    loc Z (D i) e t ∈ Icc (D i).a (D i).v := by
  rw [loc,← (hz t ht).1]
  exact H.early_mem hi (F.loc_mem i e t) (le_add_of_nonneg_right (hz t ht).2)

theorem physical (hi : i ∈ K) (hδ : H.Tiny δ) (he : e ∈ Icc 0 H.r) (hz : Follows X Z e) :
    (D i).EntryIVP Z δ e (F.W i δ e,F.Y i δ e) := by
  refine ⟨F.start_w i δ e,F.start_y i δ e,fun t ht => ?_⟩
  have hu := F.tube hi hδ (by rw [abs_of_nonneg he.1]; exact he.2) ht
  have hs := R.pulse_actual hi (F.loc_actual hi hz ht) ⟨he.1,he.2.trans H.sub⟩
    (ball_subset_closedBall hu.1) (ball_subset_closedBall hu.2)
  have hw := F.w_deriv i δ e t
  have hy := F.y_deriv i δ e t
  rw [args,loc,(hz t ht).1] at hw hy
  unfold loc at hs
  rw [hs] at hw hy
  simpa only [dynamics,one_smul] using And.intro hw hy

theorem selected (hi : i ∈ K) (hδ : H.Tiny δ) (he : e ∈ Icc 0 H.r) (hz : Follows X Z e) :
    (D i).EntryIVP Z δ e ((D i).layer Z δ e) ∧
    EqOn ((D i).layer Z δ e).1 (F.W i δ e) (Ici 0) ∧
    EqOn ((D i).layer Z δ e).2 (F.Y i δ e) (Ici 0) := by
  have hp := F.physical hi hδ he hz
  have hf : (D i).EntryIVP Z δ e ((D i).layer Z δ e) :=
    Classical.epsilon_spec ⟨_,hp⟩
  let Y := (D i).layer Z δ e
  have hh := R.unique (a := e) (b := 1) (X := loc Z (D i) e)
    (f := fun t => (Y.1 t,Y.2 t)) (g := fun t => (F.W i δ e t,F.Y i δ e t))
    hi ⟨he.1,he.2.trans H.sub⟩ (fun _ ht => F.loc_actual hi hz ht) ordConnected_Ici
    (show (0:ℝ) ∈ Ici 0 from le_rfl) (Prod.ext (hf.1.trans hp.1.symm) (hf.2.1.trans hp.2.1.symm))
    (fun t ht => by
      simpa only [Y,dynamics,loc,one_smul] using
        (hf.2.2 t ht).1.prodMk (hf.2.2 t ht).2)
    (fun t ht => by
      simpa only [dynamics,loc,one_smul] using
        (hp.2.2 t ht).1.prodMk (hp.2.2 t ht).2)
    (fun _ ht => F.tube hi hδ (by rw [abs_of_nonneg he.1]; exact he.2) ht)
  exact ⟨hf,fun _ ht => congrArg Prod.fst (hh ht),fun _ ht => congrArg Prod.snd (hh ht)⟩

theorem star_limit (hi : i ∈ K) (hδ : H.Tiny δ) (he : e ∈ Icc 0 H.r) (hz : Follows X Z e) :
    Tendsto ((D i).layer Z δ e).1 atTop (𝓝 (F.terminal i δ e)) := by
  have hw := (F.selected hi hδ he hz).2.1
  exact (F.w_limit hi hδ (by rw [abs_of_nonneg he.1]; exact he.2)).1.congr'
    ((eventually_ge_atTop 0).mono fun _ ht => (hw ht).symm)

theorem star_eq (hi : i ∈ K) (hδ : H.Tiny δ) (he : e ∈ Icc 0 H.r) (hz : Follows X Z e) :
    (D i).star Z δ e = F.terminal i δ e := (F.star_limit hi hδ he hz).limUnder_eq

include F in
theorem continued (hi : i ∈ K) (hδ : H.Tiny δ) (he : e ∈ Icc 0 H.r) (hz : Follows X Z e) :
    (D i).EntryIVP Z δ e ((D i).layer Z δ e) ∧
    Tendsto ((D i).layer Z δ e).1 atTop (𝓝 ((D i).star Z δ e)) :=
  ⟨(F.selected hi hδ he hz).1,by rw [F.star_eq hi hδ he hz]; exact F.star_limit hi hδ he hz⟩

theorem frozen_eq (hi : i ∈ K) (hδ : H.Tiny δ) (hx : X 0 = 0) :
    EqOn ((D i).frozen δ) (F.Y i δ 0) (Ici 0) :=
  (F.selected hi hδ (left_mem_Icc.mpr H.radius.le) (frozen_stop hx)).2.2

theorem frozen_ode (hi : i ∈ K) (hδ : H.Tiny δ) (hx : X 0 = 0) (ht : 0 ≤ t) :
    HasDerivAt (F.Y i δ 0) ((D i).F (D i).a (D i).w₀ (F.Y i δ 0 t) 0) t := by
  simpa only [add_zero,F.zero_w hi hδ ht] using
    ((F.physical hi hδ (left_mem_Icc.mpr H.radius.le) (frozen_stop hx)).2.2 t ht).2

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
