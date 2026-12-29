module

public import Statement
public import Proofs.MassSwitch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 130000

namespace ReturnLaws


/-! ## The smooth norm of the extended shooting flow at a first hit -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}

theorem data_smooth (S : Shot s) (e : ℝ) : ContDiff ℝ ∞ (S.data e) := by
  rw [show S.data e = fun d => d • S.data e 1 from funext fun d => by
    simpa only [one_mul] using S.data_hom e 1 d]
  fun_prop

namespace Model
variable (F : S.Model e)

def surface (z : ℝ × ℝ) := ‖F.path z.2 (S.D.X z.1)‖

theorem path_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => F.path z.1 z.2) :=
  F.flow.run_cd 0 S.start (S.data_smooth e)

theorem separation (ha : ∀ x ∈ Icc S.start y, ‖F.path d x‖ < S.δ) :
    ∀ᶠ r in 𝓝 d, ∀ x ∈ Icc S.start y, ‖F.path r x‖ < S.δ := by
  apply compact_filter isCompact_Icc (l := 𝓝 d) (P := fun r x => ‖F.path r x‖ < S.δ)
  intro x hx
  rw [← nhds_prod_eq]
  have hc : ContinuousAt (fun z : ℝ × ℝ => ‖F.path z.1 z.2‖) (d,x) :=
    (F.path_smooth.continuous.continuousAt (x := (d,x))).norm
  exact hc.eventually (gt_mem_nhds (ha _ hx))

theorem surface_cont (hs : S.Stage) (ht : t ∈ Icc (-S.T₁) S.T₁) (d : ℝ) :
    ContinuousAt F.surface (t,d) := by
  have hx : ContinuousAt (fun z : ℝ × ℝ => (z.2,S.D.X z.1)) (t,d) :=
    continuousAt_snd.prodMk ((hs.coord.1.at_point ht).continuousAt.comp (f := Prod.fst) continuousAt_fst)
  exact ((F.path_smooth.continuous.continuousAt (x := (d,S.D.X t))).comp
    (f := fun z : ℝ × ℝ => (z.2,S.D.X z.1)) hx).norm

theorem surface_eq (hs : S.Stage) (hh : S.Hit e d t) :
    F.surface (t,d) = S.δ := by
  rw [← hh.size,(F.of_stop hs (.inl hh)).eq]
  rfl

theorem smooth (hs : S.Stage) (hh : S.Hit e d t) :
    ContDiffAt ℝ ∞ F.surface (t,d) := by
  have hx := hs.coord.1.at_point (Ioc_subset_Icc_self hh.1)
  have hy : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (z.2,S.D.X z.1)) (t,d) :=
    contDiffAt_snd.prodMk (hx.comp (t,d) contDiffAt_fst)
  refine (F.path_smooth.contDiffAt.comp _ hy).norm ℝ (norm_pos_iff.mp ?_)
  exact hs.pos.trans_eq (F.surface_eq hs hh).symm

theorem surface_time (h : S.Sample T e d C ξ) (ht : t ∈ Icc (-T) T) (hh : S.Hit e d t) :
    0 < fderiv ℝ F.surface (t,d) (1,0) := by
  have hv := F.of_stop h.stage (.inl hh)
  have hx := h.stage.coord.1.at_point (Ioc_subset_Icc_self hh.1)
  have hl := ((h.signs.2.2 h.feedback _ ht hh).1)
  have hp := pos_of_mul_pos_right (hl.1.trans_le hl.2.1) (zero_le_one.trans h.large)
  have he : (fun z => ‖S.y e d (S.D.X z)‖) =ᶠ[𝓝 t] (fun z => F.surface (z,d)) :=
    (hx.continuousAt.eventually hv.path_eq).mono (fun _ hy => congrArg norm hy)
  have hd : HasDerivAt (fun z => F.surface (z,d)) (fderiv ℝ F.surface (t,d) (1,0)) t :=
    ((F.smooth h.stage hh).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (l := F.surface) (l' := fderiv ℝ F.surface (t,d)) (f := fun z => (z,d))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ d))
  rwa [he.deriv_eq,hd.deriv] at hp

theorem surface_height (h : S.Sample T e d C ξ) (ht : t ∈ Icc (-T) T) (hh : S.Hit e d t) :
    0 < fderiv ℝ F.surface (t,d) (0,1) := by
  have hv := F.of_stop h.stage (.inl hh)
  have hl := ((h.signs.2.2 h.feedback _ ht hh).2)
  have hp := pos_of_mul_pos_right (hl.1.trans_le hl.2.1) (zero_le_one.trans h.large)
  have hy : Tendsto (fun z : ℝ => (z,S.D.X t)) (𝓝 0) (𝓝 (0,S.D.X t)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have he : (fun z => ‖S.y e (d*Real.exp z) (S.D.X t)‖) =ᶠ[𝓝 0]
      (fun z => F.surface (t,d*Real.exp z)) :=
    (hy.eventually hv.near).mono (fun _ hu => congrArg norm hu.eq)
  have hx := (Real.hasDerivAt_exp 0).const_mul d
  rw [Real.exp_zero,mul_one] at hx
  have ha := (hasDerivAt_const _ t).prodMk hx
  have hb : DifferentiableAt ℝ F.surface (t,d*Real.exp 0) := by
    rw [Real.exp_zero,mul_one]
    exact (F.smooth h.stage hh).differentiableAt (by simp)
  have hd : HasDerivAt (fun z => F.surface (t,d*Real.exp z))
      (fderiv ℝ F.surface (t,d*Real.exp 0) (0,d)) 0 := hb.hasFDerivAt.comp_hasDerivAt 0
        (l := F.surface) (l' := fderiv ℝ F.surface (t,d*Real.exp 0)) (f := fun z => (t,d*Real.exp z)) ha
  rw [he.deriv_eq,hd.deriv,Real.exp_zero,mul_one,
    show ((0:ℝ),d) = d • ((0:ℝ),(1:ℝ)) by simp,map_smul,smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp h.height.le

end Model
end Shot
end ReturnLaws
