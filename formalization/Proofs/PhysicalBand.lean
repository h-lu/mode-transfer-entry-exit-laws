module

public import Statement
public import Proofs.ExteriorPiece
public import Proofs.WindowBounds
public import Proofs.JetUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform estimates in a regular band at a fixed physical distance -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {u v L : ℝ}

def Band (F : ℝ → ℝ → Op n) (a b : ℝ) :=
  ∀ x ∈ Icc a b, (∀ᶠ q in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ (Function.uncurry F) q) ∧
    Leader (F 0 x) (absc (F 0 x)) 0

namespace Band
variable (H : Band F a b)
include H

theorem line : ∀ᶠ C : ℝ in atTop, Small fun e => ∀ x ∈ Icc a b,
    ‖projector (F 0 x)‖ ≤ C ∧ ‖projector (F e x) - projector (F 0 x)‖ ≤ C*e := by
  let G := fun e x => projector (F e x)
  have hd (x) (hx : x ∈ Icc a b) : ContDiffAt ℝ ∞ (Function.uncurry G) (0,x) :=
    (projector_cd (H x hx).2).comp (0,x) (f := Function.uncurry F) (H x hx).1.self_of_nhds
  filter_upwards [strip_sup (A := G) (fun _ hx => (hd _ hx).continuousAt),
    strip_lip (A := G) hd] with C hc hl
  have ht : Tendsto (fun e : ℝ => (e,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  filter_upwards [ScaleLimit.pos,ht.eventually hl] with e he hu x hx
  exact ⟨hc.self_of_nhds _ hx,by simpa only [sub_zero,Real.norm_eq_abs,abs_of_pos he] using hu x hx⟩

theorem controls : ∀ᶠ K : ℝ in atTop, ∀ᶠ e in 𝓝 (0:ℝ), ∀ x ∈ Icc a b,
    (∀ᶠ q in 𝓝 (e,x), ContDiffAt ℝ ∞ (Function.uncurry F) q) ∧
    Point (Function.uncurry F) (e,x) K := by
  let P := fun u : ℝ × ℝ => fun x : ℝ =>
    (∀ᶠ q in 𝓝 (u.2,x), ContDiffAt ℝ ∞ (Function.uncurry F) q) ∧
    Point (Function.uncurry F) (u.2,x) u.1
  have hu : ∀ᶠ u in (atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ), ∀ x ∈ Icc a b, P u x := by
    apply compact_filter (P := P) isCompact_Icc
    intro x hx
    obtain ⟨M,hm⟩ := point_near (H x hx).1.self_of_nhds (H x hx).2
    have ht : Tendsto (fun u : (ℝ × ℝ) × ℝ => (u.1.2,u.2))
        (((atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)) ×ˢ 𝓝 x) (𝓝 (0,x)) :=
      (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
    have hK : Tendsto (fun u : (ℝ × ℝ) × ℝ => u.1.1)
        (((atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)) ×ˢ 𝓝 x) atTop := tendsto_fst.comp tendsto_fst
    filter_upwards [ht.eventually hm,ht.eventually (eventually_eventually_nhds.mpr (H x hx).1),
      hK.eventually (eventually_ge_atTop M)] with z hh hg hL
    exact ⟨hg,hh.mono hL⟩
  exact hu.curry

theorem plain (hδ : 0 < δ) :
    ∀ᶠ C : ℝ in atTop, Small fun e => ∀ s t, Icc s t ⊆ Icc a b → δ ≤ t-s →
      Plain (F e) e s t C := by
  obtain ⟨K,hK,hL,hM,hb⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (b-a)).and ((eventually_ge_atTop (1/δ)).and H.controls))).exists
  filter_upwards [plain_uniform (n := n) K] with C hC
  filter_upwards [hC,hb.filter_mono nhdsWithin_le_nhds] with e he hh s t hs ht
  have hst := sub_pos.mp (hδ.trans_le ht)
  have hf : SmoothNear (F e) (Icc s t) := by
    apply SmoothNear.of_eventually
    intro x hx
    have hc : ContinuousAt (fun y => (e,y)) x := by fun_prop
    filter_upwards [hc.eventually (hh x (hs hx)).1] with y hy
    exact hy.comp y (f := fun z => (e,z)) (by fun_prop)
  apply he
  refine stretch_curve (H := Function.uncurry F) (z := fun x => (e,x)) (ν := fun _ => 1)
    hf hK hst (((div_le_iff₀ hδ).mp hM).trans
      (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hK))) (fun _ _ => ⟨1,one_pos,le_rfl,
      (one_smul _ _).symm⟩) continuousOn_const (by intros; norm_num) ?_ ?_
      (fun x hx => (hh _ (hs hx)).2)
  · intro u hu v hv
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    exact (sub_le_sub (hs ⟨hu.1.trans hv.1,hv.2⟩).2 (hs hu).1).trans hL
  intro x _
  exact ⟨_,(hasDerivAt_const x e).prodMk (hasDerivAt_id' x),by simp [Prod.norm_def]⟩

end Band

end Window
end ReturnLaws
