module

public import Statement
public import Proofs.EntryIncident
public import Proofs.EntryInward

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The nonlinear frozen entrance excites the actual dual line -/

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


def gap (H : R.Gauge) := min (min H.μ γ) (1/2)

theorem gap_pos (H : R.Gauge) : 0 < H.gap :=
  lt_min (lt_min H.damping R.base.pos) (by norm_num)

theorem gap_le (H : R.Gauge) : H.gap ≤ H.μ :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem modes (H : R.Gauge) :
    ∃ L ≥ 1, ∃ M ≥ 1, ∀ i ∈ K, let P := D i
      Layer.Modes (P.A₀ P.a) (P.lam P.a) (P.r P.a) (P.l P.a) H.gap L M := by
  have hc := continuousOn_id.prodMk R.base.entry_cont
  have hs : MapsTo (fun i => (i,(D i).a)) K (sites K D) :=
    fun i hi => ⟨hi,left_mem_Icc.mpr (R.base.entry i hi).order.le⟩
  have h (i) (hi : i ∈ K) := (R.base.entry i hi).spectral (R.base.entry i hi).start
  obtain ⟨L,hL,M,hM,hw⟩ := Layer.modes R.base.compact (R.base.linear_cont.comp hc hs)
    (R.base.lam_cont.comp hc hs) R.base.pos.le (η := H.gap)
    ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans_lt (by norm_num))
    (fun i hi => ⟨(h i hi).1,_,_,(h i hi).2.1⟩)
  exact ⟨L,hL,M,hM,fun i hi => hw i hi _ _ (h i hi).2⟩

def quadratic (H : R.Gauge) := H.L * (2*H.M)^2

namespace Walk
variable (F : H.Walk X)

def rem (i : Vec q) (δ t : ℝ) :=
  let P := D i
  Real.exp (-P.lam P.a*t) • ((R.pulse (F.args i δ 0 t)).2 - P.A₀ P.a (F.Y i δ 0 t))

theorem rem_bound (hi : i ∈ K) (hδ : H.Tiny δ) (hx : X 0 = 0) (ht : 0 ≤ t) :
    ‖F.rem i δ t‖ ≤ H.quadratic * δ^2 * Real.exp (-H.gap*t) := by
  have he : |(0:ℝ)| ≤ H.r := by simpa using H.radius.le
  have hy := (max_lt_iff.mp (F.interior hi hδ he ht)).2.le
  have h₁ := H.fast_error hi hy (x := loc X (D i) 0 t) (e := 0)
    (w := F.W i δ 0 t) (by simp [loc,hx]) (by simp)
    (by rw [F.zero_w hi hδ ht]; simp) le_rfl
  have hm := H.Mpos
  have hl := H.Lpos
  have hd := hδ.1
  have h₂ := F.decay hi hδ he ht
  have h₃ := h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hl.le) h₂
    (norm_nonneg _) (by positivity))
  rw [rem,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le).trans
  have h₄ : Real.exp ((((D i).lam (D i).a + H.μ)*t) +
      (((D i).lam (D i).a + H.μ)*t) + (-(D i).lam (D i).a*t)) ≤ Real.exp (-H.gap*t) := by
    rw [← add_mul,← add_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith only [H.start hi,H.gap_le,H.damping]) ht
  apply le_trans _ (mul_le_mul_of_nonneg_left h₄
    (show 0 ≤ H.quadratic*δ^2 from by unfold quadratic; positivity))
  rw [Real.exp_add,Real.exp_add,quadratic]
  exact le_of_eq (by ring)

theorem signal (hi : i ∈ K) (hδ : H.Tiny δ) (hx : X 0 = 0) :
    let P := D i
    Layer.Signal (P.A₀ P.a) (P.lam P.a) (Layer.leading (P.lam P.a) (F.Y i δ 0))
      (F.rem i δ) P.θ δ H.gap H.quadratic := by
  have hc : Continuous (F.Y i δ 0) :=
    continuous_iff_continuousAt.mpr fun s => (F.y_deriv i δ 0 s).continuousAt
  have hr := (F.rhs_cont i δ 0).snd
  have hl := H.Lpos
  refine ⟨by simp [Layer.leading,F.start_y],(R.base.entry i hi).unit,
    ⟨hδ.1.le,hδ.2.1.le.trans H.small⟩,H.gap_pos,by unfold quadratic; positivity,?_,
    fun t _ => Layer.renormalize (F.y_deriv i δ 0 t) _ _,fun _ ht => F.rem_bound hi hδ hx ht⟩
  exact (Continuous.smul (by fun_prop : Continuous
    (fun t => Real.exp (-(D i).lam (D i).a*t))) (hr.sub (((D i).A₀ (D i).a).continuous.comp
      hc))).continuousOn

include F in
theorem incident (hi : i ∈ K) (hδ : H.Tiny δ) (hx : X 0 = 0)
    (hm : let P := D i
      Layer.Modes (P.A₀ P.a) (P.lam P.a) (P.r P.a) (P.l P.a) H.gap L M) :
    let P := D i
    let y := P.frozen δ
    Tendsto (fun s => Real.exp (-P.lam P.a*s) * P.l P.a (y s)) atTop (𝓝 (P.incident δ)) ∧
    |P.incident δ - δ * P.l P.a P.θ| ≤ Layer.errorSize H.gap L H.quadratic * δ^2 ∧
    ∀ s ≥ 0, ‖Real.exp (-P.lam P.a*s) • y s - P.incident δ • P.r P.a‖ ≤
      Layer.tailSize H.gap L M H.quadratic * Real.exp (-H.gap*s) := by
  let P := D i
  let f := Layer.leading (P.lam P.a) (F.Y i δ 0)
  have hs := F.signal hi hδ hx
  have ht : Tendsto (fun s => Real.exp (-P.lam P.a*s) * P.l P.a (P.frozen δ s)) atTop
      (𝓝 (Layer.amplitude (P.l P.a) f)) := by
    apply (hs.row_integral hm).1.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    have hh : P.frozen δ t = F.Y i δ 0 t := F.frozen_eq hi hδ hx h
    simp only [Layer.leading,hh,map_smul,smul_eq_mul,P]
  have he : (D i).incident δ = Layer.amplitude (P.l P.a) f := ht.limUnder_eq
  dsimp only
  rw [he]
  refine ⟨ht,hs.quadratic hm,fun t ht => ?_⟩
  rw [F.frozen_eq hi hδ hx ht]
  exact hs.tail hm ht

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
