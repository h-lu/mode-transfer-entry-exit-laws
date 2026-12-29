module

public import Statement
public import Proofs.SecondaryBand

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A uniform exponential bound for the true complementary dynamics -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

def GreenBound (P : Passage n d m) (γ e M : ℝ) :=
  1 < n → ∃ B : ℝ → Op n,
    ContinuousOn B (Icc P.u P.v) ∧
    (∀ x ∈ Icc P.u P.v, ∀ y, B x (P.complement x y) = P.A₀ x (P.complement x y)) ∧
    OnPairs P.u P.v fun s t =>
      ‖normEvol B P.ν e t s‖ ≤ M * Real.exp (-(γ/2) * ((t-s)/e))

structure EndFrame (P : Passage n d m) (γ e M : ℝ) : Prop where
  side : P.Admissible γ
  gap : 0 < γ
  step : e ∈ Ioc 0 1
  size : 1 ≤ M
  width : P.v-P.u ≤ M
  rows : ∀ t ∈ Icc P.u P.v, ‖P.l t‖ ≤ M ∧ ‖deriv P.r t‖ ≤ M ∧ ‖deriv P.l t‖ ≤ M
  active : P.GreenBound γ e M

namespace Plant
variable (R : Plant K D γ ρ)

def displace (c : ℝ) (y : Triple n) : Op n := y.1 - c • outer y.2.1 y.2.2

theorem displace_cont (c : ℝ) : Continuous (displace (n := n) c) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (contDiffAt_fst.sub ((contDiffAt_const (c := c) (n := ∞) (𝕜 := ℝ)).smul
    (cd_outer contDiffAt_snd.snd contDiffAt_snd.fst))).continuousAt

include R

theorem green (ha : ∀ i ∈ K, (D i).Admissible γ) :
    ∃ M > 0, Small fun e => ∀ i ∈ K, (D i).GreenBound γ e M := by
  by_cases hn : 1 < n
  case neg => exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ hn' => (hn hn').elim⟩
  obtain ⟨L,hL,hw⟩ := R.base.width
  obtain ⟨N,hN,hb⟩ := R.trace_bound
  obtain ⟨C,hC,hr⟩ := root_bound N n
  let T := max L N
  let f := displace (n := n) (2*C)
  have ht : 0 < T := lt_max_of_lt_left hL
  obtain ⟨M,hM,hm⟩ := fast_maps (zero_lt_one.trans hn) (triples_compact R.base)
    (displace_cont (2*C)).continuousOn (half_pos R.base.pos) ht
  refine ⟨M,hM,?_⟩
  filter_upwards [hm] with e he i hi _
  have hp := ha i hi
  have hz : MapsTo (R.trace i) (Icc (D i).u (D i).v) (triples K D) :=
    fun _ hx => R.trace_mem hi (hp.entry.finish hx)
  have hs : Speed (R.trace i) (D i).u (D i).v T := fun x hx =>
    ⟨(R.trace_cd hi (hp.entry.finish hx)).differentiableAt (by simp),
      (hb _ hi _ (hp.entry.finish hx)).2.trans (le_max_right ..)⟩
  have hx (x) (hx : x ∈ Icc (D i).u (D i).v) :
      f (R.trace i x) = (D i).secondary (2*C) x := by
    unfold f displace trace secondary
    rw [R.origin_eq hi (hp.entry.finish hx).1]
  refine ⟨f ∘ R.trace i,(displace_cont _).comp_continuousOn
    (fun _ hx => (hs _ hx).1.continuousAt.continuousWithinAt),?_,?_⟩
  · intro x h₀ y
    rw [Function.comp_apply,hx _ h₀,hp.on_complement h₀]
  have hv : (D i).v - (D i).u ≤ T :=
    ((sub_le_sub_left hp.entry.au.le _).trans (hw _ hi)).trans (le_max_left ..)
  apply he _ _ hv _ hz hs (D i).ν hp.nu_cont
  intro x h₀
  change Below (f (R.trace i x)) _
  rw [show 2*(γ/2) = γ by ring,hx x h₀]
  have hy := (hb _ hi _ (hp.entry.finish h₀)).1
  rw [trace,Prod.norm_def,R.origin_eq hi (hp.entry.finish h₀).1] at hy
  exact hp.shift h₀ hn hC (hr _ (max_le_iff.mp hy).1)

theorem end_frame (ha : ∀ i ∈ K, (D i).Admissible γ) :
    ∀ᶠ M : ℝ in atTop, Small fun e => ∀ i ∈ K, (D i).EndFrame γ e M := by
  obtain ⟨C,_,hc⟩ := R.green ha
  obtain ⟨L,_,hw⟩ := R.base.width
  obtain ⟨N,hN,hb⟩ := R.trace_bound
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop N,eventually_ge_atTop C]
    with M h₀ h₁ h₂
  filter_upwards [Ioo_mem_nhdsGT one_pos,hc] with e he ht i hi
  have hp := ha i hi
  refine ⟨hp,R.base.pos,⟨he.1,he.2.le⟩,hN.trans h₁,
    ((sub_le_sub_left hp.entry.au.le _).trans (hw _ hi)).trans h₀,?_,?_⟩
  · intro x hx
    have hh := hp.entry.finish hx
    have hh' := hb _ hi _ hh
    rw [R.trace_deriv hi hh] at hh'
    simp only [trace,Prod.norm_def,max_le_iff] at hh'
    exact ⟨hh'.1.2.2.trans h₁,hh'.2.2.1.trans h₁,hh'.2.2.2.trans h₁⟩
  intro hn
  obtain ⟨B,hB,hg,hr⟩ := ht _ hi hn
  exact ⟨B,hB,hg,fun s hs t ht => (hr s hs t ht).trans
    (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)⟩

end Plant

end Passage
end ReturnLaws
