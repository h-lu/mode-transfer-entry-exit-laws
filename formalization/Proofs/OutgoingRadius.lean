module

public import Statement
public import Proofs.OutgoingRegion
public import Proofs.LateScalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Two oriented radial functions and their strictly increasing inverses -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
open Outgoing
variable {p : Site q d} {v w' : Vec n} {z : ℝ}
variable {a : Launch q n d} {u : Launch q n d × ℝ}

open Graph.Scalar

def radialTest (R : Plant K D γ ρ) (σ : ℝ) (a : Launch q n d) (t : ℝ) :=
  σ * R.radial (a,σ*t)

theorem sign_square (hσ : |σ| = 1) : σ*σ = 1 := by
  rw [← sq,← sq_abs,hσ,one_pow]

theorem radialTest_eq (R : Plant K D γ ρ) (hσ : |σ| = 1) (a : Launch q n d) (t : ℝ) :
    R.radialTest σ a t = t * ‖R.direction (a,σ*t)‖ := by
  rw [radialTest,radial,← mul_assoc,← mul_assoc,sign_square hσ,one_mul]

theorem radialTest_norm (R : Plant K D γ ρ) (hσ : |σ| = 1) (a : Launch q n d) (ht : 0 ≤ t) :
    R.radialTest σ a t = ‖R.beam (a,σ*t)‖ := by
  rw [R.radialTest_eq hσ,beam,norm_smul,Real.norm_eq_abs,abs_mul,hσ,one_mul,abs_of_nonneg ht]

theorem radialTest_deriv (hσ : |σ| = 1) (hd : DifferentiableAt ℝ R.radial (a,σ*t)) :
    HasDerivAt (R.radialTest σ a) (R.slope (a,σ*t)) t := by
  have hh : DifferentiableAt ℝ (fun z => R.radial (a,z)) (σ*t) :=
    hd.comp _ (f := fun z => (a,z)) (by fun_prop)
  have hv : HasDerivAt (fun x => σ*x) σ t := by
    simpa using (hasDerivAt_id' t).const_mul σ
  apply ((hh.hasDerivAt.comp t hv).const_mul σ).congr_deriv
  rw [mul_comm _ σ,← mul_assoc,sign_square hσ,one_mul]
  rfl

theorem Regular.dir_pos (h : R.Regular u) : 0 < ‖R.direction u‖ :=
  lt_trans (by norm_num) h.low

theorem Regular.radial (h : R.Regular u) : ContDiffAt ℝ ∞ R.radial u :=
  R.radial_cd h.valid h.dir_pos

theorem Regular.rising_near (h : R.Regular u) :
    ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ R.radial v ∧ 1/2 < R.slope v := by
  filter_upwards [(h.radial.of_le (m := 1) (by simp)).eventually (by simp),
    (R.slope_cd h.radial).continuousAt.eventually (lt_mem_nhds h.rising)] with v hv hw
  exact ⟨hv.differentiableAt one_ne_zero,hw⟩

namespace Region
variable (h : R.Region r)
include h

theorem along (ha : a ∈ pins K D) (hσ : |σ| = 1) (ht : t ∈ Icc 0 r) :
    R.Regular (a,σ*t) :=
  h.good _ ha _ (by rw [abs_mul,hσ,one_mul,abs_of_nonneg ht.1]; exact ht.2)

theorem increasing_near (ha : a ∈ pins K D) (hσ : |σ| = 1) :
    ∀ᶠ b in 𝓝 a, Increasing (R.radialTest σ b) r := by
  have he : ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 r,
      DifferentiableAt ℝ R.radial (b,σ*t) ∧ 1/2 < R.slope (b,σ*t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : ContinuousAt (fun v : Launch q n d × ℝ => (v.1,σ*v.2)) (a,t) := by fun_prop
    exact hc.eventually (h.along ha hσ ht).rising_near
  filter_upwards [he] with b hb
  refine ⟨h.pos,by simp [radialTest,R.radial_zero],?_,?_⟩
  · intro t ht
    exact (radialTest_deriv hσ (hb t ht).1).continuousAt.continuousWithinAt
  intro t ht
  have hd := hb _ (Ioc_subset_Icc_self ht)
  exact hd.2.le.trans_eq (radialTest_deriv hσ hd.1).deriv.symm

theorem increasing (ha : a ∈ pins K D) (hσ : |σ| = 1) :
    Increasing (R.radialTest σ a) r := (h.increasing_near ha hσ).self_of_nhds

end Region

def level (R : Plant K D γ ρ) (r δ σ : ℝ) (a : Launch q n d) : ℝ :=
  Classical.epsilon fun t => t ∈ Ioo (0:ℝ) r ∧ R.radialTest σ a t = δ

theorem level_spec (h : Increasing (R.radialTest σ a) r) (hδ : 0 < δ) (hs : 2*δ < r) :
    R.level r δ σ a ∈ Ioo (0:ℝ) r ∧ R.radialTest σ a (R.level r δ σ a) = δ :=
  Classical.epsilon_spec (h.reaches hδ hs)

theorem level_cd (h : R.Region r) (hδ : 0 < δ) (hs : 2*δ < r)
    (hσ : |σ| = 1) (ha : a ∈ pins K D) : ContDiffAt ℝ ∞ (R.level r δ σ) a := by
  let t := R.level r δ σ a
  obtain ⟨ht,he⟩ := level_spec (h.increasing ha hσ) hδ hs
  have h₀ := h.along ha hσ (Ioo_subset_Icc_self ht)
  have hd := radialTest_deriv hσ (h₀.radial.differentiableAt (by simp))
  have hu : 0 < deriv (fun t => R.radialTest σ a t - δ) (R.level r δ σ a) := by
    rw [(hd.sub_const δ).deriv]
    exact lt_trans (by norm_num) h₀.rising
  have hc : ContDiffAt ℝ ∞ (Function.uncurry (fun b u => R.radialTest σ b u - δ)) (a,t) :=
    (contDiffAt_const.mul (h₀.radial.comp (a,t)
      (f := fun z : Launch q n d × ℝ => (z.1,σ*z.2)) (by fun_prop))).sub contDiffAt_const
  apply implicit_smooth (G := fun b u => R.radialTest σ b u - δ) hc
    (Oscillator.Atlas.scalar_inverse hu) (sub_eq_zero.mpr he) (isOpen_Ioo.mem_nhds ht)
  filter_upwards [h.increasing_near ha hσ] with b hb u hu' he'
  obtain ⟨hb₁,hb₂⟩ := level_spec hb hδ hs
  exact hb.mono.injOn (Ioo_subset_Icc_self hb₁) (Ioo_subset_Icc_self hu')
    (hb₂.trans (sub_eq_zero.mp he').symm)

end Plant
end Passage
end ReturnLaws
