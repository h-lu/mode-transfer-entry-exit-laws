module

public import Statement
public import Proofs.GraphTrack
public import Proofs.ZeroPolar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smooth scalar roots and quantitative monotonicity -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}

namespace Scalar
variable {f : ℝ → ℝ} {g : Plane → ℝ}

theorem solve (h : ContDiffAt ℝ j g (x,m)) (hj : 1 ≤ j)
    (hp : 0 < deriv (fun z => g (x,z)) m) :
    ∃ u : ℝ → ℝ, u x = m ∧ ContDiffAt ℝ j u x ∧
      ∀ᶠ y in 𝓝 x, g (y,u y) = g (x,m) := by
  have hn : (j:ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have hi : (fderiv ℝ g (x,m) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have he : HasFDerivAt (fun z => g (x,z))
        (fderiv ℝ g (x,m) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) m :=
      (h.differentiableAt hn).hasFDerivAt.comp m (f := fun z => (x,z))
        ((hasFDerivAt_const x m).prodMk (hasFDerivAt_id _))
    rw [← he.fderiv]
    exact Oscillator.Atlas.scalar_inverse hp
  exact ⟨h.implicitFunction hn hi,h.implicitFunction_apply_self hn hi,
    h.contDiffAt_implicitFunction hn hi,h.eventually_apply_implicitFunction hn hi⟩

theorem smooth (h : ContDiffAt ℝ j g (x,f x)) (hj : 1 ≤ j)
    (hp : 0 < deriv (fun z => g (x,z)) (f x))
    (hu : ∀ᶠ p in 𝓝 (x,f x), g p = g (x,f x) → p.2 = f p.1) :
    ContDiffAt ℝ j f x := by
  obtain ⟨u,he,hc,hh⟩ := solve h hj hp
  have ht : Tendsto (fun y => (y,u y)) (𝓝 x) (𝓝 (x,f x)) := by
    simpa only [he] using! (continuousAt_id.prodMk hc.continuousAt).tendsto
  exact hc.congr_of_eventuallyEq
    (((ht.eventually hu).and hh).mono fun _ hy => (hy.1 hy.2).symm)

structure Increasing (f : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  zero : f 0 = 0
  cont : ContinuousOn f (Icc 0 r)
  lower : ∀ m ∈ Ioc 0 r, 1/2 ≤ deriv f m

namespace Increasing
variable (h : Increasing f r)
include h

theorem mono : StrictMonoOn f (Icc 0 r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont
  rw [interior_Icc]
  exact fun m hm => lt_of_lt_of_le (by norm_num) (h.lower m ⟨hm.1,hm.2.le⟩)

theorem slope (ha : a ∈ Icc (0:ℝ) r) (hb : b ∈ Icc (0:ℝ) r) (hab : a ≤ b) :
    b-a ≤ 2*(f b - f a) := by
  have hg : ∀ t ∈ interior (Icc (0:ℝ) r), 1/2 ≤ deriv f t := by
    rw [interior_Icc]; exact fun _ ht => h.lower _ ⟨ht.1,ht.2.le⟩
  have hd : DifferentiableOn ℝ f (interior (Icc 0 r)) :=
    fun t ht => (differentiableAt_of_deriv_ne_zero
      (lt_of_lt_of_le (by norm_num) (hg t ht)).ne').differentiableWithinAt
  linarith only [(convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv h.cont hd hg a ha b hb hab]

theorem inverse (ha : a ∈ Icc (0:ℝ) r) (hb : b ∈ Icc (0:ℝ) r) :
    |a-b| ≤ 2*|f a-f b| := by
  rcases le_total a b with h'|h'
  · rw [abs_sub_comm a,abs_sub_comm (f a),abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonneg (sub_nonneg.mpr (h.mono.monotoneOn ha hb h'))]
    exact h.slope ha hb h'
  rw [abs_of_nonneg (sub_nonneg.mpr h'),abs_of_nonneg (sub_nonneg.mpr (h.mono.monotoneOn hb ha h'))]
  exact h.slope hb ha h'

theorem reaches (hδ : 0 < δ) (hs : 2*δ < r) :
    ∃ m ∈ Ioo (0:ℝ) r, f m = δ := by
  have hr := h.pos.le
  have hl : δ < f r := by
    have hm := h.slope (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
    linarith only [hm,hs,h.zero]
  obtain ⟨m,hm,he⟩ := intermediate_value_Icc hr h.cont
    (show δ ∈ Icc (f 0) (f r) by rw [h.zero]; exact ⟨hδ.le,hl.le⟩)
  refine ⟨m,⟨hm.1.lt_of_ne ?_,hm.2.lt_of_ne ?_⟩,he⟩
  · exact fun h' => hδ.ne (h.zero.symm.trans ((congrArg f h').trans he))
  exact fun h' => hl.ne (he.symm.trans (congrArg f h'))

end Increasing
end Scalar
end Graph
end ReturnLaws

