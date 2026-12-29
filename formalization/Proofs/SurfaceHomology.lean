module

public import Statement
public import Proofs.SurfaceDivision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Vanishing of successive complementary coefficients by invariance -/

set_option synthInstance.maxHeartbeats 180000
namespace Surface
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x m e a b r ρ C K : ℝ} {i j k : ℕ}
variable [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {l : ℝ → ℝ} {V W U : ℝ × ℝ → E} {p : ℕ}

omit [CompleteSpace E] in
theorem cancel_coordinate (hv : ContinuousAt V (x,m)) (hw : ContinuousAt W (x,m))
    (he : ∀ᶠ t in 𝓝 m, t • V (x,t) = t • W (x,t)) : V (x,m) = W (x,m) := by
  by_cases hm : m = 0
  · subst m
    have ht : Tendsto (fun t => (x,t)) (𝓝[>] (0:ℝ)) (𝓝 (x,0)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique_of_eventuallyEq (hv.tendsto.comp ht) (hw.tendsto.comp ht)
    filter_upwards [he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)),self_mem_nhdsWithin] with t h ht
    exact (smul_right_injective E (ne_of_gt (show 0 < t from ht))) h
  exact smul_right_injective E hm he.self_of_nhds

def shifted (A : ℝ → E →L[ℝ] E) (l : ℝ → ℝ) (x : ℝ) :=
  A x - l x • ContinuousLinearMap.id ℝ E

def law (A : ℝ → E →L[ℝ] E) (l : ℝ → ℝ) (V U : ℝ × ℝ → E) (p : ℕ) (q : ℝ × ℝ) :=
  A q.1 (V q) = l q.1 • (q.2 • partial₂ V q) + q.2^p • U q

/-- All shifts are taken on a local neighborhood that may depend on the finite order. -/
structure Equation (b : ℝ) (A : ℝ → E →L[ℝ] E) (l : ℝ → ℝ) (V U : ℝ × ℝ → E) (p : ℕ) :
    Prop where
  operator : ContinuousAt A b
  inverse : (A b).IsInvertible
  slope : ContinuousAt l b
  center : l b = 0
  source : ∀ᶠ q in 𝓝 (b,(0:ℝ)), ContinuousAt U q
  smooth : ContDiffAt ℝ (p+1:ℕ) V (b,0)
  holds : ∀ᶠ q in 𝓝 (b,(0:ℝ)), law A l V U p q

namespace Equation
variable (h : Equation b A l V U (p+1))
include h

theorem axis : ∀ᶠ x in 𝓝 b, V (x,0) = 0 := by
  have ht : Tendsto (fun x => (x,(0:ℝ))) (𝓝 b) (𝓝 (b,0)) := continuousAt_id.prodMk continuousAt_const
  filter_upwards [h.operator.eventually h.inverse.eventually_nhds,ht.eventually h.holds]
    with x hi he
  apply hi.injective
  simp [law] at he
  rwa [map_zero]

theorem normalized : ∀ᶠ q in 𝓝 (b,(0:ℝ)), q.2 • factor V q = V q := by
  filter_upwards [factor_near (h.smooth.of_le (by exact_mod_cast (by omega : 1 ≤ p+1+1))),
    continuousAt_fst.eventually h.axis] with q he ha
  rwa [ha,sub_zero] at he

theorem derivative : ∀ᶠ q in 𝓝 (b,(0:ℝ)), partial₂ V q =
    q.2 • partial₂ (factor V) q + factor V q := by
  filter_upwards [h.normalized.eventually_nhds,h.smooth.eventually (by simp),
    (factor_smooth h.smooth).eventually (by simp)] with ⟨x,m⟩ he hv hw
  have hz : (fun y => V (x,y)) =ᶠ[𝓝 m] (fun y => y • factor V (x,y)) :=
    ((continuousAt_const (y := x)).prodMk (continuousAt_id (x := m))).eventually he |>.mono
      fun _ ht => ht.symm
  have hd := (hasDerivAt_id' m).fun_smul (partial_eq (hw.differentiableAt (by simp)))
  rw [one_smul] at hd
  exact (partial_eq (hv.differentiableAt (by simp))).unique (hd.congr_of_eventuallyEq hz)


theorem divided_law : ∀ᶠ q in 𝓝 (b,(0:ℝ)),
    q.2 • (shifted A l q.1 (factor V q)) =
      q.2 • (l q.1 • (q.2 • partial₂ (factor V) q) + q.2^p • U q) := by
  filter_upwards [h.normalized,h.derivative,h.holds] with q hn hd he
  rw [law,hd,← hn] at he
  rw [shifted,sub_apply,smul_apply,ContinuousLinearMap.id_apply,smul_sub,← map_smul,he,
    pow_succ]
  module

theorem next : Equation b (shifted A l) l (factor V) U p := by
  have hp : ContinuousAt (shifted A l) b :=
    h.operator.sub (h.slope.smul continuousAt_const)
  have hi : shifted A l b = A b := by rw [shifted,h.center,zero_smul,sub_zero]
  have hf := factor_smooth h.smooth
  refine ⟨hp,hi.symm ▸ h.inverse,h.slope,h.center,h.source,hf,?_⟩
  filter_upwards [h.divided_law.eventually_nhds,h.source,
    hf.eventually (by simp),(partial_smooth hf).eventually (by simp)] with ⟨x,m⟩ he hu hv hd
  have hm : ContinuousAt (@Prod.snd ℝ ℝ) (x,m) := continuousAt_snd
  have hw := hv.continuousAt
  have ht : ContinuousAt (fun q : ℝ × ℝ => shifted A l x (factor V q)) (x,m) :=
    (shifted A l x).continuous.continuousAt.comp hw
  have hs := ((hm.smul hd.continuousAt).const_smul (l x)).add ((hm.pow p).smul hu)
  apply cancel_coordinate ht hs
  exact ((continuousAt_const (y := x)).prodMk (continuousAt_id (x := m))).eventually he

end Equation


theorem Equation.split (h : Equation b A l V U p) :
    ∃ R : ℝ × ℝ → E, ContDiffAt ℝ 1 R (b,0) ∧
      ∀ᶠ q in 𝓝 (b,(0:ℝ)), V q = q.2^p • R q := by
  induction p generalizing V A with
  | zero =>
    exact ⟨V,by simpa using h.smooth,Eventually.of_forall fun _ => by simp⟩
  | succ p ih =>
    obtain ⟨R,hr,he⟩ := ih h.next
    refine ⟨R,hr,?_⟩
    filter_upwards [h.normalized,he] with q hq hv
    rw [← hq,hv,smul_smul,pow_succ']

theorem Equation.bound (h : Equation b A l V U p) :
    ∃ C > 0, ∀ᶠ q in 𝓝 (b,(0:ℝ)), ‖V q‖ ≤ C*|q.2|^p := by
  obtain ⟨R,hr,he⟩ := h.split
  refine ⟨‖R (b,0)‖+1,by positivity,?_⟩
  filter_upwards [hr.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _)),he] with q hq hv
  rw [hv,norm_smul,Real.norm_eq_abs,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right hq.le (by positivity)

theorem Equation.tangent (h : Equation b A l V U (p+1+1)) : partial₂ V (b,0) = 0 := by
  rw [h.derivative.self_of_nhds,h.next.axis.self_of_nhds,zero_smul,zero_add]

end Surface
end ReturnLaws

