module

public import Statement
public import Proofs.FrequencyPath
public import Proofs.FrequencyColumn
public import Proofs.QuadraticInputs
public import Proofs.Exponential

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Both normalizations of the exact shifted column -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
open Quadratic
variable {Y : ℂ → Planes} {w : ℂ} {L : ℝ}
local notation "J" => Icc (0:ℝ) 1

structure SaddleRegime (e L : ℝ) : Prop extends RootRegime e where
  size : 1 ≤ L
  back : 100 * L^3 * Real.sqrt e ≤ 1
  front : 16 * L^2 * Real.sqrt e ≤ 1
  damp : Real.exp (-0.5/e) ≤ e^2

theorem SaddleRegime.Lpos (r : SaddleRegime e L) : 0 < L := one_pos.trans_le r.size

theorem SaddleRegime.decay (r : SaddleRegime e L) : Real.exp (-0.5/e) ≤ Real.sqrt e * e :=
  r.damp.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right r.le_root r.pos.le)

theorem saddle_regime (hL : 1 ≤ L) : Small (fun e => SaddleRegime e L) := by
  have hs (C : ℝ) := ((length_small 1).const_mul C).eventually_lt_const
    (show C*0 < 1 by simp)
  filter_upwards [root_regime,hs (100*L^3),hs (16*L^2),
    ScaleLimit.exponential (ξ := 0.5) (by norm_num) 1 (2:ℕ)] with e hr hb hf hd
  simp only [root_scale] at hb hf
  simp only [one_mul,Real.rpow_natCast] at hd
  exact ⟨hr,hL,hb.le,hf.le,hd.le⟩

structure Ray (ν : ℝ) (w : ℂ) : Prop where
  path : ∀ t ∈ J, I*ν+t*w ∈ zone
  lower : 1 ≤ ‖w‖
  upper : ‖w‖ ≤ 8

theorem Ray.negFour (hv : ν ∈ band) : Ray ν (-4) :=
  ⟨fun _ ht => negative_zone hv ht,by norm_num,by norm_num⟩

theorem z_re (ν x : ℝ) : (z ν x).re = x+1 := by simp [z]
theorem z_im (ν x : ℝ) : (z ν x).im = -ν := by simp [z]

theorem z_lower (ν x : ℝ) : |x+1| ≤ ‖z ν x‖ := by
  simpa only [z_re] using abs_re_le_norm (z ν x)

theorem z_upper (hv : ν ∈ band) (hx : x ∈ Icc (-3:ℝ) 4) : ‖z ν x‖ ≤ 8 := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hv.1,
    ← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs]
  linarith [abs_le.mpr (show -(5:ℝ) ≤ x+1 ∧ x+1 ≤ 5 by constructor <;> linarith [hx.1,hx.2]),hv.2]

theorem Ray.input (hv : ν ∈ band) : Ray ν (z ν (-3)) :=
  let hx : (-3:ℝ) ∈ Icc (-3:ℝ) 4 := left_mem_Icc.mpr (by norm_num)
  ⟨fun _ => zone_ray hv hx,(show (1:ℝ) ≤ |-3+1| by norm_num).trans (z_lower _ _),z_upper hv hx⟩

theorem Ray.output (hv : ν ∈ band) (hx : x ∈ Icc (2:ℝ) 4) : Ray ν (z ν x) :=
  let hx' : x ∈ Icc (-3:ℝ) 4 := ⟨by linarith [hx.1],hx.2⟩
  ⟨fun _ => zone_ray hv hx',(show (1:ℝ) ≤ |x+1| by linarith [le_abs_self (x+1),hx.1]).trans
    (z_lower _ _),z_upper hv hx'⟩

theorem z_sq (ν x : ℝ) : ((z ν x)^2).re = (x+1)^2-ν^2 := by
  simp [pow_two,z_re,z_im]

theorem output_sign (hv : ν ∈ band) (hx : x ∈ Icc (2:ℝ) 4) :
    (-(z ν x)^2).re ≤ -1 := by
  rw [neg_re,z_sq]
  nlinarith [hx.1,hv.1,hv.2]

theorem line_deriv {f : ℂ → ℂ} {a b : ℂ} (hd : DifferentiableAt ℂ f (a+t*b)) :
    HasDerivAt (fun t : ℝ => f (a+t*b)) (deriv f (a+t*b) * b) t := by
  simpa only [ofReal_one,one_mul,Function.comp_def] using hd.hasDerivAt.comp t
    (((hasDerivAt_id' t).ofReal_comp.mul_const b).const_add a)

theorem line_coefficient {a b : ℂ} (hb : ‖b‖ ≤ 8) (hM : 1 ≤ M) (hL : 100*M ≤ L)
    (hp : ∀ t ∈ J, a+t*b ∈ zone) {f : ℂ → ℂ}
    (hf : ∀ s ∈ zone, DifferentiableAt ℂ f s ∧ ‖f s‖ ≤ M ∧ ‖deriv f s‖ ≤ M) :
    Coefficient L (fun t : ℝ => b * f (a+t*b)) := by
  intro t ht
  obtain ⟨hd,h,h'⟩ := hf _ (hp _ ht)
  refine ⟨?_,_,(line_deriv hd).const_mul b,?_⟩
  · rw [norm_mul]
    apply (mul_le_mul hb h (norm_nonneg _) (by norm_num)).trans
    linarith
  · rw [norm_mul,norm_mul]
    have hn := one_pos.trans_le hM
    refine (mul_le_mul hb (mul_le_mul h' hb (norm_nonneg _) hn.le)
      (by positivity) (by norm_num)).trans ?_
    linarith

theorem JetBound.lines (h : D.JetBound M) (hL : 100*M ≤ L)
    {a b : ℂ} (hb : ‖b‖ ≤ 8) (hp : ∀ t ∈ J, a+t*b ∈ zone) :
    Coefficient L (fun t : ℝ => b * D.B (a+t*b)) ∧
    Coefficient L (fun t : ℝ => b * D.C (a+t*b)) := by
  obtain ⟨U,ho,hu,hb',hc'⟩ := h.1
  exact ⟨line_coefficient hb h.2.1 hL hp (fun s hs =>
    ⟨hb'.differentiableAt (ho.mem_nhds (hu hs)),(h.2.2 s hs).1,(h.2.2 s hs).2.2.1⟩),
    line_coefficient hb h.2.1 hL hp (fun s hs =>
    ⟨hc'.differentiableAt (ho.mem_nhds (hu hs)),(h.2.2 s hs).2.1,(h.2.2 s hs).2.2.2.1⟩)⟩

theorem Column.ray (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (hw : Ray ν w) :
    Quadratic.System e (w^2) L (fun t : ℝ => w * D.B (I*ν+t*w))
      (fun t : ℝ => w * D.C (I*ν+t*w)) (fun t : ℝ => Y (I*ν+t*w) 0)
      (fun t : ℝ => Y (I*ν+t*w) 1) := by
  obtain ⟨h₁,h₂⟩ := hj.lines hL hw.upper hw.path
  refine ⟨by linarith [hj.2.1],h₁,h₂,fun _ ht => (hy.path _ _ (hw.path _ ht)).1,?_⟩
  intro t ht
  convert (hy.path _ _ (hw.path _ ht)).2 using 1
  ring

theorem swap_system {κ : ℂ} {f g u v : ℝ → ℂ} (h : Quadratic.System e κ L f g u v) (s : ℝ) :
    Quadratic.System e (-κ) L g f (fun t => kernel e κ s t * v t)
      (fun t => kernel e κ s t * u t) := by
  refine ⟨h.size,h.second,h.first,?_,?_⟩
  · intro t ht
    convert (kernel_deriv e κ s t).fun_mul (h.dv _ ht) using 1
    ring
  · intro t ht
    convert (kernel_deriv e κ s t).fun_mul (h.du _ ht) using 1
    ring

theorem Ray.sq (hw : Ray ν w) : 1 ≤ ‖w^2‖ := by
  rw [norm_pow]; exact one_le_pow₀ hw.lower

theorem Column.front (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hx : x ∈ Icc (2:ℝ) 4) :
    let w := z ν x
    Forward e (-(w^2)) L (fun t : ℝ => w * D.C (I*ν+t*w)) (fun t : ℝ => w * D.B (I*ν+t*w))
      (fun t : ℝ => kernel e (w^2) 0 t * Y (I*ν+t*w) 1)
      (fun t : ℝ => kernel e (w^2) 0 t * Y (I*ν+t*w) 0) :=
  ⟨swap_system (hy.ray hj hL (.output hv hx)) 0,r.toRootRegime,output_sign hv hx,r.front,r.decay⟩

end Oscillator
end ReturnLaws
