module

public import Statement
public import Proofs.SmoothIrreducible

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Physical interpretation of a prescribed transfer -/

namespace Oscillator.Prescribe
open Complex Gaussian
local notation "J" => Icc (-2:ℝ) 5
local notation "Jl" => Icc (-2:ℝ) 0
local notation "Jr" => Icc (0:ℝ) 5
variable {D : Oscillator} {e s x t y M A : ℝ} {p q : ℂ} {Y : ℝ → Planes}
open Metric
variable {T : ℂ → ℂ}
variable {C : ℝ → ℝ → ℂ} {ν ξ K b : ℝ}

theorem slices (h : SmoothOne C) : Small fun e => (smoothPair C e).Slice 2 := by
  obtain ⟨U,ho,hs,hc⟩ := h.1
  let S := {p : ℝ × ℝ | p ∈ U ∧ ‖C p.1 p.2‖ < 2}
  have ht : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hu := ho.mem_nhds hp.1
    exact inter_mem hu ((hc.continuousOn.continuousAt hu).norm.preimage_mem_nhds
      (gt_mem_nhds hp.2))
  have hi : J ×ˢ {(0:ℝ)} ⊆ S := by
    rintro ⟨x,e⟩ hx
    refine ⟨hs hx,?_⟩
    have he : e = 0 := hx.2
    simp only [he,(h.2 x hx.1).1,norm_one]
    norm_num
  obtain ⟨V,W,_,hw,hv,h₀,hh⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton ht hi
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hw.mem_nhds (h₀ (mem_singleton (0:ℝ))))] with e he
  have hm (x) (hx : x ∈ J) : (x,e) ∈ S := hh ⟨hv hx,he⟩
  simp only [smoothPair,Slice,ofReal_re,norm_one]
  exact ⟨continuousOn_const,hc.continuousOn.comp (f := fun t => (t,e)) (by fun_prop)
    (fun x hx => (hm x hx).1),fun x hx => ⟨by norm_num,(hm x hx).2.le⟩⟩

theorem lower_bound (h : D.Slice M) (r : Regime e M) (hx : D.Hit e ν x) :
    5-x^2 ≤ 14*M*e := by
  have he := r.pos
  have hx' := h.first_late r hx
  let g := fun t : ℝ => t^2/e + 2*M*t
  have sub : Icc (-1 : ℝ) x ⊆ Icc (-3) 4 := Icc_subset_Icc (by norm_num) hx.1
  have H : ‖D.Y e ν x‖^2 ≤ ‖D.Y e ν (-1)‖^2 * Real.exp (g x - g (-1)) := by
    apply exp_compare (f := fun t => ‖D.Y e ν t‖^2) (by linarith)
    intro t ht
    obtain ⟨p,hp,H⟩ := (h.energy_full r ν).total he r.bound (sub ht) ht.1 le_rfl
    have d := hasDerivAt_id' t
    refine ⟨_,_,hp.mono sub,(((d.pow 2).div_const e).add (d.const_mul (2*M))).hasDerivWithinAt,?_⟩
    apply le_of_mul_le_mul_left _ he
    exact H.trans_eq (by norm_num; field_simp)
  have h₁ := H.trans (mul_le_mul_of_nonneg_right (h.first_piece r ν) (Real.exp_pos _).le)
  rw [hx.2.2.2.1,one_pow,← Real.exp_add,Real.one_le_exp_iff] at h₁
  unfold g at h₁
  field_simp at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right hx.1 (mul_pos r.bound he).le]

theorem smooth_lower (h : SmoothOne C) {tol : ℝ} (ht : 0 < tol) :
    Small fun e => ∀ x, (smoothPair C e).Hit e 1 x → Real.sqrt 5 - tol < x ∧ x ≤ 4 := by
  filter_upwards [slices h,small_regime (M := 2) (by norm_num),ScaleLimit.mul_small 28 ht]
    with e hs r he
  intro x hx
  refine ⟨?_,hx.1⟩
  have h₁ := hs.first_late r hx
  have h₂ := lower_bound hs r hx
  by_contra! hh
  have h₃ := mul_le_mul_of_nonneg_right (show tol ≤ Real.sqrt 5 - x by linarith)
    (show 0 ≤ Real.sqrt 5+x by linarith [Real.sqrt_nonneg 5])
  nlinarith only [h₃,h₂,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),he,
    mul_le_mul_of_nonneg_left (show 1 ≤ Real.sqrt 5+x by linarith [Real.sqrt_nonneg 5]) ht.le]

def Realization (T : ℂ → ℂ) (e K ξ : ℝ) :=
  let D := smoothPair (coefficient T) e
  D.Test e 1 K ξ ∧ Irreducible (D.field e 1) ∧
    ‖T (1/e)‖ = Real.exp (-0.5/e)*‖D.scaled e 1 4 1‖

theorem FlatTarget.realization (h : FlatTarget T) : ∃ K > 0, ∃ ξ > 0, Small fun e =>
    Realization T e K ξ := by
  have ht : TestSpec := physical_terminal_planes
  obtain ⟨K,hK,ξ,hξ,hh⟩ := ht (1+2*Real.exp 5) (by positivity)
  refine ⟨K,hK,ξ,hξ,?_⟩
  filter_upwards [hh,ScaleLimit.pos,h.exact,h.input_flat 1,ScaleLimit.mul_small (2*Real.pi)
    (by norm_num : (0:ℝ) < 5),ScaleLimit.mul_small 1 one_pos] with e hd he hx hf hπ he'
  have hp : 1/(e:ℂ) ∈ disk e := mem_closedBall_self zero_le_one
  have hq := hf _ hp
  rw [pow_one] at hq
  have hq' : ‖chooseInput T (1/e)‖ < 1 := by linarith
  have hs := real_slice e (q := chooseInput T (1/e)) (by linarith)
  unfold Realization
  rw [positive_model he]
  refine ⟨hd _ hs _ one_band,irreducible he hπ.le hq',?_⟩
  rw [← (hx _ hp).2,raw_real he hs,norm_mul,norm_exp]
  congr 2
  norm_num [div_ofReal_re]

theorem no_hit : ∃ C, SmoothOne C ∧ (Small fun e => let D := smoothPair C e
    Planes.Actual (D.field e 1) e (-3) 4 ∧ Irreducible (D.field e 1) ∧
    Enters (D.Y e 1) (-3) 1 ∧ Inside (D.Y e 1) 1 (-3) 4) := by
  refine ⟨_,zero_flat.smooth,?_⟩
  obtain ⟨K,_,ξ,_,h⟩ := zero_flat.realization
  filter_upwards [h] with e he
  obtain ⟨⟨ha,_,hh,_,_,hhit,hinside,hr⟩,hi,hz⟩ := he
  refine ⟨ha,hi,hh,hinside.mpr (lt_of_not_ge fun hn => ?_)⟩
  obtain ⟨x,hx⟩ := hhit.mpr hn
  have hp := norm_pos_iff.mpr (hr _ hx).2.2.1
  rw [norm_zero] at hz
  exact (mul_pos (Real.exp_pos _) hp).ne hz

def Law (T : ℂ → ℂ) (b : ℝ) := FlatTarget T ∧
  (Small fun e => Real.exp (-5.5/e) < ‖T (1/e)‖) ∧
  Tendsto (fun e : ℝ => 5-2*e*Real.log ‖T (1/e)‖) (𝓝[>] 0) (𝓝 (b^2))

theorem Realization.hit (h : Realization T e K ξ) (he : 0 < e)
    (hh : Real.exp (-5.5/e) < ‖T (1/e)‖) :
    let D := smoothPair (coefficient T) e
    (∃ x, D.Hit e 1 x) ∧ ∀ x, D.Hit e 1 x →
      |x^2-(5-2*e*Real.log ‖T (1/e)‖)| ≤ K*e^2 := by
  let D := smoothPair (coefficient T) e
  obtain ⟨⟨_,_,_,_,_,h₁,_,h₂⟩,_,h₃⟩ := h
  constructor
  · apply h₁.mpr
    have h₄ : ‖T (1/e)‖ = Real.exp (-5.5/e)*‖D.Y e 1 4 1‖ := by
      rw [h₃,scaled_norm _ he,← mul_assoc,← Real.exp_add]
      congr 2
      ring
    rw [h₄] at hh
    have hb := (lt_mul_iff_one_lt_right (Real.exp_pos _)).mp hh
    apply hb.le.trans
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [planes_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  intro x hx
  obtain ⟨_,_,hn,hp,_⟩ := h₂ x hx
  rw [h₃,Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hn),Real.log_exp]
  convert hp using 3
  field_simp
  ring

theorem Law.solution (h : Law T b) (hb : 0 ≤ b) :
    ∃ C, SmoothOne C ∧ ∃ x, Tendsto x (𝓝[>] (0:ℝ)) (𝓝 b) ∧
      (Small fun e => let D := smoothPair C e
        Planes.Actual (D.field e 1) e (-3) 4 ∧ Irreducible (D.field e 1) ∧ D.Hit e 1 (x e)) := by
  let D := fun e => smoothPair (coefficient T) e
  let x := fun e => Classical.epsilon (D e |>.Hit e 1)
  obtain ⟨K,hK,ξ,hξ,hr⟩ := h.1.realization
  have hi : Small fun e => D e |>.Hit e 1 (x e) := by
    filter_upwards [hr,ScaleLimit.pos,h.2.1] with e he hp hh
    exact Classical.epsilon_spec (he.hit hp hh).1
  refine ⟨_,h.1.smooth,x,?_,?_⟩
  · have h₀ : Tendsto (fun e => x e ^ 2 - (5-2*e*Real.log ‖T (1/e)‖)) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have ht := (ScaleLimit.id_zero.pow 2).const_mul K
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
      refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
      filter_upwards [hr,ScaleLimit.pos,h.2.1,hi] with e he hp hh hi'
      rw [Real.norm_eq_abs]
      exact (he.hit hp hh).2 _ hi'
    have ht := (h₀.add h.2.2).sqrt
    rw [zero_add,Real.sqrt_sq hb] at ht
    apply ht.congr'
    filter_upwards [hr,hi] with e he hi'
    have hp := (he.1.2.2.2.2.2.2.2 _ hi').1
    rw [sub_add_cancel,Real.sqrt_sq (by linarith only [hp] : 0 ≤ x e)]
  · filter_upwards [hr,hi] with e he hi'
    exact ⟨he.1.1,he.2.1,hi'⟩

end Oscillator.Prescribe
end ReturnLaws
