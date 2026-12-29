module

public import Statement
public import Proofs.OutgoingKernel
public import Proofs.PerronDerivative
public import Proofs.StableBox

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Differentiation and resolvent identity for the compactified past -/

set_option synthInstance.maxHeartbeats 180000
namespace Outgoing
open Perron Metric
variable {n : ℕ} {A B : Op n} {t u v s C d : ℝ} {z : unitInterval}

theorem green_tail (h : Below B 0) (g : Path n) (z : unitInterval) (ht : 0 ≤ t) :
    green B g (z * fade t) = semi B (-t) (∫ s in Ioi t, source B g z s) := by
  rw [green_apply h,value,integral_Ici_eq_integral_Ioi,
    ← (semi B (-t)).integral_comp_comm
      ((source_int h g z).mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))),
    ← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi t).indicator (fun s => semi B (-t) (source B g z s))) t]
  congr 1
  funext s
  simp only [indicator,mem_Ioi,lt_add_iff_pos_left]
  split_ifs with hs
  · unfold source
    rw [← mul_apply_eq_comp,← semi_add,show -t+(s+t)=s by ring,add_comm s t,
      fade_add ht hs.le,mul_assoc]
  rfl

theorem green_evolves (h : Below B 0) (g : Path n) (z : unitInterval) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => green B g (z * fade s))
      (-(B (green B g (z*fade t)) + g (z*fade t))) (Ici 0) t := by
  have hs := ((semi_deriv B (-t)).scomp _ (hasDerivAt_id' t).neg)
  have hq := hs.hasDerivWithinAt.clm_apply (ic_tail (source_cont B g z).continuousOn
    ((source_int h g z).mono_set Ioi_subset_Ici_self) ht)
  have hd := hq.congr (f₁ := fun s => green B g (z * fade s))
    (fun _ hu => green_tail h g z hu) (green_tail h g z ht)
  apply hd.congr_deriv
  rw [green_tail h g z ht]
  simp only [Function.comp_def,neg_one_smul,neg_apply,source,map_neg,mul_apply_eq_comp]
  rw [show semi B (-t) (semi B t (g (z * fade t))) = g (z * fade t) by
    rw [← mul_apply_eq_comp,← semi_add,neg_add_cancel,semi_zero,one_apply_eq_self]]
  abel

theorem green_deriv (h : Below B 0) (g : Path n) (z : unitInterval) :
    HasDerivWithinAt (fun s => green B g (z * fade s))
      (-(B (green B g z) + g z)) (Ici 0) 0 := by
  simpa only [fade_zero,mul_one] using green_evolves h g z le_rfl

theorem green_of_bounded (h : Below B 0) (x g : Path n)
    (hd : ∀ z : unitInterval, ∀ t ≥ 0, HasDerivWithinAt (fun s => x (z * fade s))
      (-(B (x (z*fade t)) + g (z*fade t))) (Ici 0) t) :
    x = green B g := by
  ext1 z
  obtain ⟨M,hM,d,hd',hb⟩ := stable_decay h
  have hl : Tendsto (source B x z) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun s hs => source_bound x z (hb s hs))
    simpa only [Function.comp_def,neg_mul,mul_zero] using!
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hd')).const_mul (M*‖x‖)
  have he (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
      HasDerivAt (source B x z) (-(source B g z s)) s := by
    have h₁ : HasDerivAt (semi B) (semi B s * B) s := hasDerivAt_exp_smul_const B s
    have h₂ := (hd z s (le_of_lt hs)).hasDerivAt (Ici_mem_nhds hs)
    apply (h₁.clm_apply h₂).congr_deriv
    simp only [mul_apply_eq_comp,map_neg,map_add,source]
    abel
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto
    (source_cont B x z).continuousWithinAt he
    ((source_int h g z).mono_set Ioi_subset_Ici_self).neg hl
  rw [green_apply h,value,integral_Ici_eq_integral_Ioi]
  rw [integral_neg,zero_sub,neg_inj] at hh
  simpa only [show source B x z 0 = x z by simp [source]] using hh.symm

def pointMap (n : ℕ) : Op n →L[ℝ] (Path n →L[ℝ] Path n) :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Op n) (F' := Path n →L[ℝ] Path n)
    ({ toFun := fun A => ContinuousLinearMap.compLeftContinuous ℝ unitInterval A
       map_add' := by intro A B; ext g z; rfl
       map_smul' := by intro c A; ext g z; rfl } : Op n →ₗ[ℝ] (Path n →L[ℝ] Path n))

@[simp] theorem pointMap_apply (A : Op n) (g : Path n) (z : unitInterval) :
    pointMap n A g z = A (g z) := rfl

theorem resolvent (ha : Below A 0) (hb : Below B 0) :
    (1 - green A * pointMap n (B-A)) * green B = green A := by
  apply ContinuousLinearMap.ext
  intro g
  have he : green B g = green A (g + pointMap n (B-A) (green B g)) := by
    apply green_of_bounded ha
    intro z t ht
    apply (green_evolves hb g z ht).congr_deriv
    simp only [ContinuousMap.add_apply,pointMap_apply,sub_apply]
    abel
  rw [map_add] at he
  change green B g - green A (pointMap n (B-A) (green B g)) = green A g
  exact sub_eq_of_eq_add he

scoped instance pathComplete (n : ℕ) : CompleteSpace (Path n) :=
  (ContinuousMap.isometryEquivBoundedOfCompact unitInterval (Vec n)).symm.completeSpace_iff.mp
    (by infer_instance)


theorem smooth_resolvent {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : E → (F →L[ℝ] F)}
    (L : E →L[ℝ] (F →L[ℝ] F)) (a : E)
    (h : ∀ᶠ b in 𝓝 a, (1 - G a * L (b-a)) * G b = G a) :
    ContDiffAt ℝ ∞ G a := by
  let T := fun b : E => G a * L (b-a)
  have hd : ContDiff ℝ ∞ T := (contDiff_const (c := G a)).clm_comp
    (L.contDiff.comp (contDiff_id.sub (contDiff_const (c := a))))
  have hz : T a = 0 := by simp [T]
  have hp : ‖T a‖ < 1/2 := by rw [hz,norm_zero]; norm_num
  have hh := (HalfMap.invertible (T a) hp.le).contDiffAt_map_inverse (n := ∞)
  have hi := hh.comp a (f := fun b => 1-T b)
    ((contDiffAt_const (c := (1:F →L[ℝ] F))).sub hd.contDiffAt)
  apply (hi.clm_comp (contDiffAt_const (c := G a))).congr_of_eventuallyEq
  filter_upwards [h,hd.continuous.continuousAt.norm.eventually (gt_mem_nhds hp)] with b hb ht
  apply ContinuousLinearMap.ext
  intro g
  symm
  apply (HalfMap.invertible (T b) (le_of_lt ht)).inverse_apply_eq.mpr
  exact DFunLike.congr_fun hb.symm g

theorem green_cd (ha : Below A 0) : ContDiffAt ℝ ∞ green A :=
  smooth_resolvent (F := Path n) (E := Op n) (G := green) (pointMap n) A
    (ha.near.mono fun _ hb => resolvent ha hb)

end Outgoing
end ReturnLaws
