module

public import Statement
public import Proofs.SmoothInverse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Joint smoothness and the full one-sided jet of the chosen perturbation -/

namespace Oscillator.Prescribe
open Complex Gaussian
local notation "J" => Icc (-2:ℝ) 5
local notation "Jl" => Icc (-2:ℝ) 0
local notation "Jr" => Icc (0:ℝ) 5
variable {D : Oscillator} {e s x t y M A : ℝ} {p q : ℂ} {Y : ℝ → Planes}
open Metric
variable {T : ℂ → ℂ}
variable {z w : ℂ}

theorem reciprocal (he : 0 < e) (he' : e ≤ 1) (hz : ‖z-e‖ ≤ e^2/4) :
    z ≠ 0 ∧ 1/z ∈ ball (1/(e:ℂ)) 1 ∧ ‖1/z‖ ≤ 2/e := by
  have hn := norm_le_norm_sub_add (e:ℂ) z
  rw [norm_sub_rev,norm_real,Real.norm_eq_abs,abs_of_pos he] at hn
  have hl : e/2 ≤ ‖z‖ := by nlinarith
  have hp : 0 < ‖z‖ := by linarith
  have h₀ := norm_pos_iff.mp hp
  refine ⟨h₀,?_,?_⟩
  · rw [mem_ball_iff_norm,show 1/z - 1/(e:ℂ) = ((e:ℂ)-z)/(z*e) by
      have := ofReal_ne_zero.mpr he.ne'; field_simp,norm_div,norm_sub_rev,norm_mul,norm_real,
      Real.norm_eq_abs,abs_of_pos he,div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [norm_div,norm_one,div_le_div_iff₀ hp he]
    linarith

theorem disk_exp (he : 0 < e) (he' : e ≤ 1) (hp : p ∈ disk e) (hb : ‖p‖ ≤ 2/e)
    (hs : s ∈ Ioo (-6:ℝ) 6) (hw : ‖w-s‖ ≤ e^2/4) : ‖exp (-I*p*w)‖ ≤ Real.exp 7 := by
  have hd : ‖p-1/(e:ℂ)‖ ≤ 1 := mem_closedBall_iff_norm.mp hp
  have h₀ : ‖(s:ℂ)‖ ≤ 6 := by rw [norm_real,Real.norm_eq_abs]; exact abs_le.mpr ⟨hs.1.le,hs.2.le⟩
  have ht := mul_le_mul hb hw (norm_nonneg _) (by positivity)
  have ht' : 2/e*(e^2/4) ≤ 1 := by field_simp; linarith
  rw [norm_exp,Real.exp_le_exp,show -I*p*w =
    -I*(1/(e:ℂ))*s + -I*((p-1/(e:ℂ))*s + p*(w-s)) by ring,add_re,
    show (-I*(1/(e:ℂ))*s).re = 0 by simp [mul_re],zero_add]
  apply (re_le_norm _).trans
  rw [norm_mul,norm_neg,norm_I,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  linarith only [ht.trans ht',mul_le_mul hd h₀ (norm_nonneg _) zero_le_one]

def complexAdd (T : ℂ → ℂ) (u : ℂ × ℂ) :=
  chooseInput T (1/u.2) * exp (-I*(1/u.2)*u.1)

def perturb (T : ℂ → ℂ) (u : ℝ × ℝ) :=
  if 0 < u.2 then complexAdd T (Extension.into u) else 0

def coefficient (T : ℂ → ℂ) (s e : ℝ) := 1 + perturb T (s,e)

theorem positive_model (he : 0 < e) (T : ℂ → ℂ) :
    smoothPair (coefficient T) e = model (1/e) (chooseInput T (1/e)) := by
  simp [smoothPair,coefficient,perturb,he,complexAdd,Extension.into_apply,model]

theorem FlatTarget.extends (h : FlatTarget T) (n : ℕ) :
    Small fun e => ∀ x ∈ Ioo (-6:ℝ) 6,
      Extension.Local Extension.into (x,e) (e^2/4) (e^n) (perturb T) := by
  filter_upwards [root_regime,h.input_smooth,h.input_flat (n+1),ScaleLimit.mul_small (Real.exp 7)
    one_pos] with e r hd hf hs
  intro x hx
  have he := r.pos
  have h₁ := r.le_root.trans r.small
  refine ⟨complexAdd T,?_,?_⟩
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (lt_mem_nhds he) (x := (x,e))] with y hy
    change 0 < y.2 at hy
    simp only [perturb,ite_eq_left_iff,Function.comp_apply]
    simp [hy]
  intro u hu
  rw [mem_closedBall_iff_norm,Extension.into_apply,Prod.norm_def,max_le_iff] at hu
  obtain ⟨hn,hp,hb⟩ := reciprocal he h₁ (z := u.2) hu.2
  constructor
  · have hc : ContDiffAt ℂ ∞ (fun x : ℂ × ℂ => 1/x.2) u := by fun_prop
    exact ((hd _ hp).comp u hc).mul (((contDiffAt_const (c := -I)).mul hc).mul
      contDiffAt_fst).cexp
  have hp' := ball_subset_closedBall hp
  unfold complexAdd
  rw [norm_mul]
  apply (mul_le_mul (hf _ hp') (disk_exp he h₁ hp' hb hx hu.1)
    (norm_nonneg _) (by positivity)).trans
  rw [pow_succ,mul_assoc,mul_comm e (Real.exp 7)]
  exact mul_le_of_le_one_right (by positivity) hs.le

theorem FlatTarget.smooth (h : FlatTarget T) : SmoothOne (coefficient T) := by
  let S := Ioo (-6:ℝ) 6
  have h₀ (x e : ℝ) (he : e ≤ 0) : perturb T (x,e) = 0 := by simp [perturb,not_lt.mpr he]
  obtain ⟨U,ho,hu,hs⟩ := Extension.local_flat (S := S) isOpen_Ioo
    (fun x _ e => h₀ x e) h.extends
  have hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => coefficient T p.1 p.2) U :=
    contDiffOn_const.add hs
  have hsub : J ×ˢ {(0:ℝ)} ⊆ U := by
    apply Subset.trans _ hu
    exact prod_mono_left (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  refine ⟨⟨U,ho,hsub,hh⟩,?_⟩
  intro x hx
  have hf : ContDiffAt ℝ ∞ (coefficient T x) 0 :=
    (hh.contDiffAt (ho.mem_nhds (hsub (show (x,(0:ℝ)) ∈ J ×ˢ {0} from ⟨hx,rfl⟩)))).comp
      (f := fun e : ℝ => (x,e)) 0 (by fun_prop)
  have hz (e) (he : e ≤ 0) : coefficient T x e = 1 := by rw [coefficient,h₀ _ _ he,add_zero]
  exact ⟨hz _ le_rfl,fun _ hj => Extension.constant_jet hf hz hj⟩

end Oscillator.Prescribe
end ReturnLaws
