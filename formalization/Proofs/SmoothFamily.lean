module

public import Statement
public import Proofs.SmoothBounds
public import Proofs.GaussianCut
public import Proofs.AnalyticIVP

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Holomorphic input parameter and oscillatory coupling -/

namespace Oscillator.Prescribe
open Complex Gaussian
local notation "J" => Icc (-2:ℝ) 5
local notation "Jl" => Icc (-2:ℝ) 0
local notation "Jr" => Icc (0:ℝ) 5
variable {D : Oscillator} {e s x t y M A : ℝ} {p q : ℂ} {Y : ℝ → Planes}
variable {d : ℂ}

def model (p q : ℂ) : Oscillator :=
  ⟨fun _ => 1,fun z => 1 + q * exp (-I*p*z.re)⟩

def coeffPath (p q : ℂ) : Track :=
  1 + q • NormedSpace.exp ((-I*p) • trackId)

theorem exp_path (B : Track) (t : J) :
    (NormedSpace.exp B) t = exp (B t) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ t) (continuous_eval_const t) B

theorem coeffPath_apply (p q : ℂ) (t : J) : coeffPath p q t = 1 + q * exp (-I*p*t.val) := by
  simp only [coeffPath,ContinuousMap.add_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,
    exp_path,smul_eq_mul]
  rfl

theorem tracks_model (p q : ℂ) : tracks 1 (coeffPath p q) (model p q) := by
  intro s
  simp [model,coeffPath_apply]

def raw (p q : ℂ) := exp (-p * f 5) * evolve 1 (coeffPath p q) p p 5 1

theorem coeffPath_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {y : E}
    {P Q : E → ℂ} (hp : ContDiffAt ℂ ∞ P y) (hq : ContDiffAt ℂ ∞ Q y) :
    ContDiffAt ℂ ∞ (fun t => coeffPath (P t) (Q t)) y := by
  have hexp : ContDiffAt ℂ ∞ NormedSpace.exp ((-I*P y) • trackId) := by
    apply AnalyticAt.contDiffAt
    apply NormedSpace.analyticAt_exp_of_mem_ball
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  exact contDiffAt_const.add (hq.smul
    (hexp.comp y (((contDiffAt_const (c := -I)).mul hp).smul contDiffAt_const)))

theorem raw_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {y : E}
    {P Q : E → ℂ} (hp : ContDiffAt ℂ ∞ P y) (hq : ContDiffAt ℂ ∞ Q y) :
    ContDiffAt ℂ ∞ (fun t => raw (P t) (Q t)) y := by
  have he := evolve_smooth (contDiffAt_const (c := (1:Track))) (coeffPath_smooth hp hq) hp hp 5
  have h := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) 1).contDiff.contDiffAt.comp y he
  exact (hp.neg.mul contDiffAt_const).cexp.mul h

theorem raw_twist (he : 0 < e) (hp : p = 1/(e:ℂ)+d)
    (hs : ((model p q).twist d d 0).Slice M) :
    raw p q = weight e 5 * ((model p q).twist d d 0).shifted e 1 4 1 := by
  rw [raw,(tracks_model p q).twist_eq hs he hp (ν := 1) (by rw [ofReal_one,mul_one,hp]),
    pair_snd,← mul_assoc,← exp_add,weight]
  congr 2
  unfold gauge f
  rw [hp]
  push_cast
  ring

theorem raw_real (he : 0 < e) (hs : (model (1/e) q).Slice M) :
    raw (1/e) q = exp (-(1/2)/e) * (model (1/e) q).scaled e 1 4 1 := by
  have hi := (tracks_model (1/e) q).unique (hs.onLine he 1) (show (5:ℝ) ∈ J from five)
  rw [ofReal_one,mul_one,show (5:ℝ)-1 = 4 by norm_num] at hi
  rw [raw,hi,scaled,PiLp.smul_apply,smul_eq_mul,← mul_assoc,← exp_add]
  congr 2
  unfold z phase f
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem norm_real_arg (ht : t ∈ J) : ‖(t:ℂ)‖ ≤ 5 := by
  rw [norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [ht.1],ht.2⟩

theorem frequency_bound (hp : p = 1/(e:ℂ)+d) (hd : ‖d‖ ≤ 1) (ht : t ∈ J) :
    ‖exp (-I*p*t)‖ ≤ Real.exp 5 := by
  rw [norm_exp,Real.exp_le_exp,hp,mul_add,add_mul,add_re]
  have heq : (-I*(1/(e:ℂ))*t).re = 0 := by simp [mul_re]
  rw [heq,zero_add]
  apply (re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_neg,norm_I,one_mul]
  exact (mul_le_mul hd (norm_real_arg ht) (norm_nonneg _) one_pos.le).trans_eq (one_mul _)

theorem gauge_bound (hd : ‖d‖ ≤ 1) (ht : t ∈ J) : ‖gauge d d 0 t‖ ≤ 18 := by
  have h₁ := norm_real_arg ht
  rw [gauge,add_zero]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_div,norm_pow,norm_mul,norm_mul,norm_I,one_mul]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  nlinarith only [mul_le_mul hd (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (show (0:ℝ) ≤ 2 by norm_num))
    (by positivity) zero_le_one,mul_le_mul hd h₁ (norm_nonneg _) zero_le_one]

def sliceK := (1+2*Real.exp 5)*Real.exp 18

theorem sliceK_pos : 0 < sliceK := by unfold sliceK; positivity

theorem model_slice (hp : p = 1/(e:ℂ)+d) (hd : ‖d‖ ≤ 1) (hq : ‖q‖ ≤ 2) :
    (model p q).Slice (1+2*Real.exp 5) := by
  refine ⟨by simp [model,continuousOn_const],?_,?_⟩
  · simp only [model,ofReal_re]
    fun_prop
  intro t ht
  simp only [model,ofReal_re,norm_one]
  refine ⟨le_add_of_nonneg_right (by positivity),(norm_add_le _ _).trans ?_⟩
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl (mul_le_mul hq (frequency_bound hp hd ht) (norm_nonneg _) (by norm_num))

theorem twist_slice (hp : p = 1/(e:ℂ)+d) (hd : ‖d‖ ≤ 1) (hq : ‖q‖ ≤ 2) :
    ((model p q).twist d d 0).Slice sliceK := by
  have hs := model_slice hp hd hq
  refine ⟨hs.1.mul ?_,hs.2.1.mul ?_,?_⟩
  · unfold gauge; fun_prop
  · unfold gauge; fun_prop
  intro t ht
  have h₁ := gauge_bound hd ht
  have hu := (re_le_norm _).trans h₁
  have hl := (neg_le_abs _).trans ((abs_re_le_norm _).trans h₁)
  simp only [twist,norm_mul,norm_exp,neg_re]
  exact ⟨mul_le_mul (hs.2.2 t ht).1 (Real.exp_le_exp.mpr hu) (by positivity) (by positivity),
    mul_le_mul (hs.2.2 t ht).2 (Real.exp_le_exp.mpr hl) (by positivity) (by positivity)⟩

theorem real_slice (e : ℝ) (hq : ‖q‖ ≤ 2) :
    (model (1/e) q).Slice (1+2*Real.exp 5) :=
  model_slice (e := e) (d := 0) (by rw [add_zero]) (by simp) hq

end Oscillator.Prescribe
end ReturnLaws
