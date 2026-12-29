module

public import Statement
public import Proofs.FrequencyExpansion
public import Proofs.PlaneHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform scale before interference -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
variable {C K ξ c : ℝ} {R : ℝ → Set ℝ}

def α (D : Oscillator) (ν : ℝ) := (Gaussian.N:ℂ) * D.C (I*ν)
def β (D : Oscillator) (ν : ℝ) := D.C (-2) / z ν (-3)

theorem z₀_ne (ν : ℝ) : z ν (-3) ≠ 0 := by
  intro h
  have he := z_re ν (-3)
  rw [h,zero_re] at he
  norm_num at he

theorem α_cont (h : D.HolomorphicOnZone) : ContinuousOn D.α band := by
  obtain ⟨U,_,hu,_,hc⟩ := h
  exact continuousOn_const.mul
    (hc.continuousOn.comp (f := fun ν : ℝ => I*ν) (by fun_prop) (fun _ hv => hu (zone_saddle hv)))

theorem β_cont (D : Oscillator) : Continuous D.β :=
  continuous_const.div (show Continuous fun ν : ℝ => z ν (-3) by unfold z; fun_prop) z₀_ne

theorem Analytic.α_ne (h : D.Analytic) (hv : ν ∈ band) : D.α ν ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr Gaussian.N_pos.ne') (h.2.1 _ hv)

theorem Analytic.β_ne (h : D.Analytic) (ν : ℝ) : D.β ν ≠ 0 :=
  div_ne_zero h.1 (z₀_ne _)

theorem P₁_eq (D : Oscillator) (he : 0 < e) (ν : ℝ) :
    D.P₁ e ν = D.α ν * Real.sqrt e := by
  unfold P₁ α Gaussian.N
  rw [Real.sqrt_mul' _ he.le,ofReal_mul]
  ring

theorem P₂_eq (D : Oscillator) (e ν : ℝ) :
    D.P₂ e ν = D.β ν * (e * incident e ν) := by
  unfold P₂ β incident atten
  ring

theorem incident_norm (e ν : ℝ) :
    ‖incident e ν‖ = Real.exp ((ν^2-4)/2/e) := by
  rw [incident,atten_norm,z_re,z_im]
  congr 1
  ring

theorem sizes (D : Oscillator) (he : 0 < e) (ν : ℝ) :
    ‖D.P₁ e ν‖ = ‖D.α ν‖ * Real.sqrt e ∧
    ‖D.P₂ e ν‖ = ‖D.β ν‖ * (e*‖incident e ν‖) := by
  rw [P₁_eq D he,P₂_eq,norm_mul,norm_mul,norm_mul,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨rfl,rfl⟩

def Samples (D : Oscillator) (c K : ℝ) :=
  ∀ ν ∈ band, ‖D.α ν‖ ∈ Icc c K ∧ ‖D.β ν‖ ∈ Icc c K

theorem Analytic.samples (h : D.Analytic) : ∃ c > 0, ∃ K > 0, D.Samples c K := by
  have h₁ := (α_cont h.holomorphic).norm
  have h₂ := D.β_cont.norm.continuousOn (s := band)
  have hc : IsCompact band := isCompact_Icc
  have hn : band.Nonempty := nonempty_Icc.mpr (by norm_num)
  obtain ⟨a,ha,ha'⟩ := hc.exists_isMinOn hn (h₁.inf h₂)
  obtain ⟨b,hb,hb'⟩ := hc.exists_isMaxOn hn (h₁.sup h₂)
  refine ⟨min ‖D.α a‖ ‖D.β a‖,lt_min (norm_pos_iff.mpr (h.α_ne ha))
    (norm_pos_iff.mpr (h.β_ne _)),max ‖D.α b‖ ‖D.β b‖,
    (norm_pos_iff.mpr (h.α_ne hb)).trans_le (le_max_left _ _),?_⟩
  intro ν hv
  exact ⟨⟨(ha' hv).trans (min_le_left _ _),(le_max_left _ _).trans (hb' hv)⟩,
    ⟨(ha' hv).trans (min_le_right _ _),(le_max_right _ _).trans (hb' hv)⟩⟩

theorem Samples.scale (h : D.Samples c K) (he : 0 < e) (hv : ν ∈ band) :
    D.N₀ e ν ∈ Icc (c * rawScale e ν) (K * rawScale e ν) := by
  obtain ⟨h₁,h₂⟩ := h _ hv
  unfold N₀ rawScale
  rw [(D.sizes he ν).1,(D.sizes he ν).2,mul_add,mul_add]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right h₁.1 (by positivity))
    (mul_le_mul_of_nonneg_right h₂.1 (by positivity)),
    add_le_add (mul_le_mul_of_nonneg_right h₁.2 (by positivity))
    (mul_le_mul_of_nonneg_right h₂.2 (by positivity))⟩

theorem Test.mono (h : D.Test e ν C ξ) (hC : C ≤ K) : D.Test e ν K ξ := by
  obtain ⟨ha,ho,he,hi,⟨Z,hz,hu,hb⟩,hh,hf,hx⟩ := h
  refine ⟨ha,ho,he,hi,⟨Z,hz,hu,?_⟩,hh,hf,?_⟩
  · intro x ht
    exact ⟨(hb x ht).1.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le),(hb x ht).2⟩
  intro x ht
  obtain ⟨hl,hd,hv,hs,ht'⟩ := hx x ht
  exact ⟨hl,hd,hv,hs.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)),ht'⟩

theorem Absolute.two (h : D.Absolute e ν K) (hs : c*rawScale e ν ≤ D.N₀ e ν)
    (hc : 0 < c) (hK : 0 < K) (hC : K/c ≤ C) (r : RootRegime e) : D.TwoTerms e ν C := by
  have he := r.pos
  have hg := r.log_pos
  have hh := raw_pos he ν
  have h₁ := (div_le_iff₀ hc).mp hC
  have h₂ := (div_pos hK hc).le.trans hC
  have h₃ : K * rawScale e ν ≤ C * D.N₀ e ν := by
    exact (mul_le_mul_of_nonneg_right h₁ hh.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs h₂)
  refine ⟨(mul_pos hc hh).trans_le hs,?_⟩
  intro x hx
  exact ⟨(h _ hx).1.trans (by linarith only [mul_le_mul_of_nonneg_right h₃ he.le]),
    (h _ hx).2.trans (by linarith only [mul_le_mul_of_nonneg_right h₃ (mul_pos he hg).le])⟩

theorem Analytic.uniform (h : D.Analytic) : ∃ C > 0, ∃ ξ > 0, Small fun e =>
    ∀ ν ∈ band, D.Test e ν C ξ ∧ D.TwoTerms e ν C := by
  obtain ⟨M,hj⟩ := h.holomorphic.bound
  obtain ⟨c,hc,B,_,hs⟩ := h.samples
  obtain ⟨K,hK,hA⟩ := absolute_expansion hj.2.1
  have ht : TestSpec := physical_terminal_planes
  obtain ⟨C,hC,ξ,hξ,hh⟩ := ht M (one_pos.trans_le hj.2.1)
  refine ⟨max C (K/c),hC.trans_le (le_max_left _ _),ξ,hξ,?_⟩
  filter_upwards [root_regime,hA,hh] with e r ha ht'
  exact fun ν hv => ⟨(ht' D hj.slice ν hv).mono (le_max_left _ _),
    (ha D hj ν hv).two (hs.scale r.pos hv).1 hc hK (le_max_right _ _) r⟩

theorem ratio_le (D : Oscillator) {e ν : ℝ} (hn : 0 < D.N₀ e ν) : D.ratio e ν ≤ 1 := by
  rw [ratio,div_le_iff₀ hn,one_mul]
  exact norm_add_le _ _

theorem ratio_mul (D : Oscillator) {e ν : ℝ} (hn : 0 < D.N₀ e ν) :
    D.ratio e ν * D.N₀ e ν = ‖D.P e ν‖ := div_mul_cancel₀ _ hn.ne'

end Oscillator
end ReturnLaws
