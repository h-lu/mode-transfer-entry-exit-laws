module

public import Statement
public import Proofs.LateLevel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Right-hand power laws and their differentiated form -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}

namespace Power

variable {f g : ℝ → ℝ} {θ c : ℝ} {U : Plane → ℝ}

def arguments (b θ x : ℝ) := (x,(x-b)^θ)
def scaled (b θ : ℝ) (U : Plane → ℝ) (x : ℝ) := (x-b)^θ * U (arguments b θ x)
def first (b θ : ℝ) (U : Plane → ℝ) (x : ℝ) :=
  θ * U (arguments b θ x) +
    fderiv ℝ U (arguments b θ x) (x-b,θ*(x-b)^θ)

theorem at_base (b : ℝ) (ht : 0 < θ) : arguments b θ b = (b,0) := by
  rw [arguments,sub_self,Real.zero_rpow ht.ne']

theorem continuous (b : ℝ) (ht : 0 < θ) : Continuous (arguments b θ) := by
  unfold arguments
  exact continuous_id.prodMk ((Real.continuous_rpow_const ht.le).comp (continuous_id.sub
    continuous_const))

theorem tendsto (b : ℝ) (ht : 0 < θ) : Tendsto (arguments b θ) (𝓝 b) (𝓝 (b,0)) := by
  simpa only [at_base b ht] using (continuous b ht).tendsto b

theorem derivative (hx : b < x) (hu : DifferentiableAt ℝ U (arguments b θ x)) :
    HasDerivAt (scaled b θ U) ((x-b)^(θ-1)*first b θ U x) x := by
  have hp := ((hasDerivAt_id' x).sub_const b).rpow_const (p := θ)
    (Or.inl (sub_ne_zero.mpr hx.ne'))
  have hd := hu.hasFDerivAt.comp_hasDerivAt x (f := arguments b θ)
    ((hasDerivAt_id' x).prodMk hp)
  apply (hp.fun_mul hd).congr_deriv
  have he : (x-b)^(θ-1)*(x-b) = (x-b)^θ := by
    rw [Real.rpow_sub_one (sub_ne_zero.mpr hx.ne'),div_mul_cancel₀ _ (sub_ne_zero.mpr hx.ne')]
  have hq : (x-b)^(θ-1) • ((x-b),θ*(x-b)^θ) =
      (x-b)^θ • ((1:ℝ),1*θ*(x-b)^(θ-1)) := by
    ext <;> simp only [Prod.smul_mk,smul_eq_mul,mul_one]
    · exact he
    ring
  have hg := congrArg (fun z => fderiv ℝ U (arguments b θ x) z) hq
  simp only [map_smul,smul_eq_mul] at hg
  simp only [first,Function.comp_apply]
  rw [mul_add,hg]
  ring


theorem first_tendsto (hu : ContDiffAt ℝ 1 U (b,0)) (ht : 0 < θ) :
    Tendsto (first b θ U) (𝓝 b) (𝓝 (θ * U (b,0))) := by
  have hc := tendsto b ht
  have hd := ((hu.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp hc)
  have ha : Tendsto (fun x => (x-b,θ*(x-b)^θ)) (𝓝 b) (𝓝 ((0:ℝ),(0:ℝ))) := by
    have h₁ := hc.snd_nhds.const_mul θ
    simpa only [arguments,sub_self,mul_zero,id_eq] using (tendsto_id.sub_const b).prodMk_nhds h₁
  have hv := ((hu.continuousAt.tendsto.comp hc).const_mul θ).add (tendsto_apply hd ha)
  simpa only [first,Function.comp_def,Prod.mk_zero_zero,map_zero,add_zero] using! hv

theorem compare {ι : Type} {l : Filter ι} {u v : ι → ℝ}
    (hc : 0 < c) (hu : Tendsto u l (𝓝 c)) (hv : ∀ᶠ x in l, 0 < v x) :
    ∃ C > 0, ∀ᶠ x in l, Comparable C (v x * u x) (v x) := by
  let C := max (2/c) (2*c)
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hv,hu.eventually (Icc_mem_nhds (half_lt_self hc) (by linarith : c < 2*c))]
    with x hx h₀
  refine ⟨hx,?_,?_⟩
  · have h₂ : 1 ≤ C * u x := by
      apply le_trans _ (mul_le_mul_of_nonneg_left h₀.1 hC.le)
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (half_pos hc).le)
      exact le_of_eq (by field_simp)
    rw [mul_left_comm]
    exact le_mul_of_one_le_right hx.le h₂
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h₀.2.trans (le_max_right _ _)) hx.le

structure Profile (b θ : ℝ) (f : ℝ → ℝ) (U : Plane → ℝ) : Prop where
  exponent : 0 < θ
  smooth : ContDiffAt ℝ 1 U (b,0)
  pos : 0 < U (b,0)
  eq : f =ᶠ[𝓝[>] b] scaled b θ U

namespace Profile
variable (h : Profile b θ f U)
include h

theorem limit : Tendsto f (𝓝[>] b) (𝓝 0) := by
  have hc := tendsto b h.exponent
  have hv := hc.snd_nhds.mul (h.smooth.continuousAt.tendsto.comp hc)
  rw [zero_mul] at hv
  exact (hv.mono_left nhdsWithin_le_nhds).congr' h.eq.symm

theorem deriv_near : ∀ᶠ x in 𝓝[>] b,
    HasDerivAt f ((x-b)^(θ-1)*first b θ U x) x := by
  have h₁ : ∀ᶠ x in 𝓝[>] b, f =ᶠ[𝓝 x] scaled b θ U := by
    have he := eventually_nhdsWithin_iff.mp (show ∀ᶠ x in 𝓝[>] b,
      f x = scaled b θ U x from h.eq)
    filter_upwards [he.eventually_nhds.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with x hx hb
    filter_upwards [hx,isOpen_Ioi.mem_nhds hb] with t ht hm
    exact ht hm
  have h₂ := (tendsto b h.exponent).eventually (h.smooth.eventually (by simp))
  filter_upwards [self_mem_nhdsWithin,h₁,h₂.filter_mono nhdsWithin_le_nhds] with x hx he hd
  exact (derivative hx (hd.differentiableAt one_ne_zero)).congr_of_eventuallyEq he


theorem differentiable : ∀ᶠ x in 𝓝[>] b, DifferentiableAt ℝ f x :=
  h.deriv_near.mono fun _ hv => hv.differentiableAt

theorem bounds : ∃ C > 0, ∀ᶠ x in 𝓝[>] b,
    Comparable C (f x) ((x-b)^θ) ∧ Comparable C (deriv f x) ((x-b)^(θ-1)) := by
  have hp (α : ℝ) : ∀ᶠ x in 𝓝[>] b, 0 < (x-b)^α :=
    (show ∀ᶠ x in 𝓝[>] b, b < x from self_mem_nhdsWithin).mono
      fun _ hx => Real.rpow_pos_of_pos (sub_pos.mpr hx) _
  obtain ⟨A,hA,ha⟩ := compare h.pos
    ((h.smooth.continuousAt.tendsto.comp (tendsto b h.exponent)).mono_left nhdsWithin_le_nhds)
    (hp θ)
  obtain ⟨B,hB,hb⟩ := compare (mul_pos h.exponent h.pos)
    ((first_tendsto h.smooth h.exponent).mono_left nhdsWithin_le_nhds) (hp (θ-1))
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  filter_upwards [ha,hb,h.eq,h.deriv_near] with x h₁ h₂ he hd
  rw [hd.deriv,he]
  have aux {C K u v : ℝ} (hc : 0 < C) (hC : C ≤ K) (hm : Comparable C u v) :
      Comparable K u v := by
    have hu := pos_of_mul_pos_right (hm.1.trans_le hm.2.1) hc.le
    exact ⟨hm.1,hm.2.1.trans (mul_le_mul_of_nonneg_right hC hu.le),
      hm.2.2.trans (mul_le_mul_of_nonneg_right hC hm.1.le)⟩
  exact ⟨aux hA (le_max_left _ _) h₁,aux hB (le_max_right _ _) h₂⟩

end Profile
end Power
end Graph
end ReturnLaws

