module

public import Statement
public import Proofs.LateWidth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The frozen kernel and its strictly decreasing tail -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}
open Shot
variable {tol c₁ c₂ : ℝ}

def peak (G : Graph s) (S : Shot s) (e t : ℝ) := Real.exp (-G.I S t/e) / S.w e

def lowerWeight (S : Shot s) (c₁ : ℝ) :=
  c₁ / S.Jinf * Real.exp (-(2*Shot.β S.D*S.D.n))

def upperWeight (S : Shot s) (c₂ : ℝ) :=
  c₂ / S.J 0 * Real.exp (Shot.β S.D/2)

structure Weights (G : Graph s) (S : Shot s) (T C c₁ c₂ : ℝ) : Prop where
  action : G.Action S T C
  even : Even S.D.n
  pref : G.Prefactor S T
  pos : 0 < c₁
  bound : ∀ t ∈ Icc (0:ℝ) T, G.B S t ∈ Icc c₁ c₂

theorem weights (h : G.Action S T C) (hn : Even S.D.n) (hp : G.Prefactor S T) :
    ∃ c₁ c₂, G.Weights S T C c₁ c₂ := by
  have he := nonempty_Icc.mpr h.pos.le
  obtain ⟨x,hx,hl⟩ := isCompact_Icc.exists_isMinOn he hp.2.1
  obtain ⟨y,hy,hu⟩ := isCompact_Icc.exists_isMaxOn he hp.2.1
  exact ⟨_,_,h,hn,hp,hp.2.2.1 _ hx,fun _ ht => ⟨hl ht,hu ht⟩⟩

namespace Weights
variable (h : G.Weights S T C c₁ c₂)
include h

theorem stage : S.Stage := h.action.stage
theorem length : 0 < T := h.action.pos
theorem max_pos : 0 < c₂ :=
  h.pos.trans_le ((h.bound _ (left_mem_Icc.mpr h.length.le)).1.trans
    (h.bound _ (left_mem_Icc.mpr h.length.le)).2)
theorem lower_pos : 0 < lowerWeight S c₁ :=
  mul_pos (div_pos h.pos (h.stage.Jinf_pos h.even)) (Real.exp_pos _)
theorem upper_pos : 0 < upperWeight S c₂ :=
  mul_pos (div_pos h.max_pos (h.stage.J_pos 0)) (Real.exp_pos _)

omit h in
theorem peak_pos (G : Graph s) (S : Shot s) (he : 0 < e) (t : ℝ) : 0 < G.peak S e t :=
  div_pos (Real.exp_pos _) (S.w_pos he)

theorem kernel_pos (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) : 0 < G.kernel S e t :=
  mul_pos (div_pos (h.pref.2.2.1 _ ht) (mul_pos (S.w_pos he) (h.stage.J_pos _))) (Real.exp_pos _)

theorem continuous (he : 0 < e) : ContinuousOn (G.kernel S e) (Icc 0 T) := by
  have hj : Continuous (fun t => S.J (t/S.w e)) :=
    h.stage.J_cont.comp (continuous_id.div_const _)
  exact (h.pref.2.1.div (continuousOn_const.mul hj.continuousOn)
    (fun _ _ => (mul_pos (S.w_pos he) (h.stage.J_pos _)).ne')).mul
    ((h.action.continuous.neg.div_const e).rexp)

theorem kernel_int (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T) :
    IntervalIntegrable (G.kernel S e) volume t u :=
  ((h.continuous he).mono (uIcc_subset_Icc ht hu)).intervalIntegrable

theorem A_cont (he : 0 < e) : ContinuousOn (G.A S T e) (Icc 0 T) := by
  have hi : IntegrableOn (G.kernel S e) (uIcc 0 T) := by
    rw [uIcc_of_le h.length.le]
    exact (h.continuous he).integrableOn_Icc
  simpa only [uIcc_of_le h.length.le] using! intervalIntegral.continuousOn_primitive_interval_left hi

theorem A_diff (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T) :
    G.A S T e t - G.A S T e u = ∫ z in t..u, G.kernel S e z :=
  sub_eq_iff_eq_add.mpr (intervalIntegral.integral_add_adjacent_intervals
    (h.kernel_int he ht hu) (h.kernel_int he hu (right_mem_Icc.mpr h.length.le))).symm

theorem A_anti (he : 0 < e) : StrictAntiOn (G.A S T e) (Icc (0:ℝ) T) := by
  intro t ht u hu htu
  rw [← sub_pos,h.A_diff he ht hu]
  have hi := Icc_subset_Icc ht.1 hu.2
  exact intervalIntegral.integral_pos htu ((h.continuous he).mono hi)
    (fun _ hx => (h.kernel_pos he (hi (Ioc_subset_Icc_self hx))).le)
    ⟨_,left_mem_Icc.mpr htu.le,h.kernel_pos he ht⟩

omit h in
theorem A_end (G : Graph s) (S : Shot s) (T e : ℝ) : G.A S T e T = 0 :=
  intervalIntegral.integral_same

theorem A_pos (he : 0 < e) (ht : t ∈ Ico (0:ℝ) T) : 0 < G.A S T e t :=
  (A_end G S T e).symm.trans_lt
    (h.A_anti he (Ico_subset_Icc_self ht) (right_mem_Icc.mpr h.length.le) ht.2)

omit h in
theorem kernel_eq (G : Graph s) (S : Shot s) (e t u : ℝ) :
    G.kernel S e u = G.B S u / S.J (u/S.w e) *
      Real.exp (-(G.I S u-G.I S t)/e) * G.peak S e t := by
  rw [peak,mul_assoc,← mul_div_assoc,← Real.exp_add,
    show -(G.I S u-G.I S t)/e + -G.I S t/e = -G.I S u/e by ring,kernel]
  ring

theorem kernel_lower (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T)
    (hu' : u ≤ t + S.naturalWidth e t) :
    lowerWeight S c₁ * G.peak S e t ≤ G.kernel S e u := by
  rw [kernel_eq G S e t u,lowerWeight]
  have hn := div_le_div₀ (h.pref.2.2.1 _ hu).le (h.bound _ hu).1 (h.stage.J_pos _)
    (h.stage.J_lt h.even (u/S.w e)).le
  have he' : -(2*Shot.β S.D*S.D.n) ≤ -(G.I S u-G.I S t)/e :=
    (le_div_iff₀ he).mpr (by linarith [h.action.local_diff he ht hu hu'])
  exact mul_le_mul_of_nonneg_right (mul_le_mul hn (Real.exp_le_exp.mpr he')
    (Real.exp_pos _).le (div_pos (h.pref.2.2.1 _ hu) (h.stage.J_pos _)).le)
    (peak_pos G S he t).le

theorem kernel_upper (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T)
    (hle : t ≤ u) : G.kernel S e u ≤
      upperWeight S c₂ * G.peak S e t * Real.exp (-Action.decay S * ((u-t)/S.naturalWidth e t)) := by
  rw [kernel_eq G S e t u,upperWeight,mul_right_comm _ (G.peak S e t),
    mul_assoc (c₂ / S.J 0),← Real.exp_add]
  have hn := div_le_div₀ h.max_pos.le (h.bound _ hu).2 (h.stage.J_pos _)
    (h.stage.J_mono.monotone (div_nonneg hu.1 (S.w_pos he).le))
  have he' : -(G.I S u-G.I S t)/e ≤
      Shot.β S.D/2 + -Action.decay S * ((u-t)/S.naturalWidth e t) := by
    rw [neg_div,neg_mul]
    linarith [h.action.linear_lower he ht hu hle]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hn (Real.exp_le_exp.mpr he')
    (Real.exp_pos _).le (div_pos h.max_pos (h.stage.J_pos _)).le) (peak_pos G S he t).le

end Weights
end Graph
end ReturnLaws
