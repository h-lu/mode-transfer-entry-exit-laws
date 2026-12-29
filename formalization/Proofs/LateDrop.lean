module

public import Statement
public import Proofs.LateTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact logarithmic differences of the shooting heights -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
variable {s : ℕ} {S : Shot s} {t u T e d a b x C K L r tol η : ℝ}
    {ω₀ : ℝ → ℝ}

def logDrop (S : Shot s) (T e t : ℝ) :=
  Real.log (S.target e t) - Real.log (S.target e T)

def sensitivity (S : Shot s) (T e t : ℝ) :=
  -derivWithin (fun u => Real.log (S.target e u)) (Icc 0 T) t

structure Shooting (S : Shot s) (T e : ℝ) : Prop where
  pos : 0 < e
  length : 0 < T
  thresholds : ∃ ω₀, S.Thresholds T ω₀ e

namespace Shooting
variable (h : S.Shooting T e)
include h

theorem smooth : ContDiffOn ℝ ∞ (S.target e) (Icc 0 T) :=
  h.thresholds.choose_spec.1
theorem anti : StrictAntiOn (S.target e) (Icc 0 T) :=
  h.thresholds.choose_spec.2.1
theorem target_pos (ht : t ∈ Icc (0:ℝ) T) : 0 < S.target e t :=
  (pow_pos h.pos 2).trans_le (h.thresholds.choose_spec.2.2 _ ht).1.1
theorem final_pos : 0 < S.target e T := h.target_pos (right_mem_Icc.mpr h.length.le)
theorem hit (ht : t ∈ Icc (0:ℝ) T) : S.Hit e (S.target e t) t :=
  (h.thresholds.choose_spec.2.2 _ ht).2.2.1
theorem delta_anti : StrictAntiOn (S.delta T e) (Icc 0 T) :=
  fun _ ht _ hu htu => sub_lt_sub_right (div_lt_div_of_pos_right
    (h.anti ht hu htu) h.final_pos) _
theorem delta_end : S.delta T e T = 0 := by rw [delta,excess,div_self h.final_pos.ne',sub_self]
theorem delta_pos (ht : t ∈ Ico (0:ℝ) T) : 0 < S.delta T e t :=
  h.delta_end.symm.trans_lt (h.delta_anti (Ico_subset_Icc_self ht)
    (right_mem_Icc.mpr h.length.le) ht.2)

omit h in
theorem one_delta (S : Shot s) (T e t : ℝ) : 1 + S.delta T e t = S.target e t / S.target e T := by
  rw [delta,excess,add_sub_cancel]

theorem log_eq (ht : t ∈ Icc (0:ℝ) T) :
    Real.log (1+S.delta T e t) = S.logDrop T e t := by
  rw [one_delta S T e,Real.log_div (h.target_pos ht).ne' h.final_pos.ne',logDrop]

theorem log_cont : ContinuousOn (S.logDrop T e) (Icc 0 T) :=
  (h.smooth.continuousOn.log (fun _ ht => (h.target_pos ht).ne')).sub continuousOn_const

omit h in
theorem log_zero (S : Shot s) (T e : ℝ) : S.logDrop T e T = 0 := by rw [logDrop,sub_self]

theorem log_derivative (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (S.logDrop T e) (-S.sensitivity T e t) t := by
  have hi := Icc_mem_nhds ht.1 ht.2
  have hh := ((h.smooth.contDiffAt hi).differentiableAt (by simp)).log
    (h.target_pos (Ioo_subset_Icc_self ht)).ne'
  rw [sensitivity,neg_neg,derivWithin_of_mem_nhds hi]
  exact hh.hasDerivAt.sub_const _

theorem covers (hd : d ∈ Icc (S.target e T) (S.target e 0)) :
    ∃ t ∈ Icc 0 T, S.target e t = d :=
  intermediate_value_Icc' h.length.le h.smooth.continuousOn hd

end Shooting
end Shot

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

def scaledSlope (G : Graph s) (S : Shot s) (T e t : ℝ) :=
  S.sensitivity T e t * S.w e * S.J (t/S.w e) * Real.exp (G.I S t/e)

theorem scaled_identity (G : Graph s) (S : Shot s) (T : ℝ) (he : 0 < e)
    (hj : 0 < S.J (t/S.w e)) :
    G.scaledSlope S T e t * G.kernel S e t = S.sensitivity T e t * G.B S t := by
  have hw := S.w_pos he
  rw [scaledSlope,kernel,neg_div,Real.exp_neg]
  field_simp

namespace Weights
variable (h : G.Weights S T C c₁ c₂)
include h

theorem A_deriv (he : 0 < e) (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (G.A S T e) (-G.kernel S e t) t := by
  have hc := h.continuous he
  exact intervalIntegral.integral_hasDerivAt_left
    (h.kernel_int he (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr h.length.le))
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) t ht)
    (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))

theorem relative (he : 0 < e) (ht : t ∈ Icc (0:ℝ) T) (hη : 0 ≤ η)
    (hv : |G.scaledSlope S T e t - G.B S t| ≤ η*c₁) :
    |S.sensitivity T e t - G.kernel S e t| ≤ η*G.kernel S e t := by
  have hb := h.pref.2.2.1 _ ht
  have hk := h.kernel_pos he ht
  apply le_of_mul_le_mul_right _ hb
  have heq : (S.sensitivity T e t - G.kernel S e t)*G.B S t =
      (G.scaledSlope S T e t - G.B S t)*G.kernel S e t := by
    rw [sub_mul,sub_mul,scaled_identity G S T he (h.stage.J_pos _)]; ring
  rw [← abs_of_pos hb,← abs_mul,heq,abs_mul,abs_of_pos hk,abs_of_pos hb,mul_right_comm η]
  exact mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_left (h.bound _ ht).1 hη)) hk.le

theorem compare (hs : S.Shooting T e) (hη : 0 ≤ η)
    (hv : ∀ t ∈ Icc (0:ℝ) T, |G.scaledSlope S T e t - G.B S t| ≤ η*c₁)
    (ht : t ∈ Icc (0:ℝ) T) : |S.logDrop T e t - G.A S T e t| ≤ η*G.A S T e t := by
  have ha := h.A_cont hs.pos
  let f := fun k u => S.logDrop T e u - k * G.A S T e u
  have hc (k) : ContinuousOn (f k) (Icc 0 T) := hs.log_cont.sub (continuousOn_const.mul ha)
  have hd (k u) (hu : u ∈ Ioo (0:ℝ) T) :
      HasDerivAt (f k) (-S.sensitivity T e u - k * -G.kernel S e u) u :=
    (hs.log_derivative hu).sub ((h.A_deriv hs.pos hu).const_mul k)
  have hp (u) (hu : u ∈ interior (Icc (0:ℝ) T)) :=
    abs_le.mp (h.relative hs.pos (interior_subset hu) hη (hv u (interior_subset hu)))
  have hu := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (hc (1+η))
    (f' := fun u => -S.sensitivity T e u - (1+η) * -G.kernel S e u)
    (fun _ hx => (hd _ _ (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun u hx => by linarith [(hp u hx).2])
  have hl := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (hc (1-η))
    (f' := fun u => -S.sensitivity T e u - (1-η) * -G.kernel S e u)
    (fun _ hx => (hd _ _ (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun u hx => by linarith [(hp u hx).1])
  have h₁ := hu ht (right_mem_Icc.mpr h.length.le) ht.2
  have h₂ := hl ht (right_mem_Icc.mpr h.length.le) ht.2
  simp only [f,Shooting.log_zero,A_end,mul_zero,sub_zero] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Weights
end Graph
end ReturnLaws
