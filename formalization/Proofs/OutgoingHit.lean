module

public import Statement
public import Proofs.OutgoingOrbit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform time expansion and first outward hit on the frozen orbit -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
open Outgoing
variable {p : Site q d} {v w' : Vec n} {z : ℝ}
variable {a : Launch q n d} {u : Launch q n d × ℝ}

structure Size (R : Plant K D γ ρ) (r M : ℝ) : Prop extends R.Region r where
  large : 1 ≤ M
  bound : ∀ a ∈ pins K D, ∀ z : ℝ, |z| ≤ r →
    |a.2.1| ≤ M ∧ ‖R.mechanism.b (a,z)‖ ≤ M

theorem Region.size (h : R.Region r) : ∃ M, R.Size r M := by
  have hc := (pins_compact R.base h.side).prod (isCompact_Icc (a := -r) (b := r))
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (f := fun u => (u.1.2.1,R.mechanism.b u))
    (continuousOn_fst.snd.fst.prodMk (fun u hu =>
      (h.good _ hu.1 _ (abs_le.mpr hu.2)).valid.1.continuousAt.continuousWithinAt))
  refine ⟨max 1 M,h,le_max_left _ _,fun a ha z hz => ?_⟩
  have hh := (hM (a,z) ⟨ha,abs_le.mp hz⟩).trans (le_max_right 1 M)
  rwa [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hh

structure Hit (R : Plant K D γ ρ) (r M δ : ℝ) (i : Vec q) (x σ : ℝ) : Prop where
  size : R.Size r M
  pos : 0 < δ
  tiny : 2*δ < r
  index : i ∈ K
  join_mem : x ∈ Icc (D i).u (D i).v
  sign : |σ| = 1

namespace Hit
variable (h : R.Hit r M δ i x σ)
include h

theorem side : (D i).Admissible γ := h.size.side i h.index

theorem mem : axis D i x ∈ pins K D := axis_mem h.index h.side h.join_mem

theorem rate : 0 < (D i).lam x := h.side.lam_pos h.join_mem

theorem root : let a := axis D i x
    R.level r δ σ a ∈ Ioo (0:ℝ) r ∧ R.radialTest σ a (R.level r δ σ a) = δ :=
  level_spec (h.size.increasing h.mem h.sign) h.pos h.tiny

theorem level_small : R.level r δ σ (axis D i x) ≤ 2*δ := by
  have hm := h.size.increasing h.mem h.sign
  have ht := hm.slope (left_mem_Icc.mpr h.size.pos.le) (Ioo_subset_Icc_self h.root.1) h.root.1.1.le
  simpa only [hm.zero,h.root.2,sub_zero] using ht

theorem finish : Real.exp ((D i).lam x*(R.course r δ i x σ).2) = R.level r δ σ (axis D i x) := by
  have hl := h.rate
  change Real.exp ((D i).lam x*(Real.log _ * ((D i).lam x)⁻¹)) = _
  rw [mul_left_comm,mul_inv_cancel₀ hl.ne',mul_one,Real.exp_log h.root.1.1]

theorem negative : (R.course r δ i x σ).2 < 0 := by
  have hh := h.root.1.2.trans_le h.size.width
  rw [← h.finish,Real.exp_lt_one_iff] at hh
  exact neg_of_mul_neg_right hh h.rate.le

theorem before (hs : s ≤ (R.course r δ i x σ).2) :
    Real.exp ((D i).lam x*s) ∈ Ioc (0:ℝ) (R.level r δ σ (axis D i x)) :=
  ⟨Real.exp_pos _, (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs h.rate.le)).trans_eq h.finish⟩

theorem range (hs : s ≤ (R.course r δ i x σ).2) :
    Real.exp ((D i).lam x*s) ∈ Icc (0:ℝ) r :=
  ⟨(h.before hs).1.le,(h.before hs).2.trans h.root.1.2.le⟩

theorem regular (hs : s ≤ (R.course r δ i x σ).2) :
    R.Regular (axis D i x,σ * Real.exp ((D i).lam x*s)) :=
  h.size.along h.mem h.sign (h.range hs)

theorem velocity (hs : s ≤ (R.course r δ i x σ).2) :
    let P := D i
    HasDerivAt (R.lane i x σ) (P.F x P.w₀ (R.lane i x σ s) 0) s :=
  lane_deriv h.index h.side h.join_mem (h.regular hs)

theorem outward : Outward (R.lane i x σ) (R.course r δ i x σ).2 :=
  lane_outward h.sign h.side h.join_mem (h.regular le_rfl)

theorem growth (hs : s ≤ (R.course r δ i x σ).2) :
    ‖R.lane i x σ s‖ ≤ 2*Real.exp ((D i).lam x*s) := by
  rw [R.radial_motion h.sign,R.radialTest_eq h.sign,mul_comm]
  exact mul_le_mul_of_nonneg_right (h.regular hs).high.le (Real.exp_pos _).le

theorem quadratic (hs : s ≤ (R.course r δ i x σ).2) :
    let P := D i
    ‖R.lane i x σ s - (σ*Real.exp (P.lam x*s)) • P.r x‖ ≤ M*Real.exp (2*P.lam x*s) := by
  let l := (D i).lam x
  have hb := (h.size.bound _ h.mem (σ*Real.exp (l*s)) (by
    rw [abs_mul,h.sign,one_mul,abs_of_pos (Real.exp_pos _)]; exact (h.range hs).2)).2
  have he : (σ*Real.exp (l*s))^2 = Real.exp (2*l*s) := by
    rw [mul_pow,sq σ,sign_square h.sign,one_mul,sq,← Real.exp_add]; congr 1; ring
  change ‖R.beam (axis D i x,σ*Real.exp (l*s)) -
    (σ*Real.exp (l*s)) • (axis D i x).2.2‖ ≤ M*Real.exp (2*l*s)
  rw [beam_eq,add_sub_cancel_left,bend,norm_smul,he,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

theorem frozen : (D i).FrozenExit δ x σ (R.course r δ i x σ) := by
  refine ⟨fun _ hs => h.velocity hs,Asymptotics.isBigO_iff.mpr ⟨M,?_⟩,?_,?_⟩
  · filter_upwards [eventually_le_atBot (R.course r δ i x σ).2] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h.quadratic hs
  · change ‖R.lane i x σ (R.course r δ i x σ).2‖ = δ
    rw [R.radial_motion h.sign,h.finish,h.root.2]
  intro s hs
  change ‖R.lane i x σ s‖ < δ
  rw [R.radial_motion h.sign,← h.root.2]
  exact (h.size.increasing h.mem h.sign).mono (h.range hs.le)
    (Ioo_subset_Icc_self h.root.1)
    ((Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hs h.rate)).trans_eq h.finish)


omit h in
theorem log_close {y c : ℝ} (hy : 1/2 < y) (he : |y-1| ≤ c) :
    |Real.log y| ≤ 2*c := by
  have hp : 0 < y := by linarith
  have hh := (abs_nonneg _).trans he
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have hk : y⁻¹ ≤ 2*c + 1 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_right hy.le hh]
  exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos hp,(abs_le.mp he).2]⟩

theorem time_error :
    |(R.course r δ i x σ).2 - Real.log δ / (D i).lam x| ≤ (4*M^2)*δ := by
  let a := axis D i x
  let t := R.level r δ σ a
  let v := R.direction (a,σ*t)
  have ht : t ∈ Icc 0 r := Ioo_subset_Icc_self h.root.1
  have hn : |σ*t| = t := by rw [abs_mul,h.sign,one_mul,abs_of_nonneg ht.1]
  have hb := h.size.bound a h.mem (σ*t) (hn.trans_le ht.2)
  have hp : 1/2 < ‖v‖ := (h.size.along h.mem h.sign ht).low
  have he : |‖v‖-1| ≤ (2*δ)*M := by
    rw [← pin_unit h.mem]
    apply (abs_norm_sub_norm_le v a.2.2).trans
    rw [show v - a.2.2 = (σ*t) • R.mechanism.b (a,σ*t) by simp [v,direction],
      norm_smul,Real.norm_eq_abs,hn]
    exact mul_le_mul h.level_small hb.2 (norm_nonneg _) (by have := h.pos; positivity)
  have hl : t*‖v‖ = δ := (R.radialTest_eq h.sign a t).symm.trans h.root.2
  have hv := log_close hp he
  have hl' : Real.log δ = Real.log t + Real.log ‖v‖ :=
    (congrArg Real.log hl.symm).trans (Real.log_mul h.root.1.1.ne' (lt_trans (by norm_num) hp).ne')
  change |Real.log t * a.2.1 - Real.log δ / (D i).lam x| ≤ _
  rw [hl',div_eq_mul_inv,show ((D i).lam x)⁻¹ = a.2.1 by rfl,add_mul,sub_add_cancel_left,
    abs_neg,abs_mul]
  exact (mul_le_mul hv hb.1 (abs_nonneg _) (by have := h.pos; have := h.size.large; positivity)).trans_eq
    (by ring)

end Hit

end Plant
end Passage
end ReturnLaws
