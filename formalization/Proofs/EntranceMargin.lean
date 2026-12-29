module

public import Statement
public import Proofs.TerminalIndependent
public import Proofs.CarryMatching

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A common short section with an exponential margin for the frozen entrance tail -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

def Margin (P : Passage n d m) (l η : ℝ) :=
  ∀ t ∈ P.early l, (t-P.a)*(P.lam P.a - η) ≤ P.S t

theorem Base.margin_section (h : Base K D γ) (hx : Stop X r) (hη : 0 < η) :
    ∃ l > 0, ∀ i ∈ K, (D i).Short X l ∧ (D i).Margin l η := by
  rcases K.eq_empty_or_nonempty with he|⟨z,hz⟩
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨l,hl⟩ := h.short hx
  obtain ⟨u,hu,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (h.sites_compact.uniformContinuousOn_of_continuous h.lam_cont) η hη
  refine ⟨min l (u/2),lt_min (hl z hz).pos (half_pos hu),fun i hi => ?_⟩
  have hp := h.entry _ hi
  have hr := hl i hi
  have he := min_le_left l (u/2)
  have hs : (D i).early (min l (u/2)) ⊆ (D i).early l :=
    Icc_subset_Icc_right (add_le_add_right he _)
  have hh := add_le_add_right he (D i).a
  refine ⟨⟨lt_min hr.pos (half_pos hu),hh.trans_lt hr.section_lt,
    fun j => hh.trans_lt (hr.2.2.1 j),hr.2.2.2.1.mono (Icc_subset_Icc_right he),
    fun _ ht => hr.2.2.2.2 _ (hs ht)⟩,?_⟩
  intro t ht
  have hv : Icc (D i).a t ⊆ Icc (D i).a (D i).v :=
    fun _ hy => (hr.regular hp (hs (Icc_subset_Icc_right ht.2 hy))).1
  have hw (x) (hx : x ∈ Icc (D i).a t) : (D i).lam (D i).a - η ≤ (D i).lam x := by
    have hb := hd (i,(D i).a) ⟨hi,left_mem_Icc.mpr hp.order.le⟩ (i,x) ⟨hi,hv hx⟩ (by
      simp only [Prod.dist_eq,dist_self,Real.dist_eq,abs_sub_comm (D i).a x,
        abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact max_lt hu ((sub_le_iff_le_add'.mpr (hx.2.trans ht.2)).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hu))))
    change dist ((D i).lam (D i).a) ((D i).lam x) < η at hb
    rw [Real.dist_eq] at hb
    linarith only [(abs_lt.mp hb).2]
  have hg := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (intervalIntegrable_const (c := (D i).lam (D i).a-η))
    (((h.cont_lam hi).mono hv).intervalIntegrable_of_Icc ht.1) hw
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hg

theorem Margin.damp (h : P.Margin l η) (he : 0 < e) (ht : t ∈ P.early l)
    (hb : β ≤ P.lam P.a - 4*η) :
    let u := (t-P.a)/e
    Real.exp (-P.S t/e)*Real.exp (β*u) ≤ Real.exp (-(3*η)*u) := by
  let u := (t-P.a)/e
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) he.le
  have hw : u*(P.lam P.a-η) ≤ P.S t/e :=
    (by unfold u; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h t ht) he.le)
  intro
  rw [← Real.exp_add,Real.exp_le_exp,neg_div]
  change -(P.S t/e) + β*u ≤ -(3*η)*u
  linarith only [hw,mul_le_mul_of_nonneg_right hb hu]

theorem time_damp (hη : 0 < η) (ht : 0 ≤ t) :
    (1+t)*Real.exp (-(3*η)*t) ≤ (1+η⁻¹)*Real.exp (-η*t) := by
  have hk : 1 ≤ Real.exp (η*t) := Real.one_le_exp_iff.mpr (by positivity)
  have hh : t ≤ η⁻¹ * Real.exp (η*t) :=
    (le_inv_mul_iff₀ hη).mpr (by linarith only [Real.add_one_le_exp (η*t)])
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add hk hh) (Real.exp_pos _).le)
  rw [← one_add_mul, mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_nonneg hη.le ht]))
    (by positivity)

end Passage
end ReturnLaws
