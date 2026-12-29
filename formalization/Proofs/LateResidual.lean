module

public import Statement
public import Proofs.LateResponse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform first-order estimates for observables on the graph -/

namespace Surface
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Surface E}
    {x m a b r ρ C e : ℝ} {j : ℕ}

namespace Expansion
variable (h : Expansion V j a b r ρ C)
include h

theorem lead_cont :
    ContinuousOn (lead V) (Icc a b ×ˢ Icc (-r) r) :=
  fun _ hx => (h _ hx).2.1.continuousAt.continuousWithinAt

theorem lead_bound : ∃ K > 0, ∀ x ∈ Icc a b, ∀ m ∈ Icc (-r) r, ‖first V x m‖ ≤ K := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h.lead_cont
  exact ⟨max 1 B,lt_max_of_lt_left zero_lt_one,
    fun x hx m hm => (hB (x,m) ⟨hx,hm⟩).trans (le_max_right _ _)⟩

theorem slice_at (he : e ∈ Icc 0 ρ) (hx : x ∈ Icc a b) (hm : m ∈ Icc (-r) r) :
    ContDiffAt ℝ j (slice V e) (x,m) :=
  ((h (x,m) ⟨hx,hm⟩).2.2 e he).1

theorem remainder_bound (he : e ∈ Icc 0 ρ) (hx : x ∈ Icc a b) (hm : m ∈ Icc (-r) r) :
    ‖V e x m - V 0 x m - e • first V x m‖ ≤ C*e^2 := by
  simpa only [norm_iteratedFDeriv_zero] using!
    ((h (x,m) ⟨hx,hm⟩).2.2 e he).2 0 (Nat.zero_le _)

theorem close (hc : 0 < C) :
    ∃ K > 0, ∀ e ∈ Icc 0 ρ, e ≤ 1 → ∀ x ∈ Icc a b, ∀ m ∈ Icc (-r) r,
      ‖V e x m - V 0 x m‖ ≤ K*e := by
  obtain ⟨B,hB,hb⟩ := h.lead_bound
  refine ⟨C+B,by positivity,?_⟩
  intro e he he' x hx m hm
  have hh := h.remainder_bound he hx hm
  have hv := norm_sub_le_norm_sub_add_norm_sub (V e x m - V 0 x m) (e • first V x m) 0
  rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg he.1] at hv
  have hl := mul_le_mul_of_nonneg_left (hb _ hx _ hm) he.1
  have hs := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left he.1 he') hc.le
  linarith

end Expansion

def increment (V : Surface ℝ) (e x m : ℝ) := (V e x m - V 0 x m)/e

theorem Expansion.error {V : Surface ℝ} (h : Expansion V j a b r ρ C)
    (he : e ∈ Ioc 0 ρ) (hx : x ∈ Icc a b) (hm : m ∈ Icc (-r) r) :
    |increment V e x m - first V x m| ≤ C*e := by
  have hh := h.remainder_bound (Ioc_subset_Icc_self he) hx hm
  rw [Real.norm_eq_abs,smul_eq_mul] at hh
  rw [increment,div_sub' he.1.ne',abs_div,abs_of_pos he.1,div_le_iff₀ he.1]
  exact hh.trans_eq (by ring)

end Surface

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
variable {ε Δ τ d₀ : ℕ → ℝ}

def residual (G : Graph s) (S : Shot s) (V : Surface ℝ) (H e d x : ℝ) :=
  let m := S.m e d x
  increment V e x m - G.divided S V x m * (G.drift S e d x + (H+1)*m)

def remaining (G : Graph s) (S : Shot s) (V : Surface ℝ) (H x : ℝ) :=
  let m := G.branch S x
  first V x m - G.divided S V x m * (first (G.f S) x m + (H+1)*m)

def integrandDiff (G : Graph s) (S : Shot s) (V : Surface ℝ) (e d x : ℝ) :=
  V e x (S.m e d x) - V 0 x (G.branch S x)

theorem Traverse.split (h : G.Traverse S r T H e d t) (V : Surface ℝ)
    (hx : x ∈ Icc S.left (S.D.X t)) :
    G.integrandDiff S V e d x / e =
      G.residual S V H e d x + Response.through G S V H (S.m e d) x := by
  have hm := Ioo_subset_Ioc_self (h.bounded _ hx)
  have hh := (h.channel.column (h.within hx)).cancel V hm
  rw [Response.through_eq G S V H (h.diff hx),residual,drift,integrandDiff,increment]
  linear_combination -hh / e

namespace Response
variable (h : G.Response S V r T H K)
include h

theorem remaining_zero (hx : x ∈ Icc S.left S.D.P.b) : G.remaining S V H x = 0 := by
  have hv := h.vanish x (Icc_subset_Icc_right h.channel.right.le hx)
  simp only [remaining,branch_zero G S hx.2,hv.first_zero,first_f_zero,mul_zero,add_zero,sub_zero]

theorem remaining_plus (hx : x ∈ Ioc S.D.P.b (S.D.X T)) :
    G.remaining S V H x + through G S V H (G.branch S) x = G.along S V x := by
  rw [through_eq G S V H ((h.channel.strip.smooth x hx).differentiableAt one_ne_zero)]
  unfold remaining along
  ring

theorem increment_limit (hr : G.Run S r T H ε d₀ τ t)
    (hx : x ∈ Ico S.left (S.D.X t)) :
    Tendsto (fun i => increment V (ε i) x (S.m (ε i) (d₀ i) x)) atTop
      (𝓝 (first V x (G.branch S x))) := by
  obtain ⟨ρ,hρ,C,_,hv⟩ := h.expansion
  have hi : x ∈ Icc S.left (S.D.X T) := ⟨hx.1,hx.2.le.trans hr.upto.2⟩
  have hh := h.channel.column hi
  have ht := ((h.vanish _ hi).lead _ hh.mem).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (hr.pointwise hx))
  have he := tendsto_nhds_of_tendsto_nhdsWithin hr.eps
  have hz := he.const_mul C
  rw [mul_zero] at hz
  have hu : Tendsto (fun i => increment V (ε i) x (S.m (ε i) (d₀ i) x) -
      first V x (S.m (ε i) (d₀ i) x)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [hr.trajectory,hr.inside hx,he.eventually (gt_mem_nhds hρ)] with i ha hb he'
    have hm := ha.bounded x hb
    rw [sub_zero,Real.norm_eq_abs]
    exact hv.error ⟨ha.eps,he'.le⟩ hi ⟨(neg_nonpos.mpr hh.radius.le).trans hm.1.le,hm.2.le⟩
  simpa only [lead,Function.comp_def,sub_add_cancel,zero_add] using! hu.add ht

theorem residual_limit (hr : G.Run S r T H ε d₀ τ t) (hx : x ∈ Ico S.left (S.D.X t)) :
    Tendsto (fun i => G.residual S V H (ε i) (d₀ i) x) atTop (𝓝 (G.remaining S V H x)) := by
  have hi : x ∈ Icc S.left (S.D.X T) := ⟨hx.1,hx.2.le.trans hr.upto.2⟩
  have hh := h.channel.column hi
  have hv := h.increment_limit hr hx
  have hu := (hr.perturbation hx (h.first_f x hi _ hh.mem)).add
    ((hr.pointwise hx).const_mul (H+1))
  unfold residual remaining
  apply hv.sub
  rcases hh.mem.1.eq_or_lt with hz|hp
  · have he := hz.symm
    rw [he,first_f_zero,mul_zero,zero_add] at hu
    rw [he,first_f_zero,mul_zero,zero_add,mul_zero]
    have ht := hu.abs.const_mul (K / (S.D.c/2))
    rw [abs_zero,mul_zero] at ht
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hr.trajectory,hr.inside hx] with i ha hb
    rw [sub_zero,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (hh.upper (h.vanish _ hi) (Ioo_subset_Ioc_self (ha.bounded _ hb)) (ha.barrier hb).le)
      (abs_nonneg _)
  have hq := (h.joint hi ⟨hp,hh.mem.2⟩ le_rfl).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (hr.pointwise hx))
  exact hq.mul hu

end Response
end Graph
end ReturnLaws
