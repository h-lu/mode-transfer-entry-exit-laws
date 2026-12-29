module

public import Statement
public import Proofs.LateTrace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Passage from the moving graph to the frozen physical radius level -/

namespace Surface
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Surface E}
    {x m a b r ρ C e : ℝ}

theorem Expansion.vertical_lip (h : Expansion V 2 a b r ρ C) (hρ : 0 < ρ) :
    ∃ K > 0, ∀ x ∈ Icc a b, ∀ m ∈ Icc 0 r, ∀ y ∈ Icc 0 r,
      ‖V 0 x m - V 0 x y‖ ≤ K*|m-y| := by
  have he : (0:ℝ) ∈ Icc 0 ρ := ⟨le_rfl,hρ.le⟩
  have hh : ContinuousOn (fderiv ℝ (slice V 0)) (Icc a b ×ˢ Icc (-r) r) := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    exact ((h.slice_at he hu hv).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
  refine ⟨max K 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro x hx m hm y hy
  have hi : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc_left (neg_nonpos.mpr (hm.1.trans hm.2))
  have hd (v : ℝ) (hv : v ∈ Icc 0 r) :=
    vertical_deriv ((h.slice_at he hx (hi hv)).differentiableAt (by simp))
  rw [← Real.norm_eq_abs]
  apply (convex_Icc 0 r).norm_image_sub_le_of_norm_deriv_le
    (fun _ hv => (hd _ hv).differentiableAt) _ hy hm
  intro v hv
  rw [(hd v hv).deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [show ‖((0,1):ℝ × ℝ)‖ = 1 by simp [Prod.norm_def],mul_one]
  exact (hK (x,v) ⟨hx,hi hv⟩).trans (le_max_left _ _)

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

def normalized (S : Shot s) (e d x : ℝ) := (S.j e d x)⁻¹ • S.variation e d x

def Aligned (G : Graph s) (S : Shot s) (e d x K : ℝ) :=
  |S.m e d x - G.level S x| ≤ K*e ∧
  ‖S.y e d x - G.Y 0 x (G.level S x)‖ ≤ K*e ∧
  ‖normalized S e d x - deriv (G.Y 0 x) (S.m e d x)‖ ≤ K*e

theorem Trace.normal (h : G.Trace S r H C ξ e d) (ht : S.Hit e d t)
    (hx : x ∈ Icc S.left (S.D.X t)) :
    ‖normalized S e d x - deriv (G.Y e x) (S.m e d x)‖ ≤ C*Real.exp (-ξ*(x-S.left)/e) := by
  have hh := h.tracks _ (.inl ht) x hx
  have hj := hh.2.1
  have hu := hh.2.2.2.2.1
  rw [normalized,← inv_smul_smul₀ hj.ne' (deriv _ _),← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hj),inv_mul_le_iff₀ hj]
  exact hu.trans_eq (by ring)


theorem Local.alignment (h : G.Local S r) (hC : 0 < C) (hξ : 0 < ξ) (ha : S.left < a) :
    ∃ K > 0, Small fun e => ∀ d H t, G.Trace S r H C ξ e d → S.Hit e d t →
      a ≤ S.D.X t → G.Level S r (S.D.X t) → G.Aligned S e d (S.D.X t) K := by
  obtain ⟨hr,⟨ρ,hρ,B,hB,hv⟩,_⟩ := h
  obtain ⟨K,hK,hk⟩ := hv.1.close hB
  obtain ⟨J,hJ,hj⟩ := hv.1.tangent_close hB
  obtain ⟨N,hN,hn⟩ := hv.1.vertical_lip hρ
  let L := r+K
  have hL : 0 < L := add_pos hr hK
  let A := max (2*L) (max (L+N*(2*L)) (1+J))
  refine ⟨A,lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [ScaleLimit.linear (mul_pos hξ (sub_pos.mpr ha)) C,
    ScaleLimit.id_zero.eventually (gt_mem_nhds hρ)] with e he he'
  intro d H t ht hh hx hl
  have hp := ht.pos
  have hz : e ∈ Icc 0 ρ := ⟨hp.le,he'.le⟩
  have hw : C * Real.exp (-ξ*(S.D.X t-S.left)/e) ≤ e := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le) he
    rw [neg_mul]
    exact div_le_div_of_nonneg_right (neg_le_neg
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hx _) hξ.le)) hp.le
  have hi := right_mem_Icc.mpr (ha.le.trans hx)
  have hu := ht.tracks _ (.inl hh) _ hi
  have hm := hu.1
  have hs := ht.stage.span (Ioc_subset_Icc_self hh.1)
  have hy : ‖S.y e d (S.D.X t) - G.Y 0 (S.D.X t) (S.m e d (S.D.X t))‖ ≤ L*e := by
    unfold L
    rw [add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (G.Y e (S.D.X t) (S.m e d (S.D.X t))) _).trans
      (add_le_add (hu.2.2.2.1.trans ?_) (hk _ hz ht.small _ hs _ (member hm)))
    rw [mul_comm C, mul_assoc]
    exact mul_le_mul hm.2.le hw (by positivity) hr.le
  have hδ : |S.m e d (S.D.X t) - G.level S (S.D.X t)| ≤ 2*L*e := by
    refine (hl.estimate (Ioo_subset_Icc_self hm)).trans ?_
    rw [mul_assoc,radial,← hh.size,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans hy) (by norm_num)
  refine ⟨hδ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le),?_,?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (G.Y 0 (S.D.X t) (S.m e d (S.D.X t))) _).trans ?_
    have hv := hn _ hs _ (Ioo_subset_Icc_self hm) _ hl.mem
    refine (add_le_add hy (hv.trans (mul_le_mul_of_nonneg_left hδ hN.le))).trans ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hp.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (deriv (G.Y e (S.D.X t)) (S.m e d (S.D.X t))) _).trans ?_
  refine (add_le_add ((ht.normal hh hi).trans hw)
    (hj _ hz ht.small _ hs _ (member hm))).trans ?_
  exact (show e+J*e = (1+J)*e by ring).le.trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hp.le)

end Graph
end ReturnLaws
