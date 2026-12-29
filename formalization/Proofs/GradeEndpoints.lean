module

public import Statement
public import Proofs.GradeEndBox

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Endpoint bounds uniform over the two allowed section intervals -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}
variable {π₀ π₁ : Args q}

set_option maxRecDepth 2500 in
theorem Short.endpoint_range (hs : G.Short k a b) (ζ L : ℝ)
    (hsub : Icc u v ⊆ Icc a b)
    (hσ : ∀ x ∈ Icc u v, x ≠ G.c ∧ sgn (x-G.c) = σ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, ∀ x ∈ Icc u v, G.Endpoint k a b M S x := by
  have hh (x) (hx : x ∈ Icc u v) : G.EndSmooth k σ x := by
    rw [← (hσ _ hx).2]
    exact hs.end_smooth (hsub hx) (hσ _ hx).1
  filter_upwards [eventually_gt_atTop (0:ℝ),
    G.section_sup k ζ L (F := G.inCo k σ) (u := u) (v := v)
      (fun _ hx => (hh _ hx).factor_in.continuousAt),
    G.section_sup k ζ L (F := G.outCo k σ) (u := u) (v := v)
      (fun _ hx => (hh _ hx).factor_out.continuousAt),
    G.section_sup k ζ L (F := fun p => (G.inCo k σ p)⁻¹) (u := u) (v := v)
      (fun _ hx => (hh _ hx).factor_in.continuousAt.inv₀ (hh _ hx).good.coeffs.1.ne'),
    G.section_sup k ζ L (F := fun p => (G.outCo k σ p)⁻¹) (u := u) (v := v)
      (fun _ hx => (hh _ hx).factor_out.continuousAt.inv₀ (hh _ hx).good.coeffs.2.ne'),
    G.section_sup k ζ L (F := G.frameAt (gradeOrder k)) (u := u) (v := v)
      (fun _ hx => (hh _ hx).frame.continuousAt),
    G.section_sup k ζ L (F := fun p => (G.frameAt (gradeOrder k) p).inverse) (u := u) (v := v)
      (fun _ hx => (hh _ hx).inverse.continuousAt),
    G.section_sup k ζ L (F := fun p => G.endScale p.2.2) (u := u) (v := v)
      (fun _ hx => (G.endScale_smooth (hh _ hx).ne).continuousAt),
    G.section_sup k ζ L (F := fun p => (G.endScale p.2.2).inverse) (u := u) (v := v)
      (fun _ hx => (G.endScale_inv_smooth (hh _ hx).ne).continuousAt),
    G.section_sup k ζ L (F := G.coldRow k σ) (u := u) (v := v)
      (fun _ hx => (hh _ hx).row_zero.continuousAt),
    G.section_sup k ζ L (F := G.coldCol k σ) (u := u) (v := v)
      (fun _ hx => (hh _ hx).col_zero.continuousAt),
    G.section_sup k ζ L (F := G.readRow k σ) (u := u) (v := v)
      (fun _ hx => (hh _ hx).row.continuousAt),
    G.section_sup k ζ L (F := G.readCol k σ) (u := u) (v := v)
      (fun _ hx => (hh _ hx).col.continuousAt),
    G.section_diff k ζ L (F := G.inDiff k σ) (u := u) (v := v)
      (fun _ hx => (hh _ hx).diff_in),
    G.section_diff k ζ L (F := G.outDiff k σ) (u := u) (v := v)
      (fun _ hx => (hh _ hx).diff_out)]
    with M hm h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
  filter_upwards [edge_tests ζ L hh,(G.scale_xi k ζ L).eventually hs.split,
    h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄] with S ht hsp
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ x hx
  obtain ⟨hn,rfl⟩ := hσ x hx
  obtain ⟨hg,hp,hq,h₀⟩ := ht x hx
  have hf := hsp x (hsub hx)
  obtain ⟨hv,he⟩ := h₀.selected_end hf hs.subdim hn
  refine ⟨hsub hx,hn,hf,hv,he,hg,reciprocal_bounds hm hp (h₁ _ hx) (h₃ _ hx),
    reciprocal_bounds hm hq (h₂ _ hx) (h₄ _ hx),h₅ _ hx,h₆ _ hx,h₇ _ hx,h₈ _ hx,
    ?_,?_,h₁₁ _ hx,h₁₂ _ hx,?_,?_⟩
  · rw [row_formula he]
    exact h₉ _ hx
  · rw [col_formula he]
    exact h₁₀ _ hx
  · rw [endIn,← h₀.inDiff he]
    exact h₁₃ _ hx h₀.diffs.1
  rw [endOut,← h₀.outDiff he]
  exact h₁₄ _ hx h₀.diffs.2

theorem Short.endpoints (hs : G.Short k a b) (hh : 0 < h) (ζ L : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, ∀ x y, G.Ends a b h x y →
      G.Endpoint k a b M S x ∧ G.Endpoint k a b M S y := by
  have hu : Icc a (G.c-h) ⊆ Icc a b :=
    Icc_subset_Icc le_rfl ((sub_lt_self _ hh).trans hs.center.2).le
  have hv : Icc (G.c+h) b ⊆ Icc a b :=
    Icc_subset_Icc (hs.center.1.trans (lt_add_of_pos_right _ hh)).le le_rfl
  have hl (x) (hx : x ∈ Icc a (G.c-h)) : x ≠ G.c ∧ sgn (x-G.c) = -1 := by
    have h := hx.2.trans_lt (sub_lt_self _ hh)
    exact ⟨h.ne,Real.sign_of_neg (sub_neg.mpr h)⟩
  have hr (x) (hx : x ∈ Icc (G.c+h) b) : x ≠ G.c ∧ sgn (x-G.c) = 1 := by
    have h := (lt_add_of_pos_right _ hh).trans_le hx.1
    exact ⟨h.ne',Real.sign_of_pos (sub_pos.mpr h)⟩
  filter_upwards [hs.endpoint_range ζ L hu hl,hs.endpoint_range ζ L hv hr] with M h₁ h₂
  filter_upwards [h₁,h₂] with S h₁ h₂ x y he
  exact ⟨h₁ _ he.1,h₂ _ he.2⟩


namespace Endpoint
variable (hh : G.Endpoint k a b M S x)
include hh

theorem load_bound (hs : G.Short k a b) (hc : BlockCost n g M) (ha : 0 < S.α)
    (hx : x < G.c) (z : Vec n) :
    gauge g (G.loadAt k S x z) ≤ M^5 * ‖z‖ := by
  rw [loadAt,outOf,hs.left_tail ha hx,x_t ha,mul_apply_eq_comp]
  have hp := hc.pos
  refine (hc.gauge_le _).trans ?_
  have hu := (liftOp n (G.endScale x).inverse).le_of_opNorm_le
    (hc.lift_le hc.large hh.undo) ((G.frame k S x).inverse z)
  have he := (G.frame k S x).inverse.le_of_opNorm_le hh.back z
  refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left he
    (by positivity))) hp.le).trans_eq ?_
  ring

theorem unload_split (hs : G.Short k a b) (hc : BlockCost n g M) (ha : 0 < S.α)
    (hx : G.c < x) (z : Vec n) :
    ‖G.unloadAt k S x z‖ ≤ M^2 * max (S.α^(k-1)*M*‖fstC g n z‖) ‖sndC g n z‖ := by
  rw [unloadAt,into,hs.right_tail ha hx,x_t ha,mul_apply_eq_comp,lift_apply]
  have hp := hc.pos
  refine ((G.frame k S x).le_of_opNorm_le hh.frame _).trans ?_
  rw [sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hc.fuse_le _ _).trans
    (mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) hp.le)) hp.le
  rw [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ S.α^(k-1)),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((G.endScale x).le_of_opNorm_le hh.diag _) (by positivity)

theorem unload_bound (hs : G.Short k a b) (hc : BlockCost n g M) (hS : Tiny S)
    (hx : G.c < x) (z : Vec n) :
    ‖G.unloadAt k S x z‖ ≤ M^3 * gauge g z := by
  refine (hh.unload_split hs hc hS.pos hx z).trans ?_
  rw [pow_succ M 2,mul_assoc (M^2)]
  have hp := hc.pos
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (sq_nonneg M)
  · exact mul_le_mul (mul_le_of_le_one_left hp.le (pow_le_one₀ hS.pos.le hS.alpha))
      (le_max_left _ _) (norm_nonneg _) hp.le
  exact (le_max_right _ _).trans (le_mul_of_one_le_left (gauge_nonneg _ _) hc.large)

end Endpoint
end Graded
end ReturnLaws
