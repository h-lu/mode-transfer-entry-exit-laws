module

public import Statement
public import Proofs.EntryFlow
public import Proofs.CompactLipschitz

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform derivative estimates in the original fast and slow norms -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable (R : Plant K D γ ρ)

def point (D : Vec q → Passage n d m) (i : Vec q) (x e : ℝ) (w : Vec d) : Site q d :=
  (((i,(D i).a),x,e),w)

def center (D : Vec q → Passage n d m) (i : Vec q) : Site q d :=
  point D i (D i).a 0 (D i).w₀

def matrix (z : Site q d × Vec n) :=
  fderiv ℝ (fun y => (R.force (z.1,y)).2) z.2

theorem matrix_cd : ContDiff ℝ ∞ R.matrix := by
  have h : ContDiff ℝ ∞ (Function.uncurry
      (fun (z : Site q d × Vec n) y => (R.force (z.1,y)).2)) :=
    R.force_cd.snd.comp (f := fun z : (Site q d × Vec n) × Vec n => (z.1.1,z.2)) (by fun_prop)
  exact h.fderiv contDiff_snd (by simp)

theorem matrix_zero (hi : i ∈ K) :
    R.matrix (center D i,0) = (D i).A₀ (D i).a :=
  (R.base_eq hi (left_mem_Icc.mpr (R.base.entry i hi).order.le)).symm

theorem centers (h : Base K D γ) :
    IsCompact (Set.range (fun i : K => (center D i.val,(0:Vec n)))) := by
  let := isCompact_iff_compactSpace.mp h.compact
  have ha := continuousOn_iff_continuous_domRestrict.mp h.entry_cont
  have hw := continuousOn_iff_continuous_domRestrict.mp h.w₀
  apply isCompact_range
  exact (((continuous_subtype_val.prodMk ha).prodMk
    (ha.prodMk continuous_const)).prodMk hw).prodMk continuous_const

theorem delta_dist (D : Vec q → Passage n d m)
    (hx : |x-(D i).a| ≤ L) (he : |e| ≤ L) (hw : ‖w-(D i).w₀‖ ≤ L) (hy : ‖y‖ ≤ L) :
    dist (point D i x e w,y) (center D i,0) ≤ L := by
  simp only [point,center,Prod.dist_eq,dist_self,dist_zero_right,Real.dist_eq,Real.norm_eq_abs]
  rw [dist_eq_norm]
  exact max_le (max_le (max_le ((norm_nonneg y).trans hy) (max_le hx he)) hw) hy

theorem matrix_bound :
    ∀ᶠ L in atTop, Small fun r => ∀ i ∈ K,
      ∀ z ∈ closedBall (center D i,(0:Vec n)) r,
      ∀ u ∈ closedBall (center D i,(0:Vec n)) r,
        ‖R.matrix z - R.matrix u‖ ≤ L * ‖z-u‖ := by
  filter_upwards [compact_lipschitz (centers R.base)
    (fun _ _ => R.matrix_cd.contDiffAt.of_le (by simp))] with L hL
  obtain ⟨σ,hσ,h⟩ := (ScaleLimit.pos.and hL).exists
  filter_upwards [Ioo_mem_nhdsGT hσ] with r hr i hi z hz u hu
  exact h _ ⟨⟨i,hi⟩,rfl⟩ z (closedBall_subset_ball hr.2 hz) u (closedBall_subset_ball hr.2 hu)

theorem force_error (hr : 0 ≤ r)
    (hm : ∀ y : Vec n, ‖y‖ ≤ r →
      ‖R.matrix (point D i x e w,y) - (D i).A₀ (D i).a‖ ≤ C)
    (hy : ‖y‖ ≤ r) :
    ‖(R.pulse (point D i x e w,y)).2 - (D i).A₀ (D i).a y‖ ≤ C*‖y‖ := by
  let z := point D i x e w
  let A := (D i).A₀ (D i).a
  let F := fun y => (R.force (z,y)).2
  have hF : ContDiff ℝ ∞ F := R.force_cd.snd.comp (f := fun y => (z,y)) (by fun_prop)
  let f := fun y => F y - A y
  have hd (v) : HasFDerivAt f (R.matrix (z,v) - A) v :=
    ((hF.differentiable (by simp) v).hasFDerivAt).sub A.hasFDerivAt
  have hh := (convex_closedBall (0:Vec n) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun v _ => (hd v).differentiableAt) (fun v hv => by
      rw [(hd v).fderiv]
      exact hm v (by simpa using hv))
    (mem_closedBall_self hr) (show y ∈ closedBall (0:Vec n) r by simpa)
  change ‖F y - F 0 - A y‖ ≤ C*‖y‖
  rw [sub_right_comm]
  simpa only [f,map_zero,sub_zero] using hh

theorem slow_error {B : ℝ≥0} (hl : LipschitzWith B R.φ) (i : Vec q)
    (x e : ℝ) (w : Vec d) (y : Vec n) :
    ‖(R.pulse (point D i x e w,y)).1‖ ≤ |e| * (B * ‖y‖) := by
  let z := address D i x w y e
  let u := address D i x w 0 e
  have h := hl.dist_le_mul z u
  have hd : dist z u = ‖y‖ := by simp [z,u,address,Prod.dist_eq]
  rw [hd,Prod.dist_eq,Prod.dist_eq] at h
  have hh := (le_max_left _ _).trans ((le_max_right _ _).trans h)
  rw [dist_eq_norm] at hh
  change ‖e • (R.φ z).2.1 - e • (R.φ u).2.1‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

theorem pulse_actual (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v)
    (he : e ∈ Icc 0 ρ) (hw : w ∈ closedBall (D i).w₀ ρ)
    (hy : y ∈ closedBall (0:Vec n) ρ) :
    R.pulse (point D i x e w,y) = (D i).dynamics e 1 e x (w,y) := by
  have h₁ := (R.chart _ hi).2 w hw e he |>.2 x hx
  have ha := R.agrees i hi x hx w hw
  have he' : e ∈ Icc (-ρ) ρ := ⟨(neg_nonpos.mpr R.radius.le).trans he.1,he.2⟩
  change (e • (R.φ (address D i x w y e)).2.1, (R.φ (address D i x w y e)).2.2) -
    (e • (R.φ (address D i x w 0 e)).2.1, (R.φ (address D i x w 0 e)).2.2) = _
  rw [ha y hy e he',ha _ (mem_closedBall_self R.radius.le) e he']
  simp [dynamics,h₁.2.2.1,h₁.2.2.2]

end Plant
end Passage
end ReturnLaws
