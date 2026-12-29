module

public import Statement
public import Proofs.SmoothDivision
public import Proofs.Exponential

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The canonical increasing action coordinate -/

theorem inverse_tangent {b : ℝ} {f : ℝ → ℝ}
    (h : ∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ f y) (hb : f b = 0)
    (hd : HasDerivAt f 1 b) :
    ∃ X : ℝ → ℝ, X 0 = b ∧ HasDerivAt X 1 0 ∧
      ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ X t ∧ 0 < deriv X t ∧ f (X t) = t := by
  have h' : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) b := by
    convert hd.hasFDerivAt using 1
    ext
    simp
  have H := h.self_of_nhds.hasStrictFDerivAt h' (by simp)
  let φ := H.toOpenPartialHomeomorph f
  have hm : b ∈ φ.source := H.mem_toOpenPartialHomeomorph_source
  have hz : (0:ℝ) ∈ φ.target := hb ▸ φ.map_source hm
  have he : φ.symm 0 = b := by rw [← hb]; exact φ.left_inv hm
  have hi : HasDerivAt φ.symm 1 0 := by
    have h₀ : HasDerivAt φ 1 (φ.symm 0) := by rw [he]; exact hd
    simpa using φ.hasDerivAt_symm hz one_ne_zero h₀
  have hp : ∀ᶠ y in 𝓝 b, 0 < deriv f y :=
    (cd_deriv (m := 0) h.self_of_nhds (by simp)).continuousAt.eventually
      (lt_mem_nhds (by rw [hd.deriv]; exact zero_lt_one))
  have ht := φ.continuousAt_symm hz
  rw [ContinuousAt,he] at ht
  refine ⟨φ.symm,he,hi,?_⟩
  filter_upwards [ht.eventually (h.and hp), eventually_mem_set.mpr
    (φ.open_target.mem_nhds hz)] with t hr ht'
  have h₁ : HasDerivAt φ (deriv f (φ.symm t)) (φ.symm t) :=
    (hr.1.differentiableAt (by simp)).hasDerivAt
  refine ⟨φ.contDiffAt_symm_deriv hr.2.ne' ht' h₁ hr.1,?_,φ.right_inv ht'⟩
  rw [(φ.hasDerivAt_symm ht' hr.2.ne' h₁).deriv]
  exact inv_pos.mpr hr.2

theorem short_center {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    Small fun T => ∀ t ∈ Icc (-T) T, P t := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hb
  filter_upwards [ScaleLimit.id_zero.eventually (gt_mem_nhds hr)] with T hT
  exact fun t ht => hb ⟨(neg_lt_neg hT).trans_le ht.1,ht.2.trans_lt hT⟩


set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}

namespace Regular
variable (h : P.Regular n)
include h

theorem span : P.u < P.b ∧ P.b < P.v := ⟨h.2.2.1,h.2.2.2.1⟩
theorem uv : P.u < P.v := h.span.1.trans h.span.2
theorem center : P.b ∈ Icc P.u P.v := ⟨h.span.1.le,h.span.2.le⟩
theorem order : 2 ≤ n := h.2.1
theorem left : ∀ x ∈ Ico P.u P.b, P.S x < 0 := h.2.2.2.2.2.2.2.2.2.1
theorem zeros : ∀ i < n, iteratedDeriv i P.S P.b = 0 := h.2.2.2.2.2.2.2.2.2.2.1
theorem value : P.S P.b = 0 := by simpa using h.zeros 0 (by have := h.order; omega)
theorem sign : (-1:ℝ)^n * P.α n < 0 := h.2.2.2.2.2.2.2.2.2.2.2
theorem leading : P.α n ≠ 0 := right_ne_zero_of_mul h.sign.ne
theorem matrix : SmoothNear (Function.uncurry P.A) ({0} ×ˢ Icc P.u P.v) := h.2.2.2.2.1
theorem action : SmoothNear P.S (Icc P.u P.v) := h.2.2.2.2.2.1
theorem vector : SmoothNear P.r (Icc P.u P.v) := h.2.2.2.2.2.2.1
theorem row : SmoothNear P.l (Icc P.u P.v) := h.2.2.2.2.2.2.2.1
theorem data (hx : x ∈ Icc P.u P.v) :
    Leader (P.A 0 x) (P.lam x) 0 ∧ UnitLine (P.A 0 x) (P.lam x) (P.r x) (P.l x) ∧
      HasDerivAt P.S (P.lam x) x := h.2.2.2.2.2.2.2.2.1 _ hx

theorem chart :
    ∃ f : ℝ → ℝ, f P.b = 0 ∧ HasDerivAt f 1 P.b ∧
      ∀ᶠ y in 𝓝 P.b, ContDiffAt ℝ ∞ f y ∧ P.S y = P.α n * (f y)^n := by
  obtain ⟨G,hG,he,hb⟩ := smooth_power_factor (h.action.eventually h.center) h.zeros
  change G P.b = P.α n at hb
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (by have := h.order; omega : n ≠ 0)
  have ha := h.leading
  have hp : ∀ᶠ y in 𝓝 P.b, 0 < G y / P.α n :=
    (hG.self_of_nhds.continuousAt.div_const (P.α n)).eventually
      (lt_mem_nhds (by dsimp; rw [hb,div_self ha]; exact zero_lt_one))
  let r := fun y => Real.exp (Real.log (G y / P.α n) / n)
  have h₁ : r P.b = 1 := by simp [r,hb,ha]
  have hr : ∀ᶠ y in 𝓝 P.b, ContDiffAt ℝ ∞ r y :=
    (hG.and hp).mono fun y hy =>
      ((((hy.1.div_const _).log hy.2.ne').div_const _).exp)
  refine ⟨fun y => (y-P.b)*r y,by simp,?_,?_⟩
  · simpa [h₁] using! (((hasDerivAt_id' P.b).sub_const P.b).mul
      (hr.self_of_nhds.differentiableAt (by simp)).hasDerivAt)
  filter_upwards [hr,hp,he] with y hy hpos heq
  refine ⟨(contDiffAt_id.sub contDiffAt_const).mul hy,?_⟩
  rw [heq,mul_pow]
  unfold r
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hn,Real.exp_log hpos]
  field_simp


theorem local_coordinate : ∃ X : ℝ → ℝ, Small fun T => P.Coordinate n T X := by
  obtain ⟨f,hb,hd,hf⟩ := h.chart
  obtain ⟨X,hX,hX',hi⟩ := inverse_tangent (hf.mono fun _ hy => hy.1) hb hd
  have hc : Tendsto X (𝓝 0) (𝓝 P.b) := hX ▸ hX'.continuousAt
  have hs := short_center ((eventually_eventually_nhds.mpr hi).and
    (hc.eventually (hf.and (eventually_mem_set.mpr (Ioo_mem_nhds h.span.1 h.span.2)))))
  refine ⟨X,?_⟩
  filter_upwards [hs] with T ht
  have hs' : SmoothNear X (Icc (-T) T) :=
    .of_eventually fun t hx => (ht t hx).1.mono fun _ hy => hy.1
  refine ⟨hs',hX,hX'.deriv,?_,?_⟩
  · exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ hx => (hs'.at_point hx).continuousAt.continuousWithinAt)
      fun t hx => (ht t (interior_subset hx)).1.self_of_nhds.2.1
  · intro t hx
    obtain ⟨h₁,⟨_,h₂⟩,h₃⟩ := ht t hx
    exact ⟨h₃,h₁.self_of_nhds.2.1,by rw [h₂,h₁.self_of_nhds.2.2]⟩

theorem coordinates : Small fun T => P.Coordinate n T (P.X n) := by
  obtain ⟨X,hX⟩ := h.local_coordinate
  have h₀ : ∃ X, ∃ T > 0, P.Coordinate n T X := ⟨X,(ScaleLimit.pos.and hX).exists⟩
  obtain ⟨S,hS,hs⟩ : ∃ T > 0, P.Coordinate n T (P.X n) := Classical.epsilon_spec h₀
  filter_upwards [ScaleLimit.id_zero.eventually (gt_mem_nhds hS)] with T ht
  have hsub : Icc (-T) T ⊆ Icc (-S) S := Icc_subset_Icc (neg_le_neg ht.le) ht.le
  exact ⟨hs.1.mono hsub,hs.2.1,hs.2.2.1,hs.2.2.2.1.mono hsub,
    fun t hy => hs.2.2.2.2 _ (hsub hy)⟩

end Regular
end Contact
end ReturnLaws
