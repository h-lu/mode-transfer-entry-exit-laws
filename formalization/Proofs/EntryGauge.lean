module

public import Statement
public import Proofs.EntryBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## One attracting neighborhood for a compact family of physical equations -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}

/-- All radii here are chosen before the prescribed stopping function. -/
structure Gauge (R : Plant K D γ ρ) where
  μ : ℝ
  M : ℝ
  L : ℝ
  r : ℝ
  damping : 0 < μ
  large : 1 ≤ M
  size : 1 ≤ L
  radius : 0 < r
  sub : r ≤ ρ
  small : r ≤ 1
  early : ∀ i ∈ K, (D i).a+r < (D i).u ∧ ∀ j, (D i).a+r < (D i).left j
  speed : ∀ i ∈ K, ∀ x ∈ Icc (D i).a ((D i).a+r), (D i).lam x < -(12*μ)
  metric : ∀ i ∈ K, Frozen (buffered μ ((D i).A₀ (D i).a)) M
  lip : ∀ z u, ‖R.φ z - R.φ u‖ ≤ L*‖z-u‖
  slope : ∀ i ∈ K, ∀ z ∈ closedBall (center D i,(0:Vec n)) r,
    ∀ u ∈ closedBall (center D i,(0:Vec n)) r, ‖R.matrix z - R.matrix u‖ ≤ L*‖z-u‖
  close : L*r ≤ tolerance M

theorem gauge (R : Plant K D γ ρ) : Nonempty R.Gauge := by
  obtain ⟨r₀,h₀,hattr⟩ := R.base.starting
  let μ := r₀/12
  have hμ : 0 < μ := by unfold μ; positivity
  let A := fun i => (D i).A₀ (D i).a
  have hc : ContinuousOn A K := R.base.linear_cont.comp (f := fun i => (i,(D i).a))
    (continuousOn_id.prodMk R.base.entry_cont)
    (fun i hi => ⟨hi,left_mem_Icc.mpr (R.base.entry i hi).order.le⟩)
  have hb : ContinuousOn (fun i => buffered μ (A i)) K := by
    intro i hi
    exact (buffered_cont (R.base.entry i hi).1 μ).continuousAt.comp_continuousWithinAt (hc _ hi)
  obtain ⟨M,hM,hm⟩ := compact_frozen R.base.compact hb (fun _ _ => buffered_below hμ _)
  obtain ⟨B,hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport R.compact R.smooth (by simp)
  obtain ⟨L,hL,hB',hs⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (B:ℝ)).and R.matrix_bound)).exists
  obtain ⟨r,hr,hρ,hr₀,hu,ht,hs'⟩ := (ScaleLimit.pos.and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT R.radius)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h₀)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    ((ScaleLimit.mul_small L (tolerance_pos (one_pos.trans_le hM))).and hs))))).exists
  refine ⟨⟨μ,M,L,r,hμ,hM,hL,hr,hρ.2.le,hu.2.le,?_,?_,hm,?_,hs',?_⟩⟩
  · intro i hi
    have he := add_le_add_right hr₀.2.le (D i).a
    exact ⟨he.trans_lt (hattr i hi).1,fun j => he.trans_lt ((hattr i hi).2.1 j)⟩
  · intro i hi x hx
    rw [show 12*μ = r₀ by unfold μ; ring]
    exact (hattr _ hi).2.2 x (Icc_subset_Icc_right (add_le_add_right hr₀.2.le _) hx)
  · intro z u
    rw [← dist_eq_norm,← dist_eq_norm]
    exact (hB.dist_le_mul z u).trans (mul_le_mul_of_nonneg_right hB' dist_nonneg)
  exact ht.le

namespace Gauge
variable (H : R.Gauge)

theorem Mpos : 0 < H.M := one_pos.trans_le H.large
theorem Lpos : 0 < H.L := one_pos.trans_le H.size

theorem early_mem (hi : i ∈ K) (hx : |x-(D i).a| ≤ H.r) (ha : (D i).a ≤ x) :
    x ∈ Icc (D i).a (D i).v :=
  ⟨ha,(sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hx)).trans
    ((H.early i hi).1.le.trans (R.base.entry i hi).uv)⟩

theorem start (hi : i ∈ K) : (D i).lam (D i).a < -(12*H.μ) :=
  H.speed _ hi _ (left_mem_Icc.mpr (le_add_of_nonneg_right H.radius.le))

theorem lin_error (hi : i ∈ K) (hr : r ≤ H.r) (hx : |x-(D i).a| ≤ r) (he : |e| ≤ r)
    (hw : ‖w-(D i).w₀‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖R.matrix (point D i x e w,y) - (D i).A₀ (D i).a‖ ≤ H.L*r := by
  have hd := delta_dist D hx he hw hy
  rw [← R.matrix_zero hi]
  exact (H.slope _ hi _ (hd.trans hr) _ (mem_closedBall_self H.radius.le)).trans
    (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) H.Lpos.le)

theorem fast_error (hi : i ∈ K) (hr : r ≤ H.r) (hx : |x-(D i).a| ≤ r) (he : |e| ≤ r)
    (hw : ‖w-(D i).w₀‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(R.pulse (point D i x e w,y)).2 - (D i).A₀ (D i).a y‖ ≤ H.L*r*‖y‖ :=
  R.force_error ((norm_nonneg _).trans hy) (fun _ hz => H.lin_error hi hr hx he hw hz) hy

theorem field_lip : LipschitzWith ⟨H.L,H.Lpos.le⟩ R.φ := by
  apply LipschitzWith.of_dist_le_mul
  intro z u
  rw [dist_eq_norm,dist_eq_norm]
  exact H.lip z u

theorem slow (i : Vec q) (x e : ℝ) (w : Vec d) (y : Vec n) :
    ‖(R.pulse (point D i x e w,y)).1‖ ≤ |e| * (H.L * ‖y‖) :=
  R.slow_error H.field_lip i x e w y

end Gauge
end Plant
end Passage
end ReturnLaws
