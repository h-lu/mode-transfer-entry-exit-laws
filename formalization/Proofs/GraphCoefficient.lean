module

public import Statement
public import Proofs.GraphEquation
public import Proofs.SurfaceTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Jointly regular coefficient on the invariant graph -/

set_option synthInstance.maxHeartbeats 180000
namespace Feedback
open Perron
variable {s j p i k : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
    {V : Data → Vec s}
open Surface
variable {Y : Point s → Vec s} {q : Point s}

def fieldN (D : Feedback s) (z : Plane) := D.nonlin z.1 z.2
def ratio (D : Feedback s) (Y : Point s → Vec s) (q : Point s) :=
  divided D.p D.fieldN (q.1.1,factor Y q,q.2)
def projection (D : Feedback s) (Y : Point s → Vec s) (q : Point s) := q.1.2 (D.ratio Y q)

theorem Admissible.fieldN_smooth (h : D.Admissible fromU) :
    ContDiffAt ℝ ∞ (Function.uncurry D.fieldN) ((D.P.b,0),0) := by
  obtain ⟨r,hr,hv⟩ := h.localN
  exact (hv.1.at_point (x := (D.P.b,0,0)) ⟨⟨by linarith,by linarith⟩,rfl,rfl⟩).comp
    ((D.P.b,(0:ℝ)),(0:Vec s)) (f := fun p : Plane × Vec s => (p.1.1,p.2,p.1.2)) (by fun_prop)

namespace Chart
variable (h : D.Admissible fromU) (hy : D.Chart (j+1) Y)
include h hy

theorem ratio_smooth : ContDiffAt ℝ j (D.ratio Y) (D.base,0) := by
  have H := divided_smooth h.fieldN_smooth (factor Y (D.base,0)) D.p
  exact (H.of_le (m := j) (by simp)).comp (D.base,(0:ℝ))
    (f := fun q : Point s => (q.1.1,factor Y q,q.2))
    (contDiffAt_fst.fst.prodMk ((factor_smooth hy.smooth).prodMk contDiffAt_snd))

theorem project_smooth : ContDiffAt ℝ j (D.projection Y) (D.base,0) :=
  contDiffAt_fst.snd.clm_apply (ratio_smooth h hy)

theorem factored :
    ∀ᶠ q in 𝓝 (D.base,(0:ℝ)), 0 ≤ q.1.1.2 →
      q.2^(D.p+1) • D.ratio Y q = D.N q.1.1.1 (Y q) q.1.1.2 := by
  obtain ⟨r,hr,hn⟩ := h.localN
  obtain ⟨R,K,hb⟩ := hn.bounds
  have hV : ContinuousAt Y (D.base,0) := hy.smooth.continuousAt
  have hX : ContinuousAt (fun q : Point s => q.1.1.1) (D.base,0) := by fun_prop
  have hE : ContinuousAt (fun q : Point s => q.1.1.2) (D.base,0) := by fun_prop
  have hR : ‖Y (D.base,0)‖ < R := by rw [hy.axis.self_of_nhds,norm_zero]; exact hb.pos
  filter_upwards [factor_near (hy.smooth.of_le (by simp)),
    continuousAt_fst.eventually hy.axis,
    hX.eventually (Icc_mem_nhds (by linarith : D.P.b-r < D.P.b)
      (by linarith : D.P.b < D.P.b+r)),
    hE.eventually (gt_mem_nhds hb.pos),hV.norm.eventually (gt_mem_nhds hR)]
    with q hf ha hx he hv he'
  rw [ha,sub_zero] at hf
  have hd := hb.data _ hx _ ⟨he',he.le⟩
  unfold ratio
  refine (divided_eq ?_ (fun i hi => hd.vanish i (by omega))).trans ?_
  · intro t ht
    apply hd.smooth
    rw [hf,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv.le
  · rw [hf]
    rfl

omit h in
theorem normalized :
    ∀ᶠ q in 𝓝 (D.base,(0:ℝ)), q.2 • factor Y q = Y q := by
  filter_upwards [factor_near (hy.smooth.of_le (by simp)),continuousAt_fst.eventually hy.axis]
    with q he hz
  rwa [hz,sub_zero] at he

end Chart
end Feedback


set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}

variable (h : S.D.Admissible S.fromU) (hy : S.D.Chart (j+1) Y)
include h hy

theorem coeff_cover :
    ∀ᶠ z in slab (S.D.P.b,(0:ℝ)), (cover S Y).coeff S z.1 z.2.1 z.2.2 =
      S.D.projection Y (panel S z.1 z.2.1,z.2.2) := by
  filter_upwards [(cover_limit h).eventually (hy.factored h),
    (cover_limit h).eventually (hy.smooth.eventually (by simp)),slab_pos _]
    with ⟨e,x,m⟩ hf hd he
  dsimp only at *
  by_cases hm : m = 0
  · subst m
    rw [coeff,ite_eq_left rfl,(cover_m (hd.differentiableAt (by simp))).deriv]
    unfold projection ratio
    rw [factor_zero,divided_zero]
    rfl
  rw [coeff,ite_eq_right hm,div_eq_iff (pow_ne_zero _ hm)]
  change (panel S e x).2 (S.D.N (panel S e x).1.1 (Y (panel S e x,m)) (panel S e x).1.2) = _
  rw [← hf he,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem coeff_base :
    (cover S Y).coeff S 0 S.D.P.b 0 = S.D.l₀ S.D.P.b
      (S.D.homogeneous S.D.P.b (factor Y (S.D.base,0)) 0) := by
  rw [slab_at (coeff_cover h hy)]
  simp only [projection,ratio,panel,dual,ite_true,divided_zero]
  rfl

omit hy in
theorem h_cover (hy : S.D.Chart (j+2) Y) :
    ∀ᶠ z in slab (S.D.P.b,(0:ℝ)), (cover S Y).h S z.1 z.2.1 z.2.2 =
      z.2.2^(S.D.p+1)*partial₂ (S.D.projection Y) (panel S z.1 z.2.1,z.2.2) := by
  have ha := slab_local (P := fun e (z : Plane) => (cover S Y).coeff S e z.1 z.2 =
    S.D.projection Y (panel S e z.1,z.2)) (coeff_cover h hy)
  filter_upwards [ha,(cover_limit h).eventually
    ((hy.project_smooth h).eventually (by simp))] with ⟨e,x,m⟩ he hd
  have he' : (cover S Y).coeff S e x =ᶠ[𝓝 m] fun u => S.D.projection Y (panel S e x,u) :=
    ((continuousAt_const (y := x)).prodMk (continuousAt_id (x := m))).eventually he
  rw [Graph.h,he'.deriv_eq,(partial_eq (hd.differentiableAt (by simp))).deriv]

end Graph
end ReturnLaws

