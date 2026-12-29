module

public import Statement
public import Proofs.HolomorphicEquation
public import Proofs.Planes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A common convex domain inside the prescribed arcs

For height ν, use the horizontal part of the output path at s = 5.
This covers a closed convex set containing all segments used below. -/

namespace Holomorphic
open Complex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] {U : Set ℂ} {a x : ℂ}

theorem compact_IVP {K : Set ℂ} (hc : IsCompact K) (hv : Convex ℝ K)
    (ho : IsOpen U) (hu : K ⊆ U) (ha : a ∈ K)
    {A : ℂ → E →L[ℂ] E} (hA : DifferentiableOn ℂ A U) (v : E) :
    ∃ Y : ℂ → E, Y a = v ∧ ∀ x ∈ K, HasDerivAt Y (A x (Y x)) x := by
  obtain ⟨r,hr,hs⟩ := hc.exists_cthickening_subset_open ho hu
  have ht := Metric.thickening_subset_cthickening r K
  have hk := Metric.self_subset_thickening hr K
  have hi := hc.cthickening (r := r)
  obtain ⟨M,hM⟩ := hi.exists_bound_of_continuousOn (hA.continuousOn.mono hs)
  obtain ⟨R,hR⟩ := hi.exists_bound_of_continuousOn
    (continuousOn_id.sub (continuousOn_const (c := a)))
  obtain ⟨Y,hy,h⟩ := solve (hv.thickening r) Metric.isOpen_thickening (hk ha)
    (hA.mono (ht.trans hs)) (fun _ hx => hM _ (ht hx)) (fun _ hx => hR _ (ht hx)) v
  exact ⟨Y,hy,fun _ hx => h _ (hk hx)⟩

end Holomorphic

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}

def zone : Set ℂ := {w | -4 ≤ w.re ∧ 0 ≤ w.im ∧ w.im ≤ 5/2 ∧ ‖w‖ ≤ 5}

theorem zone_compact : IsCompact zone := by
  apply (isCompact_closedBall (0:ℂ) 5).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_const continuous_im).inter
        ((isClosed_le continuous_im continuous_const).inter
          (isClosed_le continuous_norm continuous_const)))
  · intro w hw
    simpa [Metric.mem_closedBall] using hw.2.2.2

theorem zone_convex : Convex ℝ zone := by
  intro a ha b hb r s hr hs hh
  have ha' := ha.2.2.2
  have hb' := hb.2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · simp only [add_re,smul_re,smul_eq_mul]
    linarith only [hh,mul_le_mul_of_nonneg_left ha.1 hr,mul_le_mul_of_nonneg_left hb.1 hs]
  · simp only [add_im,smul_im,smul_eq_mul]
    exact add_nonneg (mul_nonneg hr ha.2.1) (mul_nonneg hs hb.2.1)
  · simp only [add_im,smul_im,smul_eq_mul]
    linarith only [hh,mul_le_mul_of_nonneg_left ha.2.2.1 hr,mul_le_mul_of_nonneg_left hb.2.2.1 hs]
  · apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs]
    linarith only [hh,mul_le_mul_of_nonneg_left ha' hr,mul_le_mul_of_nonneg_left hb' hs]

theorem zone_in {U : Set ℂ} (hu : Arcs U) : zone ⊆ U := by
  intro w hw
  obtain ⟨hl,h₀,h₁,hn⟩ := hw
  have hv : w.im ∈ band := ⟨h₀,h₁⟩
  have ht := pow_le_pow_left₀ (norm_nonneg w) hn 2
  rw [Complex.sq_norm,normSq_apply] at ht
  have hr : w.re ≤ Real.sqrt ((5:ℝ)^2 - w.im^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [ht])
  have h := (hu.2 w.im hv).2.1 (5:ℝ) (by constructor <;> norm_num)
  have hh := h.1 w.re ⟨hl,hr⟩
  change (w.re : ℂ) + I*w.im ∈ U at hh
  rwa [mul_comm,re_add_im] at hh

theorem zone_real (hx : x ∈ Icc (-2:ℝ) 5) : (x:ℂ) ∈ zone := by
  simp only [zone,mem_ofPred,ofReal_re,ofReal_im,norm_real,Real.norm_eq_abs]
  exact ⟨by linarith [hx.1],le_rfl,by norm_num,
    abs_le.mpr ⟨by linarith [hx.1],hx.2⟩⟩

theorem zone_horizontal (hv : ν ∈ band) (hx : x ∈ Icc (-4:ℝ) 4) :
    I*ν + x ∈ zone := by
  have hm := pow_le_pow_left₀ hv.1 hv.2 2
  have hh : x^2 ≤ 4^2 := by nlinarith [hx.1,hx.2]
  refine ⟨?_,?_,?_,le_of_sq_le_sq ?_ (by norm_num)⟩
  · simpa using hx.1
  · simpa using hv.1
  · simpa using hv.2
  · simp only [Complex.sq_norm,normSq_apply]
    simp
    linarith only [hm,hh]

theorem zone_saddle (hv : ν ∈ band) : I*ν ∈ zone := by
  simpa using zone_horizontal hv (x := 0) (by constructor <;> norm_num)

theorem zone_ray (hv : ν ∈ band) (hx : x ∈ Icc (-3:ℝ) 4) (ht : t ∈ Icc (0:ℝ) 1) :
    I*ν + t*z ν x ∈ zone := by
  have hy := zone_real (x := x+1) (by constructor <;> linarith [hx.1,hx.2])
  have h := Holomorphic.point_mem zone_convex (zone_saddle hv) hy ht
  simpa only [Holomorphic.point,z,ofReal_add,ofReal_one] using h

theorem zone_path {a b : ℂ} (ha : a ∈ zone) (hb : b ∈ zone) (ht : t ∈ Icc (0:ℝ) 1) :
    a + t*(b-a) ∈ zone :=
  Holomorphic.point_mem zone_convex ha hb ht

def HolomorphicOnZone (D : Oscillator) :=
  ∃ U, IsOpen U ∧ zone ⊆ U ∧ DifferentiableOn ℂ D.B U ∧ DifferentiableOn ℂ D.C U

theorem Analytic.holomorphic (h : D.Analytic) : D.HolomorphicOnZone := by
  obtain ⟨U,ho,_,hu,hb,hc⟩ := h.2.2
  exact ⟨U,ho,zone_in hu,hb,hc⟩

/-- Bounds for the complex line and both coefficient jets on the fixed set. -/
def JetBound (D : Oscillator) (M : ℝ) :=
  D.HolomorphicOnZone ∧ 1 ≤ M ∧ ∀ w ∈ zone,
    ‖D.B w‖ ≤ M ∧ ‖D.C w‖ ≤ M ∧
    ‖deriv D.B w‖ ≤ M ∧ ‖deriv D.C w‖ ≤ M ∧ ‖deriv (deriv D.C) w‖ ≤ M

theorem HolomorphicOnZone.bound (h : D.HolomorphicOnZone) : ∃ M, D.JetBound M := by
  obtain ⟨U,ho,hu,hb,hc⟩ := h
  have hb' := hb.deriv ho
  have hc' := hc.deriv ho
  have hc'' := hc'.deriv ho
  obtain ⟨L,hL⟩ := zone_compact.exists_bound_of_continuousOn
    (((hb.continuousOn.prodMk hc.continuousOn).prodMk
      ((hb'.continuousOn.prodMk hc'.continuousOn).prodMk hc''.continuousOn)).mono hu)
  refine ⟨max 1 L,⟨U,ho,hu,hb,hc⟩,le_max_left _ _,fun w hw => ?_⟩
  have hl := (hL w hw).trans (le_max_right 1 L)
  simpa only [Prod.norm_def,max_le_iff,and_assoc] using hl

theorem JetBound.slice (h : D.JetBound M) : D.Slice M := by
  obtain ⟨U,_,hu,hb,hc⟩ := h.1
  have hm : MapsTo ofReal (Icc (-2:ℝ) 5) U := fun _ hx => hu (zone_real hx)
  exact ⟨hb.continuousOn.comp continuous_ofReal.continuousOn hm,
    hc.continuousOn.comp continuous_ofReal.continuousOn hm,
    fun x hx => ⟨(h.2.2 x (zone_real hx)).1,(h.2.2 x (zone_real hx)).2.1⟩⟩

end Oscillator
end ReturnLaws
