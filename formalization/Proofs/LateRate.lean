module

public import Statement
public import Proofs.LateQuotient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform order of the frozen variation residual -/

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

theorem zero_first (hv : ∀ᶠ e in 𝓝[>] (0:ℝ), V e x 0 = 0)
    (hz : V 0 x 0 = 0) : first V x 0 = 0 := by
  unfold first
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [hv] with e he
  simp [he,hz]

theorem h_zero (G : Graph s) (S : Shot s) (e x : ℝ) : G.h S e x 0 = 0 := by simp [Graph.h]

theorem first_h_zero (G : Graph s) (S : Shot s) (x : ℝ) : first (G.h S) x 0 = 0 :=
  zero_first (Eventually.of_forall fun e => h_zero G S e x) (h_zero G S _ x)

theorem first_f_zero (G : Graph s) (S : Shot s) (x : ℝ) : first (G.f S) x 0 = 0 :=
  zero_first (by simp [Graph.f]) (by simp [Graph.f])

theorem v_smooth (hv : ContDiffAt ℝ (j+1:ℕ) (slice V 0) (x,m)) :
    ContDiffAt ℝ j (fun z : Plane => deriv (V 0 z.1) z.2) (x,m) := by
  apply (Surface.partial_smooth hv).congr_of_eventuallyEq
  filter_upwards [hv.eventually (by simp)] with ⟨u,v⟩ hu
  exact (partial_eq (hu.differentiableAt (by simp))).deriv

def vertical (V : Surface ℝ) (e x : ℝ) := deriv (V e x)

theorem rate_derivative (hc : ContDiffAt ℝ 3 (slice (G.coeff S) 0) (x,m)) :
    deriv (G.h S 0 x) m = m^S.D.p *
      (((S.D.p:ℝ)+1)*deriv (G.coeff S 0 x) m + m*deriv (deriv (G.coeff S 0 x)) m) := by
  have hd : ContDiffAt ℝ 3 (G.coeff S 0 x) m :=
    hc.comp m (f := fun t => (x,t)) (by fun_prop)
  have hu := (cd_deriv (m := 1) hd (by norm_num)).differentiableAt one_ne_zero
  have he := ((hasDerivAt_id' m).pow (S.D.p+1)).fun_mul hu.hasDerivAt
  change deriv (fun t => ((fun z : ℝ => z)^(S.D.p+1)) t * deriv (G.coeff S 0 x) t) m = _
  rw [he.deriv,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem Germ.rate_bound (h : G.Germ S) :
    ∃ K > 0, ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), 0 ≤ z.2 →
      |deriv (G.h S 0 z.1) z.2| ≤ K*z.2^S.D.p := by
  have hd : ContDiffAt ℝ 2 (slice (vertical (G.coeff S)) 0) (S.D.P.b,0) :=
    v_smooth (j := 2) h.coefficient
  have hv := v_smooth (j := 1) (V := vertical (G.coeff S)) hd
  let f := fun z : Plane => ((S.D.p:ℝ)+1)*deriv (G.coeff S 0 z.1) z.2 +
    z.2*deriv (deriv (G.coeff S 0 z.1)) z.2
  have hc : ContinuousAt f (S.D.P.b,0) :=
    (continuousAt_const.mul hd.continuousAt).add (continuousAt_snd.mul hv.continuousAt)
  let K := |f (S.D.P.b,0)|+1
  have hk : |f (S.D.P.b,0)| < K := by unfold K; linarith
  refine ⟨K,(abs_nonneg _).trans_lt hk,?_⟩
  filter_upwards [hc.abs.eventually (gt_mem_nhds hk),h.coefficient.eventually (by simp)]
    with ⟨x,m⟩ hh hy hm
  rw [rate_derivative hy,abs_mul,abs_of_nonneg (pow_nonneg hm _),mul_comm]
  exact mul_le_mul_of_nonneg_right hh.le (pow_nonneg hm _)

theorem vanishing_of_bounds (hv : Expanded V 2 (S.D.P.b,0))
    (hz : ∀ᶠ x in 𝓝 S.D.P.b, V 0 x 0 = 0 ∧ first V x 0 = 0)
    (hb : ∃ K > 0, ∀ᶠ z in 𝓝 (S.D.P.b,(0:ℝ)), 0 ≤ z.2 →
      |deriv (V 0 z.1) z.2| ≤ K*z.2^S.D.p) :
    ∃ K > 0, Small fun r => ∀ᶠ x in 𝓝 S.D.P.b, Vanishing S V r K x := by
  obtain ⟨_,_,hw⟩ := hv
  obtain ⟨K,hK,hb⟩ := hb
  refine ⟨K,hK,?_⟩
  filter_upwards [ScaleLimit.pos,uniform_m ((slab_zero hw).and hb)] with r hr he
  filter_upwards [he,hz] with x hx hz
  have hi : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc_left (neg_nonpos.mpr hr.le)
  exact ⟨hK,hz.1,hz.2,fun _ hm => (hx _ (hi hm)).1.2.2.1,
    fun _ hm => (hx _ (hi hm)).1.2.1,fun _ hm => (hx _ (hi hm)).2 hm.1⟩

theorem Germ.vanish_h (h : G.Germ S) :
    ∃ K > 0, Small fun r => ∀ᶠ x in 𝓝 S.D.P.b, Vanishing S (G.h S) r K x := by
  obtain ⟨C,hC,_,_,hp⟩ := h.packet
  exact vanishing_of_bounds ⟨C,hC,hp.mono fun _ hw => hw.rate⟩
    (Eventually.of_forall fun x => ⟨G.h_zero S _ x,G.first_h_zero S x⟩) h.rate_bound

end Graph
end ReturnLaws
