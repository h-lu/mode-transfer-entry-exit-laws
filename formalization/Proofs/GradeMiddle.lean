module

public import Statement
public import Proofs.GradePair

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Polynomial control through every subinterval of the multiple crossing -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}

structure CoreSetup (G : Graded n g q) (k : ℕ) (a b R₀ C₀ C M K : ℝ) (S : Scale q) : Prop where
  phys : G.Physical k a b S
  err : G.Errors k a b C S
  cost : BlockCost n g C
  reg : G.Central k R₀ M S
  lives : MapsTo (S.x G.c) (Icc (-R₀) R₀) (Icc a b)
  margin : 0 < allowance g S.η ∧ allowance g S.η ≤ 1 ∧ S.η ≤ allowance g S.η ^ g
  ready : ∀ s t, Lyapunov.Ready (fun _ => G.coreStable) s t (S.η*S.α) K
  close : ∀ t ∈ Icc (-R₀) R₀, ∀ z : ℝ, |z| ≤ M+|C₀-1| →
    ‖G.coreAt k S t z - G.coreStable‖ ≤ Lyapunov.tolerance K
  control : Frozen.Control g (n-g) M K (C₀-1) S.η

def charge (g : ℕ) (C₀ η : ℝ) := (C₀-1)*allowance g η

theorem Short.core_setup (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hR : 0 < R₀)
    (hc : BlockCost n g C) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ M K, ∀ᶠ S in G.scales k ζ L, G.CoreSetup k a b R₀ C₀ C M K S := by
  obtain ⟨K,hK,hk⟩ := (hs.core_ready hr).exists
  obtain ⟨M,hm,hrg⟩ := ((eventually_ge_atTop (1:ℝ)).and (hs.central_bounds hr R₀)).exists
  filter_upwards [Frozen.control G.dim_pos (n-g) hm hK] with C₀ hC
  refine ⟨M,K,?_⟩
  have ht := Short.eta G hr
  filter_upwards [hs.physical hr,hs.errors hr hc,hrg,hs.center_small hr R₀ zero_lt_one,
    ht.eventually (allowance_margin g),hk,hs.core_close hr hR (M+|C₀-1|)
      (Lyapunov.tolerance_pos (zero_lt_one.trans_le hK)),ht.eventually hC]
    with S hp he hh hl hv hK' hcl hct
  exact ⟨hp,he,hc,hh,fun _ ht => (hl.2.2 _ ht).1,hv,hK',hcl,hct⟩

namespace CoreSetup
variable (hh : G.CoreSetup k a b R₀ C₀ C M K S)
include hh

theorem nearby (ht : t ∈ Icc (-R₀) R₀) :
    ‖G.lowerAt k S (G.costRate k S (charge g C₀ S.η) (S.x G.c t)) (S.x G.c t)
        - G.coreStable‖ ≤ Lyapunov.tolerance K := by
  rw [G.cost_eq k hh.phys.tiny.pos]
  refine hh.close t ht _ ((abs_add_le _ _).trans (add_le_add (hh.reg.rate _ ht) ?_))
  rw [charge,abs_mul,abs_of_pos hh.margin.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hh.margin.2.1

theorem system (hs : G.Short k a b) (hi : Icc u v ⊆ Icc (-R₀) R₀)
    (hz : G.Runs k S (G.costRate k S (charge g C₀ S.η)) u v Z) :
    Frozen.System (G.F (gradeOrder k) S S.e) (fun _ => G.coreStable)
      (fun t => G.lowerAt k S (G.costRate k S (charge g C₀ S.η) (S.x G.c t)) (S.x G.c t))
      (high g Z) (G.topError k S (G.mid S) Z)
      (low g Z) (G.bottomError k S (G.mid S) Z)
      u v S.η (S.η*S.α) (allowance g S.η) M K (C₀-1) := by
  refine ⟨fun _ ht => hh.reg.bound _ (hi ht),fun _ ht _ ht' =>
    hh.reg.lipschitz _ (hi ht) _ (hi ht'),?_,hh.ready u v,
    ⟨fun _ ht => hz.low hh.phys hs.subdim ht (hh.lives (hi ht)),
      fun _ ht => hh.nearby (hi ht)⟩,?_⟩
  · intro t ht
    exact hz.high hh.phys hs.subdim ht (hh.lives (hi ht))
      (G.cost_eq k hh.phys.tiny.pos (charge g C₀ S.η) t)
  intro t ht
  have h := hh.phys.tiny
  have hd : S.e^4 ≤ allowance g S.η^g :=
    (pow_le_of_le_one h.eps.le h.e_one (by decide : (4:ℕ) ≠ 0)).trans
      (h.e_eta.trans hh.margin.2.2)
  simp only [Frozen.size,topError,bottomError,residueAt,mid,high,low]
  exact (hh.err.project (hh.lives (hi ht)) (hs.weights_dilation h hh.cost) (Z t)).trans
    (mul_le_mul_of_nonneg_right hd (gauge_nonneg g _))


theorem gauge_discount (hs : G.Short k a b) (hi : Icc u v ⊆ Icc (-R₀) R₀) (huv : u ≤ v)
    (hz : G.Runs k S (G.costRate k S (charge g C₀ S.η)) u v Z) :
    Real.exp (-allowance g S.η*(v-u)/S.η)*gauge g (Z v) ≤ 1/S.η * gauge g (Z u) :=
by
  have h := hh.control _ _ _ (high g Z) _ (low g Z) _ u v _ huv (hh.system hs hi hz)
  simpa only [Frozen.size,gauge,high,low] using h

theorem gauge_inside (hs : G.Short k a b) (hi : Icc u v ⊆ Icc (-R₀) R₀)
    (huv : u ≤ v) (z : Vec n) :
    gauge g (G.inside k R₀ C₀ S v u z) ≤ 1/S.η * gauge g z := by
  have hx := hh.lives (hi (left_mem_Icc.mpr huv))
  have hy := hh.lives (hi (right_mem_Icc.mpr huv))
  have hv := hh.phys.run_carry hs.subdim (hh.phys.cost (charge g C₀ S.η)) hx
    (fun _ ht => hh.lives (hi ht)) z
  have hf := hh.gauge_discount hs hi huv hv
  rw [hh.phys.mid_initial hs.subdim hx,one_apply_eq_self] at hf
  rw [hh.phys.centered hx hy huv hi C₀,smul_apply,gauge_smul,abs_of_pos (Real.exp_pos _)]
  unfold charge at hf
  exact hf

theorem bound (hs : G.Short k a b) :
    OnPairs (-R₀) R₀ fun u v => ‖G.inside k R₀ C₀ S v u‖ ≤ C^2/S.e := by
  intro u hu v hv
  have h := hh.phys.tiny
  have he := h.eps
  have hc := hh.cost.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hh' := hh.gauge_inside hs (Icc_subset_Icc hu.1 hv.2) hv.1 z
  have hr := one_div_le_one_div_of_le he h.e_eta
  calc
    _ ≤ C * (1/S.e * (C * ‖z‖)) := (hh.cost.norm_le _).trans
      (mul_le_mul_of_nonneg_left (hh'.trans (mul_le_mul hr
        (hh.cost.gauge_le _) (gauge_nonneg g _) (by positivity))) hc.le)
    _ = _ := by ring

end CoreSetup

theorem Short.middle (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hR : 0 < R₀) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ C : ℝ in atTop, ∀ᶠ S in G.scales k ζ L,
      OnPairs (-R₀) R₀ fun u v => ‖G.inside k R₀ C₀ S v u‖ ≤ C/S.e := by
  obtain ⟨P,hP⟩ := (block_cost n g).exists
  filter_upwards [hs.core_setup hr hR hP] with C₀ hh
  obtain ⟨M,K,hk⟩ := hh
  filter_upwards [eventually_ge_atTop (P^2)] with C hc
  filter_upwards [hk] with S hS u hu v hv
  exact (hS.bound hs u hu v hv).trans (div_le_div_of_nonneg_right hc hS.phys.tiny.eps.le)

end Graded
end ReturnLaws

