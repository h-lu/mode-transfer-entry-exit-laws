module

public import Statement
public import Proofs.GradeCentralB
public import Proofs.JumpIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Differentiability between the two jumps and continuity at the jumps -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}

structure Segment (G : Graded n g q) (k : ℕ) (a b u v : ℝ) (S : Scale q) : Prop where
  phys : G.Physical k a b S
  subdim : g ≤ n
  span : u ≤ v
  lives : MapsTo (S.x G.c) (Icc u v) (Icc a b)

theorem Short.segment (hs : G.Short k a b) (hr : ScaleRange k ζ L) (hR : 0 < R) :
    ∀ᶠ S in G.scales k ζ L, G.Segment k a b (-R) R S := by
  filter_upwards [hs.physical hr,hs.center_small hr R zero_lt_one] with S hp hh
  exact ⟨hp,hs.subdim,neg_le_self hR.le,fun _ ht => (hh.2.2 _ ht).1⟩

def bare (G : Graded n g q) (k : ℕ) (S : Scale q) :=
  G.carry k S (G.rate (gradeOrder k) S) (G.mid S)

theorem scaledGen_add (G : Graded n g q) (hg : g ≤ n) (k : ℕ) (ha : 0 < S.α)
    (x r d : ℝ) :
    G.scaledGen k S x (r+S.α*d) = G.scaledGen k S x r - d • 1 := by
  rw [scaledGen,scaledGen,op_add_smul,← sub_sub,
    mul_sub _ (_ - _),sub_mul,op_mul_smul,op_smul_mul,mul_one,
    (G.central_valid hg ha).2,op_smul_sub,smul_smul,one_div,inv_mul_cancel_left₀ ha.ne']

namespace Segment
variable (h : G.Segment k a b u v S)
include h

theorem sub (hi : Icc s t ⊆ Icc u v) (hst : s ≤ t) :
    G.Segment k a b s t S := ⟨h.phys,h.subdim,hst,fun _ hx => h.lives (hi hx)⟩

theorem bare_deriv (ht : t ∈ Icc u v) :
    HasDerivWithinAt (fun x => G.bare k S x u)
      ((1/S.η) • (G.scaledGen k S (S.x G.c t) (G.rate (gradeOrder k) S (S.x G.c t)) *
        G.bare k S t u)) (Icc u v) t := by
  unfold bare
  apply deriv_columns
  intro z
  rw [smul_apply,mul_apply_eq_comp]
  have hd := h.phys.run_carry (s := u) (u := u) (v := v) h.subdim h.phys.rate
    (h.lives (left_mem_Icc.mpr h.span)) h.lives z t ht
  dsimp only at hd
  exact hd

theorem bare_cont : ContinuousOn (fun t => G.bare k S t u) (Icc u v) :=
  fun _ ht => (h.bare_deriv ht).continuousWithinAt

theorem inside_eq (R₀ C₀ : ℝ) (ht : t ∈ Icc u v) :
    G.inside k R₀ C₀ S t u = bumpDiscount g R₀ C₀ S.η u t • G.bare k S t u := by
  have ha := h.phys.tiny.pos
  have hi := (h.phys.rate.mono
    (Icc_subset_Icc (h.lives (left_mem_Icc.mpr h.span)).1 (h.lives ht).2)).intervalIntegrable_of_Icc
      (μ := volume) ((x_mono ha _).monotone ht.1)
  rw [inside,bare,carry,carry,← Vplus,Vplus_eq ha hi,t_x ha,t_x ha,
    op_mul_smul,op_smul_mul,bumpDiscount]

theorem inside_cont (R₀ C₀ : ℝ) :
    ContinuousOn (fun t => G.inside k R₀ C₀ S t u) (Icc u v) :=
  ((bump_discount_cont h.span g R₀ C₀ S.η).smul h.bare_cont).congr
    (fun _ ht => h.inside_eq R₀ C₀ ht)

theorem inside_start (R₀ C₀ : ℝ) : G.inside k R₀ C₀ S u u = 1 :=
  h.phys.mid_initial h.subdim (h.lives (left_mem_Icc.mpr h.span)) _


omit h in
theorem adjust (A B : Op n) (d r η : ℝ) :
    d • ((1/η) • (A*B)) + (-r/η*d) • B = (1/η) • ((A-r • 1) * (d • B)) := by
  rw [op_mul_smul,sub_mul,op_smul_mul,one_mul,op_smul_sub,op_smul_sub]
  simp only [smul_smul]
  rw [mul_comm d (1/η),show -r/η*d = -(1/η*(d*r)) by ring,
    show -(1/η*(d*r)) • B = -((1/η*(d*r)) • B) from neg_smul (1/η*(d*r)) B,
    sub_eq_add_neg]

theorem inside_deriv (C₀ : ℝ) (ht : t ∈ Icc u v) (hj : |t| ≠ R₀) :
    HasDerivWithinAt (fun x => G.inside k R₀ C₀ S x u)
      ((1/S.η) • ((G.centralB k R₀ C₀ S t + G.stable S) *
        G.inside k R₀ C₀ S t u)) (Icc u v) t := by
  have hd := (bump_deriv hj g C₀ S.η u).hasDerivWithinAt.fun_smul (h.bare_deriv ht)
  apply (hd.congr (fun _ hx => h.inside_eq R₀ C₀ hx) (h.inside_eq R₀ C₀ ht)).congr_deriv
  have ha := h.phys.tiny.pos
  rw [G.centralB_eq h.subdim k R₀ C₀ ha,sub_add_cancel,h.inside_eq R₀ C₀ ht,
    G.plus_eq k R₀ C₀ ha]
  dsimp only
  rw [t_x ha,scaledGen_add _ h.subdim _ ha]
  exact adjust _ _ _ _ _

theorem variable_int (R₀ C₀ : ℝ) :
    IntervalIntegrable (G.centralB k R₀ C₀ S) volume u v := by
  have hi : IntervalIntegrable (fun t => G.gen k S (S.x G.c t)) volume u v := by
    refine ContinuousOn.intervalIntegrable_of_Icc h.span ?_
    intro t ht
    simp_rw [gen_eq]
    have hC := ((h.phys.regular _ (h.lives ht)).full_smooth.continuousAt.comp
      (x := t) (f := fun t => (S.ξ,S.e,S.x G.c t)) (by unfold Scale.x; fun_prop)).continuousWithinAt (s := Icc u v)
    simp only [Function.comp_def] at hC
    exact hC
  have hr : IntervalIntegrable (fun t => G.plusRate k R₀ C₀ S (S.x G.c t)) volume u v := by
    simp_rw [G.plus_eq k R₀ C₀ h.phys.tiny.pos,t_x h.phys.tiny.pos]
    refine IntervalIntegrable.add ?_ ((bump_integrable g R₀ C₀ S.η u v continuous_id).const_mul S.α)
    exact (h.phys.rate.comp (f := S.x G.c) (by unfold Scale.x; fun_prop)
      h.lives).intervalIntegrable_of_Icc h.span
  have h₀ := hi.sub (hr.smul_continuousOn (continuousOn_const (c := (1:Op n))))
  simp_rw [show G.centralB k R₀ C₀ S = fun t =>
    G.scaledGen k S (S.x G.c t) (G.plusRate k R₀ C₀ S (S.x G.c t)) - G.stable S from
    funext (G.centralB_eq h.subdim k R₀ C₀ h.phys.tiny.pos)]
  simp only [scaledGen]
  have hI := (((h₀.const_mul (liftOp n (G.weights S.α).inverse)).mul_const (G.centralD S.α)).continuousOn_smul
    (continuousOn_const (c := 1/S.α))).sub (intervalIntegrable_const (c := G.stable S))
  convert hI using 1

end Segment
end Graded
end ReturnLaws

