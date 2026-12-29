module

public import Statement
public import Proofs.LateRun

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The divided residual in the rescaled amplitude coordinate -/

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

structure Response (G : Graph s) (S : Shot s) (V : Surface ℝ) (r T H K : ℝ) : Prop where
  channel : G.Channel S r T H
  vanish : ∀ x ∈ Icc S.left (S.D.X T), Vanishing S V r K x
  first_f : ∀ x ∈ Icc S.left (S.D.X T), ∀ m ∈ Icc (0:ℝ) r,
    ContinuousAt (lead (G.f S)) (x,m)
  expansion : ∃ ρ > 0, ∃ C > 0, Expansion V 2 S.left (S.D.X T) r ρ C

def liftedRate (G : Graph s) (S : Shot s) (V : Surface ℝ) (H x z : ℝ) :=
  G.divided S V x (z / multiplier H x) / multiplier H x

theorem lifted_value (G : Graph s) (S : Shot s) (V : Surface ℝ) (H x : ℝ) (g : ℝ → ℝ) :
    G.liftedRate S V H x (lifted H g x) = G.divided S V x (g x) / multiplier H x := by
  rw [liftedRate,lifted,mul_div_cancel_left₀ _ (mult_pos _ _).ne']

namespace Response
variable (h : G.Response S V r T H K)
include h

theorem pos : 0 < K :=
  (h.vanish _ (left_mem_Icc.mpr h.channel.total.le)).pos

theorem rates : G.Rates S V r T K :=
  ⟨h.channel.strip,fun _ hx => h.vanish _ (Icc_subset_Icc_left h.channel.left.le hx)⟩

theorem joint (hx : x ∈ Icc S.left (S.D.X T)) (hm : m ∈ Ioc (0:ℝ) r)
    (ha : G.branch S x ≤ m) :
    ContinuousAt (fun z : Plane => G.divided S V z.1 z.2) (x,m) :=
  Column.joint (h.channel.columns x hx) (h.channel.continuous x hx) (h.vanish x hx)
    (h.channel.lam x hx) hm ha

theorem lifted_bound :
    0 < K / (S.D.c/2) / multiplier H S.left :=
  div_pos (div_pos h.pos (half_pos h.channel.strip.shape.pos)) (mult_pos _ _)

theorem controlled (hx : x ∈ Icc S.left (S.D.X T))
    (hm : z/multiplier H x ∈ Ioc (0:ℝ) r) (ha : G.branch S x ≤ z/multiplier H x) :
    ControlledAt (G.liftedRate S V H) (K / (S.D.c/2) / multiplier H S.left) x z := by
  have hu : ContinuousAt (fun p : Plane => multiplier H p.1) (x,z) :=
    ((mult_cont H).comp continuous_fst).continuousAt
  have hD := (h.joint hx hm ha).tendsto.comp
    ((continuousAt_fst (p := (x,z))).prodMk_nhds (continuousAt_snd.div hu (mult_pos _ _).ne'))
  refine ⟨hD.div hu (mult_pos _ _).ne',?_⟩
  rw [liftedRate,abs_div,abs_of_pos (mult_pos H x)]
  exact div_le_div₀ (div_pos h.pos (half_pos h.channel.strip.shape.pos)).le
    ((h.channel.column hx).upper (h.vanish _ hx) hm ha) (mult_pos _ _)
    (mult_mono h.channel.pos hx.1)

theorem controlled_shot (he : G.Traverse S r T H e d t) (hx : x ∈ Icc S.left (S.D.X t)) :
    ControlledAt (G.liftedRate S V H) (K / (S.D.c/2) / multiplier H S.left) x
      (lifted H (S.m e d) x) := by
  apply h.controlled (he.within hx)
  · rw [lifted,mul_div_cancel_left₀ _ (mult_pos _ _).ne']
    exact Ioo_subset_Ioc_self (he.bounded _ hx)
  rw [lifted,mul_div_cancel_left₀ _ (mult_pos _ _).ne']
  exact (he.barrier hx).le

theorem controlled_limit (hr : G.Run S r T H ε d₀ τ t)
    (hz : z ∈ Ioc 0 (lifted H (G.level S) (S.D.X t))) :
    ControlledAt (G.liftedRate S V H) (K / (S.D.c/2) / multiplier H S.left)
      (stopAt (lifted H (G.branch S)) S.D.P.b (S.D.X t) z) z := by
  let x := stopAt (lifted H (G.branch S)) S.D.P.b (S.D.X t) z
  have hs := hr.parametric
  have hi := hs.stopped hz.1.le
  have hm : x ∈ Icc S.D.P.b (S.D.X T) := ⟨hi.1.1,hi.1.2.trans hr.upto.2⟩
  have h₀ := mult_pos H x
  have h₁ : G.branch S x * multiplier H x = min z (lifted H (G.branch S) (S.D.X t)) :=
    (mul_comm _ _).trans hi.2
  apply h.controlled (Icc_subset_Icc_left h.channel.left.le hm) _
    ((le_div_iff₀ h₀).mpr (h₁.trans_le (min_le_left _ _)))
  refine ⟨div_pos hz.1 h₀,?_⟩
  rcases le_total z (lifted H (G.branch S) (S.D.X t)) with hl|hl
  · rw [min_eq_left hl] at h₁
    have he := (eq_div_iff h₀.ne').mpr h₁
    rw [← he]
    exact (h.channel.strip.column _ hm).mem.2
  unfold x
  rw [hs.vertical hl]
  exact ((div_le_iff₀ (mult_pos _ _)).mpr (hz.2.trans_eq (mul_comm _ _))).trans
    (h.channel.strip.levels _ hr.upto).lt.le

def through (G : Graph s) (S : Shot s) (V : Surface ℝ) (H : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  G.liftedRate S V H x (lifted H g x) * deriv (lifted H g) x

theorem through_limit (hr : G.Run S r T H ε d₀ τ t) :
    Tendsto (fun i => ∫ x in S.left..S.D.X (τ i), through G S V H (S.m (ε i) (d₀ i)) x)
      atTop (𝓝 ((∫ x in S.D.P.b..S.D.X t, through G S V H (G.branch S) x) +
        ∫ z in lifted H (G.branch S) (S.D.X t)..lifted H (G.level S) (S.D.X t),
          G.liftedRate S V H (S.D.X t) z)) :=
  hr.parametric.integral h.lifted_bound.le
    (hr.trajectory.mono fun _ hi => fun _ hx => h.controlled_shot hi hx)
    (fun _ hz => h.controlled_limit hr hz)


omit h in
theorem through_eq (G : Graph s) (S : Shot s) (V : Surface ℝ) (H : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    through G S V H g x = G.divided S V x (g x) * (deriv g x + (H+1)*g x) := by
  rw [through,lifted_value,(lift_deriv H hg).deriv,← mul_assoc,div_mul_cancel₀ _ (mult_pos _ _).ne']

omit h in
theorem vertical (G : Graph s) (S : Shot s) (V : Surface ℝ) (H x : ℝ) :
    (∫ z in lifted H (G.branch S) x..lifted H (G.level S) x,
      G.liftedRate S V H x z) = G.U S V x (G.level S x) := by
  let E := multiplier H x
  have he : E ≠ 0 := (mult_pos _ _).ne'
  have hh := intervalIntegral.integral_comp_mul_left
    (a := G.branch S x) (b := G.level S x) (G.liftedRate S V H x) he
  have hv : (fun z => G.liftedRate S V H x (E*z)) = fun z => G.divided S V x z/E := by
    funext z
    exact lifted_value G S V H x (fun _ => z)
  rw [hv,intervalIntegral.integral_div,smul_eq_mul,div_eq_inv_mul] at hh
  exact (mul_left_cancel₀ (inv_ne_zero he) hh).symm

end Response
end Graph
end ReturnLaws
