module

public import Statement
public import Proofs.MiddleThrough
public import Proofs.EntryCompare
public import Proofs.UniformTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The first correction to the adjoint rate equals the transport in the given gauge -/

set_option synthInstance.maxHeartbeats 180000
namespace Adjoint
variable {n : ℕ} {A : Op n} {l b x e s t a γ : ℝ} {v : Vec n} {w u z : Row n}
    {i j k m : ℕ} {D T : DualSeries n} {B : ℝ → ℝ → Op n} {I : Set ℝ}
variable {V : ℝ → Vec n} {W : ℝ → Row n} {C r : ℝ}

theorem first_term (hd : HasDerivAt (B x) A 0) :
    term B D 0 1 x = deriv (D.row 0) x + (D.row 0 x).comp A := by
  have hh : HasDerivAt (residual B D 0 x)
      (deriv (D.row 0) x + (D.row 0 x).comp A) 0 := by
    have hv := (((hasDerivAt_id' (0:ℝ)).smul_const (deriv (D.row 0) x)).fun_add
      ((hasDerivAt_const (0:ℝ) (D.row 0 x)).clm_comp hd)).sub_const (D.α 0 x • D.row 0 x)
    unfold residual change
    simpa only [poly_base,one_smul,ContinuousLinearMap.zero_comp,zero_add] using hv
  rw [term,coeff,iteratedDerivWithin_one,hh.hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici (0:ℝ))]
  simp

namespace Formal
variable (h : Formal B V W D I)
include h

theorem unit_tangent (hx : x ∈ I) (hu : UniqueDiffOn ℝ I) :
    deriv (D.row 0) x (V x) + D.row 0 x (deriv V x) = 0 := by
  have hv := ((h.col.at_point hx).differentiableAt (by simp)).hasDerivAt
  have hl := (((h.rows 0).at_point hx).differentiableAt (by simp)).hasDerivAt
  have ht (x) (hx : x ∈ I) : D.row 0 x (V x) = 1 := by
    rw [(h.init _ hx).1,(h.spec _ hx).2.1.2.2]
  have hd := (hl.clm_apply hv).hasDerivWithinAt (s := I)
  exact ((hd.congr (f₁ := fun _ => (1:ℝ)) (fun _ hs => (ht _ hs).symm)
    (ht _ hx).symm).derivWithin (hu x hx)).symm.trans
      ((hasDerivWithinAt_const _ _ _).derivWithin (hu x hx))

theorem first_rate (hx : x ∈ I) (hu : UniqueDiffOn ℝ I) (hd : HasDerivAt (B x) A 0) :
    D.α 1 x = W x (A (V x)) - W x (deriv V x) := by
  have hh := h.unit_tangent hx hu
  rw [(h.init _ hx).1] at hh
  rw [(h.recurrence hx 0).2,updateRate,first_term hd,add_apply,ContinuousLinearMap.comp_apply,
    (h.init _ hx).1]
  linarith only [hh]

theorem nearby_regular (hx : x ∈ I) (k : ℕ) : ∀ᶠ y in 𝓝 x, Regular D k y := by
  have h₀ : ∀ᶠ y in 𝓝 x, ∀ j : Fin (k+1), ContDiffAt ℝ ∞ (D.row j) y :=
    eventually_all.mpr fun j => (h.rows j).eventually hx
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ j : Fin (k+1), ContDiffAt ℝ ∞ (D.α j) y :=
    eventually_all.mpr fun j => (h.rates j).eventually hx
  filter_upwards [h₀,h₁] with y hr hs
  exact ⟨fun j hj => hr ⟨j,Nat.lt_succ_of_le hj⟩,fun j hj => hs ⟨j,Nat.lt_succ_of_le hj⟩⟩

theorem error (hi : IsCompact I) (hb : ∀ x ∈ I, ∀ᶠ z in 𝓝 (x,(0:ℝ)),
    ContDiffAt ℝ ∞ (Function.uncurry B) z) (k : ℕ) :
    ∃ C > 0, Small fun e => ∀ x ∈ I, ‖residual B D k x e‖ ≤ C*e^(k+1) := by
  have hc (x) (hx : x ∈ I) : ∀ᶠ z in 𝓝 (x,(0:ℝ)),
      ContDiffAt ℝ ∞ (Function.uncurry (residual B D k)) z := by
    filter_upwards [hb x hx,continuousAt_fst.eventually (h.nearby_regular hx k)] with z hf hr
    exact hr.residual_cd hf
  obtain ⟨C,hC,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and (uniform_taylor hi hc k)).exists
  obtain ⟨r,hr,hh⟩ := (ScaleLimit.pos.and hg).exists
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with e he x hx
  have hv := hh x hx x (Metric.mem_ball_self hr) e he
  have hz : trunc k (fun j => coeff j (residual B D k x)) e = 0 := by
    unfold trunc
    apply Finset.sum_eq_zero
    intro j hj
    exact (congrArg (fun y : Row n => e^j • y)
      (h.cancel hx (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans (smul_zero _)
  rwa [hz,sub_zero] at hv
end Formal

end Adjoint
end ReturnLaws
