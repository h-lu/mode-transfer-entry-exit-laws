module

public import Statement
public import Proofs.JetUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Commuting derivatives past a slowly varying matrix -/

open Asymptotics

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f f₁ : ℝ → ℝ → E} {g g₁ : ℝ → E} {p : ℝ → ℝ → F} {q : ℝ → F}
  {x a b : ℝ} {i j k : ℕ}
variable {B : ℝ → ℝ → E →L[ℝ] F} {A : ℝ → E →L[ℝ] F}

def jetRem (i : ℕ) (A : ℝ → E →L[ℝ] F) (g : ℝ → E) (x : ℝ) :=
  iteratedDeriv i (fun y => A y (g y)) x - A x (iteratedDeriv i g x)

theorem jetRem_step (ha : ContDiffAt ℝ (j+1:ℕ) A x) (hg : ContDiffAt ℝ (j+1:ℕ) g x) :
    jetRem (j+1) A g x =
    iteratedDeriv j (fun y => deriv A y (g y)) x + jetRem j A (deriv g) x := by
  let u := fun y => deriv A y (g y)
  let v := fun y => A y (deriv g y)
  have hd : deriv (fun y => A y (g y)) =ᶠ[𝓝 x] u + v := by
    filter_upwards [ha.eventually (by simp),hg.eventually (by simp)] with y ha' hg'
    exact ((ha'.differentiableAt (by simp)).hasDerivAt.clm_apply
      (hg'.differentiableAt (by simp)).hasDerivAt).deriv
  have hu : ContDiffAt ℝ j u x := (cd_deriv ha (by simp)).clm_apply (hg.of_le (by simp))
  have hv : ContDiffAt ℝ j v x := (ha.of_le (by simp)).clm_apply (cd_deriv hg (by simp))
  unfold jetRem
  rw [iteratedDeriv_succ',hd.iteratedDeriv_eq,iteratedDeriv_add hu hv,iteratedDeriv_succ',
    add_sub_assoc]

theorem JetClose.coeff (h : JetClose j f g x) (hi : i ≤ j) :
    JetClose 0 (fun e => iteratedDeriv i (f e)) (iteratedDeriv i g) x := by
  refine ⟨cd_iterated (h.model.of_le (by simpa using hi)),?_,?_⟩
  · exact h.regular.mono fun _ hz => cd_iterated (hz.of_le (by simpa using hi))
  · intro k hk
    simpa only [Nat.eq_zero_of_le_zero hk,iteratedDeriv_zero] using h.error i hi

theorem JetClose.add (h : JetClose j f g x) (h' : JetClose j f₁ g₁ x) :
    JetClose j (fun e y => f e y + f₁ e y) (fun y => g y + g₁ y) x :=
  (h.pair h').map (H := fun z => z.1 + z.2) (by fun_prop)


theorem JetClose.rem (hB : JetClose (j+1) B A x) (hf : JetClose j f g x)
    (hg : ContDiffAt ℝ (j+1:ℕ) g x)
    (hr : ∀ᶠ z in tube x, ContDiffAt ℝ (j+1:ℕ) (f z.1) z.2) :
    JetClose 0 (fun e => jetRem (j+1) (B e) (f e)) (jetRem (j+1) A g) x := by
  induction j generalizing f g with
  | zero =>
    have hh := (hB.diff.clm hf).coeff le_rfl
    refine hh.congr ?_ ?_
    · filter_upwards [hB.regular,hr] with z hz hy
      rw [jetRem_step hz hy]
      simp [jetRem]
    · filter_upwards [hB.model.eventually (by simp),hg.eventually (by simp)] with y hz hy
      rw [jetRem_step hz hy]
      simp [jetRem]
  | succ j ih =>
    have hh := (hB.diff.clm hf).coeff le_rfl
    have hd := ih (hB.mono (Nat.le_succ _)) hf.diff (cd_deriv hg (by simp))
      (hr.mono fun _ hz => cd_deriv hz (by simp))
    refine (hh.add hd).congr ?_ ?_
    · filter_upwards [hB.regular,hr] with z hz hy
      exact (jetRem_step hz hy).symm
    · filter_upwards [hB.model.eventually (by simp),hg.eventually (by simp)] with y hz hy
      exact (jetRem_step hz hy).symm

theorem JetClose.comm_zero (hB : JetClose (j+1) B A x) (hf : JetClose j f (fun _ => 0) x)
    (hr : ∀ᶠ z in tube x, ContDiffAt ℝ (j+1:ℕ) (f z.1) z.2) :
    (fun z => jetRem (j+1) (B z.1) (f z.1) z.2) =O[tube x] (fun z => z.1) := by
  have hh := (hB.rem hf contDiffAt_const hr).value
  have hz : jetRem (j+1) A (fun _ => 0) = fun _ => 0 := by
    ext
    simp [jetRem]
  simpa only [hz,sub_zero] using hh


theorem JetClose.clm_top (hB : JetClose (j+1) B A x) (hf : JetClose j f g x)
    (hg : ContDiffAt ℝ (j+1:ℕ) g x)
    (hr : ∀ᶠ z in tube x, ContDiffAt ℝ (j+1:ℕ) (f z.1) z.2)
    (hb : (fun z => iteratedDeriv (j+1) (f z.1) z.2) =O[tube x] (fun _ => (1:ℝ))) :
    (fun z => iteratedDeriv (j+1) (fun y => B z.1 y (f z.1 y)) z.2)
      =O[tube x] (fun _ => (1:ℝ)) := by
  have ha := hB.limit.isBigO_one ℝ
  have hu : (fun z => B z.1 z.2 (iteratedDeriv (j+1) (f z.1) z.2))
      =O[tube x] (fun _ => (1:ℝ)) := by
    have hh := ha.norm_left.mul hb.norm_left
    simp only [mul_one] at hh
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) hh
    filter_upwards with z
    rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact ContinuousLinearMap.le_opNorm _ _
  have h' := ((hB.rem hf hg hr).limit.isBigO_one ℝ).add hu
  simpa only [jetRem,sub_add_cancel] using h'

theorem iterated_pair (hg : ContDiffAt ℝ j g x) (hq : ContDiffAt ℝ j q x) :
    iteratedDeriv j (fun y => (g y,q y)) x =
      (iteratedDeriv j g x,iteratedDeriv j q x) := by
  induction j generalizing g q with
  | zero => simp
  | succ j ih =>
    have hd : deriv (fun y => (g y,q y)) =ᶠ[𝓝 x] fun y => (deriv g y,deriv q y) := by
      filter_upwards [hg.eventually (by simp),hq.eventually (by simp)] with y hg' hq'
      exact ((hg'.differentiableAt (by simp)).hasDerivAt.prodMk
        (hq'.differentiableAt (by simp)).hasDerivAt).deriv
    simp only [iteratedDeriv_succ',hd.iteratedDeriv_eq]
    exact ih (cd_deriv hg (by simp)) (cd_deriv hq (by simp))


theorem jet_div {h : ℝ × ℝ → E} (hh : h =O[tube x] (fun z => z.1)) (d : ℝ) :
    (fun z => (d/z.1) • h z) =O[tube x] (fun _ => (1:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := tube_bound hh
  refine IsBigO.of_bound (|d| * C) ?_
  filter_upwards [hb,tube_pos x] with z hz he
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos he,norm_one,mul_one]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ |d| / z.1)).trans
    (by field_simp; exact le_rfl)

end ReturnLaws
