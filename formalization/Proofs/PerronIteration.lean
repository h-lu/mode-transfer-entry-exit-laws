module

public import Statement
public import Proofs.PerronCut
public import Proofs.PerronDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Weighted estimates for the Picard iterates of the nonlinear source -/

set_option synthInstance.maxHeartbeats 180000
namespace Perron
variable {n k j i : ℕ} {x e a b r t s ν C D R L M ε σ c d : ℝ}
    {B : Op n} {v : Vec n} {w : Row n}
variable {H : Split n} {f g : ℝ → Vec n}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Data := (ℝ × ℝ) × ℝ
abbrev Space (n : ℕ) := (ℝ × ℝ) × Vec n

def lift (n : ℕ) := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Vec n)

theorem lift_le (n) : ‖lift n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  simp [lift,Prod.norm_def]

namespace Split

def state (H : Split n) (a : Data) (f : ℝ → Vec n) (t : ℝ) : Space n :=
  ((a.1.1-t*a.1.2,a.1.2),a.2 • H.v + H.past f t)

def seed (H : Split n) (t : ℝ) : Data →L[ℝ] Space n :=
  let X := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let E := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp X
  let M := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp X - t • E).prod E).prod (M.smulRight H.v)

theorem state_eq (H : Split n) (a : Data) (f : ℝ → Vec n) (t : ℝ) :
    H.state a f t = H.seed t a + lift n (H.past f t) := by
  change ((a.1.1-t*a.1.2,a.1.2),a.2 • H.v + H.past f t) =
    ((a.1.1-t*a.1.2,a.1.2)+0,a.2 • H.v + H.past f t)
  rw [add_zero]

theorem seed_norm (H : Split n) (ht : 0 ≤ t) : ‖H.seed t‖ ≤ 1+t := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hx : ‖z.1.1‖ ≤ ‖z‖ := (norm_fst_le _).trans (norm_fst_le _)
  have he : ‖z.1.2‖ ≤ ‖z‖ := (norm_snd_le _).trans (norm_fst_le _)
  have hz := norm_snd_le z
  change ‖((z.1.1-t*z.1.2,z.1.2),z.2 • H.v)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,norm_smul,vnorm,mul_one]
  rw [add_mul,one_mul]
  have hh := mul_nonneg ht (norm_nonneg z)
  refine max_le (max_le ?_ (by linarith)) (by linarith)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Real.norm_of_nonneg ht]
  exact add_le_add hx (mul_le_mul_of_nonneg_left he ht)

def size (ν : ℝ) := 2*(1+1/ν)
theorem size_pos (hp : 0 < ν) : 0 < size ν := by unfold size; positivity

theorem seed_slope (H : Split n) (hp : 0 < ν) (ht : 0 ≤ t) (hj : 1 ≤ j) (a : Data) :
    ‖iteratedFDeriv ℝ j (H.seed t) a‖ ≤ (size ν * Real.exp (ν*t))^j / 2 := by
  have hs := size_pos hp
  rcases j with _|j
  · omega
  rcases j with _|j
  · rw [pow_one,norm_iteratedFDeriv_one,ContinuousLinearMap.fderiv]
    apply (H.seed_norm ht).trans
    have he := Real.add_one_le_exp (ν*t)
    have h₁ := Real.one_le_exp_iff.mpr (mul_nonneg hp.le ht)
    have h₂ : t ≤ 1/ν*Real.exp (ν*t) := by
      rw [one_div,le_inv_mul_iff₀ hp]; linarith
    unfold size
    linarith
  rw [← norm_iteratedFDeriv_fderiv,show (fderiv ℝ (H.seed t)) = (fun _ => H.seed t)
    from funext fun _ => (H.seed t).fderiv,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
  positivity

end Split


structure Scheme (n : ℕ) where
  H : Split n
  k : ℕ
  ν : ℝ
  C : ℝ
  ε : ℝ
  R : Space n → Vec n
  margin : H.Margin k ν C
  positive : 0 < ε
  tiny : Tiny R k ε
  small : gain ν C * (k.factorial * ε) ≤ 1/2

namespace Scheme
open Split
variable (F : Scheme n)

def cost (j : ℕ) := j.factorial * F.ε * (size F.ν)^j

theorem cost_pos (j) : 0 < F.cost j := by
  have hp := F.positive
  have hs := size_pos F.margin.pos
  unfold cost; positivity

theorem factor (hj : j ≤ F.k) : gain F.ν F.C * (j.factorial * F.ε) ≤ 1/2 := by
  apply le_trans _ F.small
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) F.positive.le)
    F.margin.gain_pos.le

theorem contract : gain F.ν F.C * F.ε ≤ 1/2 := by
  simpa using F.factor (Nat.zero_le F.k)

theorem cost_bound (hj : 1 ≤ j) (hk : j ≤ F.k) (t : ℝ) :
    gain F.ν F.C * F.cost j * weight F.ν j t ≤ (size F.ν * Real.exp (F.ν*t))^j / 2 := by
  rw [cost,weight_pow hj,mul_pow,← mul_assoc, mul_assoc (gain _ _ * _),← mul_pow]
  have hs := size_pos F.margin.pos
  linarith only [mul_le_mul_of_nonneg_right (F.factor hk)
    (show 0 ≤ (size F.ν * Real.exp (F.ν*t))^j by positivity)]

structure Regular (p : Data → ℝ → Vec n) : Prop where
  cont : ∀ a, ContinuousOn (p a) (Ici 0)
  cd : ∀ t ≥ 0, ContDiff ℝ F.k (fun a => p a t)
  norm : ∀ j ≤ F.k, ∀ t ≥ 0, ∀ a,
    ‖iteratedFDeriv ℝ j (fun a => p a t) a‖ ≤ F.cost j * weight F.ν j t

def step (a : Data) (p : ℝ → Vec n) (t : ℝ) := F.R (F.H.state a p t)

def iterate : ℕ → Data → ℝ → Vec n
  | 0 => fun _ _ => 0
  | i+1 => fun a => F.step a (iterate i a)

variable {F} {p : Data → ℝ → Vec n}

theorem Regular.load (h : F.Regular p) (a) : Load (p a) F.ν F.ε := by
  refine ⟨F.positive.le,h.cont a,fun t ht => ?_⟩
  simpa [norm_iteratedFDeriv_zero,cost] using h.norm 0 (Nat.zero_le _) t ht a

theorem Regular.state (h : F.Regular p) (ht : 0 ≤ t) :
    ContDiff ℝ F.k (fun a => F.H.state a (p a) t) ∧ ∀ j, 1 ≤ j → j ≤ F.k → ∀ a,
      ‖iteratedFDeriv ℝ j (fun a => F.H.state a (p a) t) a‖ ≤
        (size F.ν * Real.exp (F.ν*t))^j := by
  let q := fun a => F.H.past (p a) t
  have hg := F.margin.smooth (p := fun t a => p a t) h.cont h.cd
    (J := F.cost) (fun j _ => (F.cost_pos j).le) h.norm t
  have hd : ContDiff ℝ F.k q := hg.1
  have he : (fun a => F.H.state a (p a) t) = ⇑(F.H.seed t) + (⇑(lift n) ∘ q) :=
    funext fun _ => F.H.state_eq _ _ _
  rw [he]
  have hf : ContDiff ℝ F.k (⇑(lift n) ∘ q) := (lift n).contDiff.comp hd
  refine ⟨(F.H.seed t).contDiff.add hf,?_⟩
  intro j hj hk a
  have hk' : (j:ℕ∞ω) ≤ F.k := by exact_mod_cast hk
  rw [iteratedFDeriv_add_apply (F.H.seed t).contDiff.contDiffAt (hf.of_le hk').contDiffAt]
  apply (norm_add_le _ _).trans
  have h₁ := F.H.seed_slope F.margin.pos ht hj a
  have h₂ := ((lift n).norm_iteratedFDeriv_comp_left (x := a) hd.contDiffAt hk').trans
    ((mul_le_of_le_one_left (norm_nonneg _) (lift_le _)).trans
      ((hg.2 j hk a).trans (F.cost_bound hj hk t)))
  linarith only [h₁,h₂]


theorem state_cont {a : Data} (h : Load f F.ν D) :
    ContinuousOn (F.H.state a f) (Ici 0) :=
  ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).prodMk
    continuousOn_const).prodMk (continuousOn_const.add (F.margin.continuous h))

theorem step_load (a : Data) (h : Load f F.ν D) : Load (F.step a f) F.ν F.ε :=
  Load.of_bounded F.margin.pos F.positive.le
    (F.tiny.smooth.continuous.comp_continuousOn (state_cont h)) (fun _ _ => F.tiny.value _)

theorem Regular.next (h : F.Regular p) : F.Regular (fun a => F.step a (p a)) := by
  refine ⟨fun a => (step_load a (h.load a)).cont,fun t ht =>
    (F.tiny.smooth.of_le (by simp)).comp (h.state ht).1,?_⟩
  intro j hj t ht a
  have hh := F.tiny.comp (h.state ht).1 (h.state ht).2 hj a
  rcases j with _|j
  · rw [cost,pow_zero,mul_one]
    rw [pow_zero,mul_one] at hh
    have hn : 0 < (0:ℕ).factorial * F.ε := by simpa using F.positive
    exact hh.trans (le_mul_of_one_le_right hn.le (one_le_weight F.margin.pos ht _))
  rw [cost,weight_pow (by omega : 1 ≤ j+1),mul_assoc _ ((size _) ^ _),← mul_pow]
  exact hh

theorem regular (F : Scheme n) (i) : F.Regular (F.iterate i) := by
  induction i with
  | zero =>
    rw [iterate]
    refine ⟨fun _ => continuousOn_const,fun _ _ => contDiff_const,?_⟩
    intro j _ t _ _
    rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (F.cost_pos j).le (weight_pos _ _ _).le
  | succ i ih => rw [iterate]; exact ih.next

end Scheme
end Perron
end ReturnLaws
