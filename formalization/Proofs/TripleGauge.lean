module

public import Statement
public import Proofs.TripleSeries

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A scalar gauge for each ordered coefficient -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

theorem off (hB : Coupled B) (d : ℝ) : (system B d).OffDiag := by
  intro x
  refine ⟨rfl,fun i => ?_⟩
  ext z j
  by_cases hi : j = i
  · subst j
    change (system B d).pr i (B ((system B d).pr i z)) i = 0
    rw [Blocks.pr_apply,ite_eq_left (show (system B d).label i = i by rfl),
      mat_apply,Matrix.mulVec_apply,dotProduct]
    simp [system,hB i]
  · simp [system,hi]

theorem free_apply (hB : Coupled B) (d e t s : ℝ) (w : Vec 3) (i : Fin 3) :
    (system B d).free e t s w i = discount ((system B d).gap i) e t s * w i := by
  rw [Blocks.free,Fin.sum_univ_three,(off hB d).discount,(off hB d).discount,(off hB d).discount]
  fin_cases i <;> simp [system]

def F (d : ℝ) (i : Fin 3) (x : ℝ) :=
  - (x+2) + if i = 0 then 0 else if i = 1 then (x+1)^2/2 + d*(x+1) else (x+1)^2

@[simp] theorem F₀ (d x : ℝ) : F d 0 x = -(x+2) := by simp [F]
@[simp] theorem F₁ (d x : ℝ) : F d 1 x = -(x+2)+(x+1)^2/2 + d*(x+1) := by
  simp [F]; ring
@[simp] theorem F₂ (d x : ℝ) : F d 2 x = x^2+x-1 := by simp [F]; ring

theorem integral_rate (B : Op 3) (d s t : ℝ) (i : Fin 3) :
    (∫ x in s..t, (system B d).rate i x) = F d i t - F d i s := by
  fin_cases i
  · simp [intervalIntegral.integral_const]; ring
  · simp only [Fin.reduceFinMk,rate₁,F₁]
    rw [intervalIntegral.integral_add (f := fun t => t) (continuous_id.intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,integral_id]
    ring
  · simp only [Fin.reduceFinMk,rate₂,F₂]
    rw [intervalIntegral.integral_add (f := fun t => 2*t)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,integral_id]
    ring


def gauge (e d : ℝ) (i : Fin 3) (x : ℝ) := Real.exp ((F d i x - S d x)/e)

def weight (e d : ℝ) (i j : Fin 3) (x : ℝ) := Real.exp ((F d j x - F d i x)/e)

theorem gauge_mul (B : Op 3) (e d : ℝ) (i j : Fin 3) (s t : ℝ) :
    discount ((system B d).gap i) e t s * gauge e d j s =
      gauge e d i t * weight e d i j s := by
  have ct := top_cont B d
  have cr := (rate_smooth B d i 0).continuous
  unfold discount Blocks.gap gauge weight S
  rw [← Real.exp_add,← Real.exp_add,
    intervalIntegral.integral_sub (ct.intervalIntegrable _ _) (cr.intervalIntegrable _ _),
    integral_rate,top_same,← intervalIntegral.integral_add_adjacent_intervals
      ((top_cont 0 d).intervalIntegrable (-2) s) ((top_cont 0 d).intervalIntegrable s t)]
  congr 1
  ring

theorem gauge_end (hd : |d| ≤ 1/4) (hv : b 0 < v) (e : ℝ) :
    gauge e d 2 v = Real.exp (-((max d 0)^2)/e) := by
  rw [gauge,F₂,S_terminal hd (terminal_lt hv).le,sub_add_cancel_left]

def step (e d : ℝ) (i j : Fin 3) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in (-2)..x, weight e d i j t * f t

def path (B : Op 3) (e d : ℝ) : ℕ → Fin 3 → ℝ → ℝ
  | 0, i, _ => if i = 0 then 1 else 0
  | p+1, i, x => ∑ j, mat B i j * step e d i j (path B e d p j) x

theorem F_cont (i : Fin 3) : Continuous (fun z : ℝ × ℝ => F z.1 i z.2) := by
  unfold F
  split_ifs <;> fun_prop

theorem weight_cont (e : ℝ) (i j : Fin 3) :
    Continuous (fun z : ℝ × ℝ => weight e z.1 i j z.2) :=
  (((F_cont j).sub (F_cont i)).div_const _).rexp

theorem path_cont (B : Op 3) (e : ℝ) (p : ℕ) (i : Fin 3) :
    Continuous (fun z : ℝ × ℝ => path B e z.1 p i z.2) := by
  induction p generalizing i with
  | zero => simp only [path]; exact continuous_const
  | succ p ih =>
    simp only [path]
    apply continuous_finsetSum
    intro j _
    apply continuous_const.mul
    have cf : Continuous (Function.uncurry (fun d t => weight e d i j t * path B e d p j t)) :=
      (weight_cont e i j).mul (ih j)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := -2) (μ := volume) (f := fun (z : ℝ × ℝ) t =>
        weight e z.1 i j t * path B e z.1 p j t)
      (cf.comp ((continuous_fst.fst).prodMk continuous_snd)) continuous_snd

theorem path_x_cont (B : Op 3) (e d : ℝ) (p : ℕ) (i : Fin 3) :
    Continuous (path B e d p i) :=
  (path_cont B e p i).comp (continuous_const.prodMk continuous_id)


set_option synthInstance.maxHeartbeats 160000 in
theorem coeff_eq (hB : Coupled B) (hv : v ≤ 0.64) (hd : |d| ≤ 1/4)
    (e : ℝ) (p : ℕ) (i : Fin 3) (ht : t ∈ Icc (-2) v) :
    coeff B e d p i t = gauge e d i t * path B e d p i t := by
  have h := bounded B hv hd
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  induction p generalizing i t with
  | zero =>
    rw [coeff,Blocks.M_zero,free_apply hB,path]
    have hi : input i = if i = 0 then 1 else 0 := coord_axis _ _
    rw [hi]
    by_cases he : i = 0
    · subst i
      have hg := gauge_mul B e d 0 0 (-2) t
      simpa [gauge,weight,S] using hg
    · simp [he]
  | succ p ih =>
    let D := system B d
    let G := fun x => D.free e t x * D.coupling x * D.M e p x (-2)
    have ci : IntervalIntegrable G volume (-2) t :=
      cII (((h.cFree_rev e ht).mul h.cCoupling).mul (h.cM e ha p)) ha ht
    have cw (j : Fin 3) : Continuous (weight e d i j) :=
      (weight_cont e i j).comp (continuous_const.prodMk continuous_id)
    rw [coeff,h.M_succ e ha ht p,path,Finset.mul_sum]
    change observe i input (∫ x in (-2)..t, G x) = _
    rw [← (observe i input).intervalIntegral_comp_comm ci]
    simp_rw [step,← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro x hx
      have hx' := uIcc_subset_Icc ha ht hx
      change D.free e t x (D.coupling x (D.M e p x (-2) input)) i = _
      unfold D
      rw [free_apply hB,(off hB d).coupling]
      change _ * B _ i = _
      rw [mat_apply B,Matrix.mulVec_apply,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ * (mat B i j * coeff B e d p j x) = _
      rw [ih j hx']
      have he := gauge_mul B e d i j x t
      linear_combination mat B i j * path B e d p j x * he
    · intro j _
      exact (((cw j).mul (path_x_cont B e d p j)).intervalIntegrable _ _).const_mul
        (mat B i j) |>.const_mul _

end Triple
end ReturnLaws
