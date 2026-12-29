module

public import Statement
public import Proofs.SurfaceDivision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Division along the segment from the fixed central section -/

set_option synthInstance.maxHeartbeats 180000
namespace Taylor
open Surface
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {p : E} {c x y t : ℝ} {i j k : ℕ}

def segment (c : ℝ) (f : E × ℝ → ℝ) (p : E) (x : ℝ) :=
  ∀ y ∈ uIcc c x, ContDiffAt ℝ ∞ f (p,y)

def shift (c : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) := f (z.1,c+z.2)

def divide (c : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) := factor (shift c f) (z.1,z.2-c)

theorem segment.shifted (h : segment c f p x) (ht : t ∈ uIcc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (shift c f) (p,t*(x-c)) := by
  rw [uIcc_of_le zero_le_one] at ht
  have hh : c+t*(x-c) ∈ uIcc c x :=
    (convex_Icc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ht
  exact (h _ hh).comp (p,t*(x-c)) (f := fun z => (z.1,c+z.2)) (by fun_prop)

theorem segment.smooth (h : segment c f p x) : ContDiffAt ℝ ∞ (divide c f) (p,x) := by
  have hf : ContDiffAt ℝ ∞ (factor (shift c f)) (p,x-c) := by
    apply smooth_average (a := 0) (b := 1)
      (F := fun z : E × ℝ => fun t => partial₂ (shift c f) (z.1,t*z.2))
    intro t ht
    have hd : ContDiffAt ℝ ∞ (partial₂ (shift c f)) (p,t*(x-c)) :=
      ((h.shifted ht).fderiv_right (by simp)).clm_apply contDiffAt_const
    exact hd.comp ((p,x-c),t) (f := fun z => (z.1.1,z.2*z.1.2)) (by fun_prop)
  exact hf.comp (p,x) (f := fun z => (z.1,z.2-c)) (by fun_prop)

theorem segment.next (h : segment c f p x) : segment c (divide c f) p x :=
  fun _ hy => segment.smooth (fun z hz => h z (uIcc_subset_uIcc_left hy hz))

theorem segment.eq (h : segment c f p x) :
    f (p,x) = f (p,c) + (x-c) * divide c f (p,x) := by
  have he := factor_eq (m := x-c) (f := shift c f) (y := p)
    (fun t ht => (h.shifted ht).of_le (by simp))
  simpa only [divide,shift,add_sub_cancel,add_zero,smul_eq_mul,add_comm c (x-c),sub_add_cancel]
    using (eq_add_of_sub_eq' he.symm)


theorem divide_near (h : ContDiffAt ℝ ∞ f (p,c)) :
    (fun y => f (p,y) - f (p,c)) =ᶠ[𝓝 c] fun y => (y-c) * divide c f (p,y) := by
  have ht : Tendsto (fun y => (p,y-c)) (𝓝 c) (𝓝 (p,0)) := by
    simpa using (show ContinuousAt (fun y => (p,y-c)) c by fun_prop).tendsto
  have hs : ContDiffAt ℝ 1 (shift c f) (p,0) := by
    have hd : ContDiffAt ℝ 1 f (p,c+0) := by rw [add_zero]; exact h.of_le (by simp)
    exact hd.comp (p,0) (f := fun z => (z.1,c+z.2)) (by fun_prop)
  filter_upwards [ht.eventually (factor_near hs)] with y hy
  simpa only [divide,shift,add_comm c (y-c),sub_add_cancel,add_zero,smul_eq_mul] using hy.symm

def jet (c : ℝ) (f : E × ℝ → ℝ) (p : E) (i : ℕ) :=
  iteratedDeriv i (fun y => f (p,y)) c / (i.factorial:ℝ)

theorem jet_step (h : ContDiffAt ℝ ∞ f (p,c)) (i : ℕ) :
    jet c f p (i+1) = jet c (divide c f) p i := by
  have hd : ContDiffAt ℝ ∞ (fun y => f (p,y)) c :=
    h.comp c (f := fun y => (p,y)) (by fun_prop)
  have hc : segment c f p c := by simpa [segment] using h
  have hu : ContDiffAt ℝ ∞ (fun y => divide c f (p,y)) c :=
    hc.smooth.comp c (f := fun y => (p,y)) (by fun_prop)
  have he := (divide_near h).iteratedDeriv_eq (i+1)
  change iteratedDeriv (i+1) ((fun y => f (p,y)) - (fun _ => f (p,c))) c = _ at he
  rw [linear_factor_jet hu,iteratedDeriv_sub (hd.of_le (by simp)) contDiffAt_const,
    iteratedDeriv_const,ite_eq_right (Nat.succ_ne_zero _),sub_zero] at he
  rw [jet,jet,he,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp


def rem (c : ℝ) (f : E × ℝ → ℝ) : ℕ → E × ℝ → ℝ
  | 0 => f
  | j+1 => rem c (divide c f) j

theorem segment.rem_smooth (h : segment c f p x) (k : ℕ) :
    ContDiffAt ℝ ∞ (rem c f k) (p,x) := by
  induction k generalizing f with
  | zero => exact h _ right_mem_uIcc
  | succ k ih => exact ih h.next

theorem segment.expand (h : segment c f p x) (k : ℕ) :
    f (p,x) = ∑ i ∈ Finset.range k, (x-c)^i * jet c f p i +
      (x-c)^k * rem c f k (p,x) := by
  induction k generalizing f with
  | zero => simp [rem]
  | succ k ih =>
    have hh := h _ left_mem_uIcc
    rw [Finset.sum_range_succ',rem]
    simp_rw [jet_step hh,pow_succ',mul_assoc,← Finset.mul_sum]
    rw [show jet c f p 0 = f (p,c) by simp [jet],pow_zero,one_mul,add_comm _ (f (p,c)),
      add_assoc,← mul_add,← ih h.next]
    exact h.eq

theorem rem_zero (h : ∀ x, f (p,x) = 0) (k : ℕ) (c x : ℝ)
    (hf : segment c f p x) : rem c f k (p,x) = 0 := by
  by_cases he : x = c
  · subst x
    have hs (f : E × ℝ → ℝ) (hf : segment c f p c) :
        rem c f k (p,c) = jet c f p k := by
      induction k generalizing f with
      | zero => simp [jet,rem]
      | succ i ih => rw [rem,ih _ hf.next,jet_step (hf _ left_mem_uIcc)]
    rw [hs _ hf]
    simp [jet,h]
  have hh := hf.expand k
  simp [jet,h] at hh
  exact hh.resolve_left (fun hh => sub_ne_zero.mpr he hh.1)

end Taylor
end ReturnLaws
