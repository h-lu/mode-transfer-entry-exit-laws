module

public import Statement
public import Proofs.Isolated

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Evolution with the off-diagonal coupling removed -/

namespace Blocks
set_option synthInstance.maxHeartbeats 160000
variable {n k : ℕ} {a b s t x y e L M : ℝ} {D : Blocks n k}

def free (D : Blocks n k) (e t s : ℝ) := ∑ i, D.U e i t s

def generator (D : Blocks n k) (e x : ℝ) :=
  D.A e x - e • D.coupling x - D.topRate x • (1 : Op n)

namespace Bounded

theorem generator_pr (h : D.Bounded a b M L) (e : ℝ) (ht : t ∈ Icc a b) (i : Fin k) :
    D.generator e t * D.pr i = D.isolated e i t - D.gap i t • D.pr i := by
  have sub : D.gap i t • D.pr i = D.topRate t • D.pr i - D.rate i t • D.pr i :=
    sub_smul (D.topRate t) (D.rate i t) (D.pr i)
  rw [generator,sub_mul,D.split_coefficient,op_smul_mul,one_mul,sub,isolated,
    mul_add,add_mul,D.pr_J h ht i,mul_assoc (D.J t),pr_sq,op_mul_smul,op_smul_mul]
  abel

theorem dU (h : D.Bounded a b M L) (e : ℝ) (i : Fin k)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun u => D.U e i u s)
      ((1/e) • (D.generator e t * D.U e i t s)) (Icc a b) t := by
  have eq : D.generator e t * D.P e i t s =
      D.isolated e i t * D.P e i t s - D.gap i t • D.P e i t s := by
    calc
      _ = D.generator e t * D.pr i * D.P e i t s := by rw [mul_assoc,h.pr_P e i ht hs]
      _ = _ := by rw [h.generator_pr e ht i,sub_mul,op_smul_mul,h.pr_P e i ht hs]
  rw [U,op_mul_smul,eq]
  exact scaled_derivative (h.dP e i ht hs) (h.cGap i) ht hs

theorem dFree (h : D.Bounded a b M L) (e : ℝ)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun u => D.free e u s)
      ((1/e) • (D.generator e t * D.free e t s)) (Icc a b) t := by
  unfold free
  rw [Finset.mul_sum,Finset.smul_sum]
  exact HasDerivWithinAt.fun_sum (fun i _ => h.dU e i ht hs)

theorem self_free (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b) :
    D.free e s s = 1 := by simp only [free,fun i => h.self_U e i hs,sum_pr]

theorem U_free (h : D.Bounded a b M L) (e : ℝ) (i : Fin k)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    D.U e i t x * D.free e x s = D.U e i t s := by
  rw [free,Finset.mul_sum,Finset.sum_eq_single i]
  · exact h.chain_U e i ht hx hs
  · exact fun _ _ hj => off_U h e hj.symm hx hs t x
  · simp

theorem chain_free (h : D.Bounded a b M L) (e : ℝ)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    D.free e t x * D.free e x s = D.free e t s := by
  rw [free,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => h.U_free e i ht hx hs)

theorem cFree (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b) :
    ContinuousOn (fun x => D.free e x s) (Icc a b) :=
  fun _ hx => (h.dFree e hx hs).continuousWithinAt

theorem cFree_rev (h : D.Bounded a b M L) (e : ℝ) (ht : t ∈ Icc a b) :
    ContinuousOn (D.free e t) (Icc a b) :=
  continuousOn_finsetSum _ (fun i _ => h.cU_rev e i ht)

theorem dV (h : D.Bounded a b M L) (e : ℝ)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun u => D.V e u s)
      ((1/e) • ((D.A e t - D.topRate t • 1) * D.V e t s)) (Icc a b) t :=
  normEvol_forward (evolves_of_continuous (h.cA e) e) h.cTop ht hs

theorem self_V (h : D.Bounded a b M L) (e : ℝ) (hs : s ∈ Icc a b) :
    D.V e s s = 1 := by simp [V,normEvol,(evolves_of_continuous (h.cA e) e).self hs]

theorem chain_V (h : D.Bounded a b M L) (e : ℝ)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    D.V e t x * D.V e x s = D.V e t s :=
  normEvol_chain (evolves_of_continuous (h.cA e) e) h.cTop ht hx hs

end Bounded
end Blocks
end ReturnLaws
