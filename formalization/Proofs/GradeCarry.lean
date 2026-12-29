module

public import Statement
public import Proofs.GradeFlow
public import Proofs.GradeRenormalize

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Normalized transfer in scaled coordinates and exact changes of normalization -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}

def into (G : Graded n g q) (k : ℕ) (S : Scale q) (D : Op g) (t : ℝ) :=
  G.frame k S (S.x G.c t) * liftOp n D

def outOf (G : Graded n g q) (k : ℕ) (S : Scale q) (D : Op g) (t : ℝ) :=
  liftOp n D.inverse * (G.frame k S (S.x G.c t)).inverse

def carry (G : Graded n g q) (k : ℕ) (S : Scale q) (f : ℝ → ℝ) (T : ℝ → Op g)
    (t s : ℝ) :=
  G.outOf k S (T t) t * G.V S f (S.x G.c t) (S.x G.c s) * G.into k S (T s) s

def costRate (G : Graded n g q) (k : ℕ) (S : Scale q) (r x : ℝ) :=
  G.rate (gradeOrder k) S x + S.α*r

def mid (G : Graded n g q) (S : Scale q) (_t : ℝ) := G.weights S.α

def inside (G : Graded n g q) (k : ℕ) (R₀ C₀ : ℝ) (S : Scale q) :=
  G.carry k S (G.plusRate k R₀ C₀ S) (G.mid S)

def outside (G : Graded n g q) (k : ℕ) (S : Scale q) :=
  G.carry k S (G.rate (gradeOrder k) S) (G.tailScale S)

theorem cost_eq (G : Graded n g q) (k : ℕ) (ha : 0 < S.α) (r t : ℝ) :
    G.costRate k S r (S.x G.c t) =
      G.lc + S.α * (G.f (gradeOrder k) S S.e t + r) := by
  rw [costRate,rate_eq _ ha,t_x ha,mul_add,add_assoc]

theorem Physical.cost (hp : G.Physical k a b S) (r : ℝ) :
    ContinuousOn (G.costRate k S r) (Icc a b) := hp.rate.add continuousOn_const

theorem Physical.chart (hp : G.Physical k a b S) (hg : g ≤ n) (ht : S.x G.c t ∈ Icc a b)
    (hd : InversePair D₁ D₁.inverse) :
    InversePair (G.into k S D₁ t) (G.outOf k S D₁ t) :=
  (hp.inv ht).prod (lift_valid hg hd)

theorem Physical.restore (hp : G.Physical k a b S) (hg : g ≤ n)
    (ht : S.x G.c t ∈ Icc a b) (hs : S.x G.c s ∈ Icc a b)
    (hdt : InversePair (T t) (T t).inverse) (hds : InversePair (T s) (T s).inverse) (f : ℝ → ℝ) :
    G.V S f (S.x G.c t) (S.x G.c s) = G.into k S (T t) t *
      G.carry k S f T t s * G.outOf k S (T s) s := by
  rw [carry,← mul_assoc _ _ (G.into _ _ _ _),← mul_assoc,(hp.chart hg ht hdt).1,one_mul,
    mul_assoc,(hp.chart hg hs hds).1,mul_one]

theorem Physical.carry_chain (hp : G.Physical k a b S) (hg : g ≤ n) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (ht : S.x G.c t ∈ Icc a b)
    (hu : S.x G.c u ∈ Icc a b) (hs : S.x G.c s ∈ Icc a b)
    (hd : InversePair (T u) (T u).inverse) :
    G.carry k S f T t u * G.carry k S f T u s = G.carry k S f T t s := by
  rw [carry,carry,carry,← mul_assoc,← mul_assoc,
    mul_assoc _ (G.into _ _ _ _),(hp.chart hg hu hd).1,mul_one,
    mul_assoc (G.outOf _ _ _ _) (G.V _ _ _ _),V,rate_chain hp.evolves hab hf ht hu hs]

theorem carry_path (G : Graded n g q) (k : ℕ) (S : Scale q) (f : ℝ → ℝ) (T : ℝ → Op g)
    (t s : ℝ) (z : Vec n) :
    G.carry k S f T t s z = liftOp n (T t).inverse
      (G.path k S f s (G.into k S (T s) s z) t) := by
  simp only [carry,outOf,path,mul_apply_eq_comp]

theorem Physical.initial (hp : G.Physical k a b S) (hg : g ≤ n) (hs : S.x G.c s ∈ Icc a b)
    (hd : InversePair (T s) (T s).inverse) (f : ℝ → ℝ) :
    G.carry k S f T s s = 1 := by
  rw [carry,V,normEvol,intervalIntegral.integral_same,neg_zero,zero_div,Real.exp_zero,
    one_smul,hp.evolves.self hs,mul_one,(hp.chart hg hs hd).2]


theorem bump_constant (hst : s ≤ t) (hb : ∀ z ∈ Ioo s t, bump g R C η z = r) :
    (∫ z in s..t, bump g R C η z) = (t-s)*r := by
  have hn : ∀ᵐ z : ℝ ∂volume, z ≠ t := by
    rw [ae_iff]
    simp
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hn] with z hz hz'
  rw [uIoc_of_le hst] at hz'
  exact hb z ⟨hz'.1,lt_of_le_of_ne hz'.2 hz⟩

theorem Physical.replace_rate (hp : G.Physical k a b S)
    (hs : S.x G.c s ∈ Icc a b) (ht : S.x G.c t ∈ Icc a b) (hst : s ≤ t)
    (hb : ∀ y ∈ Ioo s t, bump g R C S.η y = d) (r : ℝ) :
    G.Vplus k R C S (S.x G.c t) (S.x G.c s) =
      Real.exp ((r-d)*(t-s)/S.η) • G.V S (G.costRate k S r) (S.x G.c t) (S.x G.c s) := by
  have ha := hp.tiny.pos
  have hi := (hp.rate.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ((x_mono ha G.c).monotone hst)
  rw [Vplus_eq ha hi,t_x ha,t_x ha,bump_constant hst hb,V,
    rate_change _ _ (G.costRate k S r),smul_smul,← Real.exp_add]
  have hh : (∫ x in S.x G.c s..S.x G.c t, G.costRate k S r x) =
      (∫ x in S.x G.c s..S.x G.c t, G.rate (gradeOrder k) S x) +
      (S.x G.c t - S.x G.c s)*(S.α*r) := by
    unfold costRate
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul]
  rw [hh,add_sub_cancel_left]
  congr 2
  rw [Scale.η,Scale.x,Scale.x,div_div_eq_mul_div,div_div_eq_mul_div]
  ring

theorem Physical.replace_carry (hp : G.Physical k a b S)
    (hs : S.x G.c s ∈ Icc a b) (ht : S.x G.c t ∈ Icc a b) (hst : s ≤ t)
    (hb : ∀ y ∈ Ioo s t, bump g R C S.η y = d) (r : ℝ) (T : ℝ → Op g) :
    G.carry k S (G.plusRate k R C S) T t s =
      Real.exp ((r-d)*(t-s)/S.η) • G.carry k S (G.costRate k S r) T t s := by
  unfold carry
  rw [← Vplus,hp.replace_rate hs ht hst hb r,op_mul_smul,op_smul_mul]

theorem Physical.centered (hp : G.Physical k a b S)
    (hs : S.x G.c s ∈ Icc a b) (ht : S.x G.c t ∈ Icc a b) (hst : s ≤ t)
    (hI : Icc s t ⊆ Icc (-R) R) (C : ℝ) :
    G.inside k R C S t s = Real.exp (-allowance g S.η*(t-s)/S.η) •
      G.carry k S (G.costRate k S ((C-1)*allowance g S.η)) (G.mid S) t s := by
  have hb (y : ℝ) (hy : y ∈ Ioo s t) : bump g R C S.η y = C*allowance g S.η :=
    ite_eq_left (abs_le.mpr (hI (Ioo_subset_Icc_self hy)))
  rw [inside,hp.replace_carry hs ht hst hb ((C-1)*allowance g S.η),
    sub_mul C 1,one_mul,sub_right_comm,sub_self,zero_sub]

theorem Physical.unbumped (hp : G.Physical k a b S)
    (hs : S.x G.c s ∈ Icc a b) (ht : S.x G.c t ∈ Icc a b) (hst : s ≤ t)
    (hI : ∀ y ∈ Ioo s t, R < |y|) (C : ℝ) :
    G.Vplus k R C S (S.x G.c t) (S.x G.c s) =
      G.V S (G.rate (gradeOrder k) S) (S.x G.c t) (S.x G.c s) := by
  have hb (y : ℝ) (hy : y ∈ Ioo s t) : bump g R C S.η y = 0 :=
    ite_eq_right (not_le.mpr (hI y hy))
  rw [hp.replace_rate hs ht hst hb 0]
  rw [sub_zero,zero_mul,zero_div,Real.exp_zero,one_smul,
    show G.costRate k S 0 = G.rate (gradeOrder k) S by funext; simp [costRate]]

end Graded
end ReturnLaws

