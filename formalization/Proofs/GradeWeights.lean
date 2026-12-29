module

public import Statement
public import Proofs.GradeBlocks

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform costs of the level dilations on the physical interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

structure Tiny (S : Scale q) : Prop where
  eps : 0 < S.e
  pos : 0 < S.α
  alpha : S.α ≤ 1
  fast : S.η ≤ 1

namespace Tiny

variable (hS : Tiny S)
include hS

theorem eta_pos : 0 < S.η := div_pos hS.eps (pow_pos hS.pos _)
theorem e_sq : S.e ≤ S.α^2 := (div_le_one (pow_pos hS.pos 2)).mp hS.fast
theorem e_alpha : S.e ≤ S.α := hS.e_sq.trans (pow_le_of_le_one hS.pos.le hS.alpha (by decide))
theorem e_one : S.e ≤ 1 := hS.e_alpha.trans hS.alpha
theorem e_eta : S.e ≤ S.η :=
  le_div_self hS.eps.le (pow_pos hS.pos _) (pow_le_one₀ hS.pos.le hS.alpha)
theorem e_pow (k : ℕ) : S.e^k ≤ 1 := pow_le_one₀ hS.eps.le hS.e_one
theorem cost (hc : 1 ≤ C) (k : ℕ) : 1 ≤ C/S.e^k :=
  (one_le_div (pow_pos hS.eps _)).mpr ((hS.e_pow k).trans hc)
end Tiny

theorem Short.tiny (hs : G.Short k a b) (hr : ScaleRange k ζ L) :
    ∀ᶠ S in G.scales k ζ L, Tiny S := by
  filter_upwards [G.scale_ok k ζ L,
    (tendsto_nhds_of_tendsto_nhdsWithin (hs.alpha hr)).eventually (gt_mem_nhds zero_lt_one),
    (tendsto_nhds_of_tendsto_nhdsWithin (Short.eta G hr)).eventually (gt_mem_nhds zero_lt_one)]
    with S hS ha he
  exact ⟨hS.eps,hS.pos,ha.le,he.le⟩

theorem Short.times (hs : G.Short k a b) (hr : ScaleRange k ζ L) :
    ∀ᶠ S in G.scales k ζ L, ∀ t, S.x G.c t ∈ Icc a b → S.e * |t| ≤ 1 := by
  have hh := (tendsto_nhds_of_tendsto_nhdsWithin (hs.alpha hr)).mul_const (b-a)
  rw [zero_mul] at hh
  filter_upwards [hs.tiny hr,hh.eventually (gt_mem_nhds zero_lt_one)] with S hS hc t ht
  have h : S.α*|t| ≤ b-a := by
    rw [← abs_of_pos hS.pos,← abs_mul,abs_le]
    rw [Scale.x] at ht
    constructor <;> linarith only [ht.1,ht.2,hs.center.1,hs.center.2]
  calc
    _ ≤ S.α^2 * |t| := mul_le_mul_of_nonneg_right hS.e_sq (abs_nonneg _)
    _ = S.α * (S.α * |t|) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h hS.pos.le).trans hc.le

theorem norm_diag_le {D : Fin g → ℝ} (hr : 0 ≤ r) (h : ∀ i, |D i| ≤ r) :
    ‖diagOp D‖ ≤ ‖array g‖ * r := by
  apply norm_of_entries hr
  intro i j
  by_cases hij : i = j
  · simpa [diagOp,hij] using h j
  simp [diagOp,hij,hr]

theorem weights_norm (G : Graded n g q) (ha : 0 < α) (ha' : α ≤ 1) :
    ‖G.weights α‖ ≤ ‖array g‖ := by
  rw [← mul_one ‖array g‖]
  refine norm_diag_le (D := fun i => α^G.level i) zero_le_one fun i => ?_
  rw [abs_of_pos (pow_pos ha _)]
  exact pow_le_one₀ ha.le ha'

theorem Short.weights_inv (hs : G.Short k a b) (hS : Tiny S) :
    ‖(G.weights S.α).inverse‖ ≤ ‖array g‖ / S.e^k := by
  let D := fun i => S.α^G.level i
  change ‖(diagOp D).inverse‖ ≤ _
  rw [diag_inverse (fun i => (pow_pos hS.pos _).ne'),div_eq_mul_inv]
  refine norm_diag_le (inv_nonneg.mpr (pow_nonneg hS.eps.le _)) fun i => ?_
  have hd : 0 < D i := pow_pos hS.pos _
  rw [abs_of_pos (inv_pos.mpr hd),inv_le_inv₀ hd (pow_pos hS.eps _)]
  exact (pow_le_pow_left₀ hS.eps.le hS.e_alpha k).trans
    (pow_le_pow_of_le_one hS.pos.le hS.alpha (hs.level i).le)


theorem Short.outer_norm (hs : G.Short k a b) (he : 0 < e) (ht : 1 ≤ |t|) (hd : e*|t| ≤ 1) :
    ‖G.outerD t‖ ≤ ‖array g‖ / e^k ∧ ‖(G.outerD t).inverse‖ ≤ ‖array g‖ / e^k := by
  let D := fun i => |t| ^ G.power t i
  have hD (i) : 0 < D i := zpow_pos (zero_lt_one.trans_le ht) _
  have hb (m : ℤ) (hm : m ≤ (k:ℤ)) : |t|^m ≤ (e^k)⁻¹ := by
    refine (zpow_le_zpow_right₀ ht hm).trans ?_
    rw [zpow_natCast,← one_div,le_div_iff₀ (pow_pos he _),mul_comm,← mul_pow]
    exact pow_le_one₀ (mul_nonneg he.le (abs_nonneg _)) hd
  change ‖diagOp D‖ ≤ _ ∧ ‖(diagOp D).inverse‖ ≤ _
  rw [diag_inverse (fun i => (hD i).ne'),div_eq_mul_inv]
  have hl (i) := hs.level i
  constructor
  · refine norm_diag_le (inv_nonneg.mpr (pow_nonneg he.le _)) fun i => ?_
    rw [abs_of_pos (hD i)]
    exact hb _ (by unfold power; have := hl i; omega)
  refine norm_diag_le (inv_nonneg.mpr (pow_nonneg he.le _)) fun i => ?_
  rw [abs_of_pos (inv_pos.mpr (hD i))]
  unfold D
  rw [← zpow_neg]
  exact hb _ (by unfold power; have := hl (if t < 0 then G.lo else G.hi); omega)

end Graded

theorem InversePair.prod {n : ℕ} {A B C D : Op n} (h : InversePair A B)
    (h' : InversePair C D) : InversePair (A*C) (D*B) := by
  constructor
  · rw [← mul_assoc,mul_assoc A,h'.1,mul_one,h.1]
  rw [← mul_assoc,mul_assoc D,h.2,mul_one,h'.2]

theorem InversePair.inv_eq {n : ℕ} {A B : Op n} (h : InversePair A B) :
    A.inverse = B := ContinuousLinearMap.inverse_eq h.1 h.2


set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

def dilationCost (k : ℕ) (e C : ℝ) := (C/e^k)^2

structure Dilation (D : Op g) (k : ℕ) (e C : ℝ) : Prop where
  inv : InversePair D D.inverse
  bound : ‖D‖ ≤ dilationCost k e C
  back : ‖D.inverse‖ ≤ dilationCost k e C

theorem Short.weights_dilation (hs : G.Short k a b) (hS : Tiny S) (h : BlockCost n g C) :
    Dilation (G.weights S.α) k S.e C := by
  have hk := hS.cost h.large k
  have hl : C/S.e^k ≤ dilationCost k S.e C := by
    rw [dilationCost,sq]
    exact le_mul_of_one_le_left (zero_le_one.trans hk) hk
  have hc := le_div_self h.pos.le (pow_pos hS.eps k) (hS.e_pow k)
  exact ⟨G.weights_valid hS.pos,(G.weights_norm hS.pos hS.alpha).trans
    (h.array_le.trans (hc.trans hl)),(hs.weights_inv hS).trans
      ((div_le_div_of_nonneg_right h.array_le (pow_nonneg hS.eps.le _)).trans hl)⟩

def tailScale (G : Graded n g q) (S : Scale q) (t : ℝ) := G.weights S.α * G.outerD t

theorem Short.tail_dilation (hs : G.Short k a b) (hS : Tiny S) (h : BlockCost n g C)
    (ht : 1 ≤ |t|) (hd : S.e*|t| ≤ 1) : Dilation (G.tailScale S t) k S.e C := by
  have hi := (G.weights_valid hS.pos).prod (G.outer_valid
    (abs_pos.mp (zero_lt_one.trans_le ht)))
  have hp := div_le_div_of_nonneg_right h.array_le (pow_nonneg hS.eps.le k)
  have hc := le_div_self h.pos.le (pow_pos hS.eps k) (hS.e_pow k)
  have hb := (G.weights_norm hS.pos hS.alpha).trans (h.array_le.trans hc)
  have hu := (hs.weights_inv hS).trans hp
  have hm := hs.outer_norm hS.eps ht hd
  unfold tailScale
  refine ⟨by rw [hi.inv_eq]; exact hi,?_,?_⟩
  · rw [dilationCost,sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hb (hm.1.trans hp) (norm_nonneg _)
      ((norm_nonneg _).trans hb))
  rw [hi.inv_eq,dilationCost,sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (hm.2.trans hp) hu (norm_nonneg _)
    ((norm_nonneg _).trans hu))

end Graded
end ReturnLaws

