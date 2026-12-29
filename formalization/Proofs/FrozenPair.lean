module

public import Statement
public import Proofs.FrozenForce
public import Proofs.StableRobust

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Absorbing the couplings to the separated group on a single cell -/

set_option synthInstance.maxHeartbeats 180000
namespace Frozen
variable {n j : ℕ} {A : Op n} {z : ℂ} {Z : Multiset ℂ}
    {s t a b d η K L M H C R X Y F G l δ α σ : ℝ}
variable {m : ℕ} {p : ℝ → ℝ} {y r : ℝ → Vec n} {v w : ℝ → Vec m}
    {B D : ℝ → Op m} {e u P : ℝ}

def size (y : ℝ → Vec n) (v : ℝ → Vec m) (t : ℝ) := max ‖y t‖ ‖v t‖

theorem size_nonneg (y : ℝ → Vec n) (v : ℝ → Vec m) (t : ℝ) : 0 ≤ size y v t :=
  le_max_of_le_left (norm_nonneg _)

def factor (G : ℝ) := 1 + 2*(G + Lyapunov.gain G)

theorem factor_large (hg : 1 ≤ G) : 1 ≤ factor G :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg (zero_le_one.trans hg)
    (Lyapunov.gain_pos (zero_lt_one.trans_le hg)).le))

theorem lower_bound (hs : Lyapunov.Ready B a b e G)
    (hv : Lyapunov.Driven B D v w a b e G)
    (hw : ∀ t ∈ Icc a b, ‖w t‖ ≤ X) (h₀ : ‖v a‖ ≤ X)
    (ht : t ∈ Icc a b) : ‖v t‖ ≤ factor G * X := by
  have hx := (norm_nonneg _).trans h₀
  have hu : Lyapunov.Guard (fun _ => 1) a b e G :=
    ⟨fun _ _ => one_pos,Lyapunov.Envelope.const hs.1.pos zero_le_one⟩
  have he := hs.robust hv hu hx hx (by simpa) (by simpa using hw) ht
  unfold Lyapunov.response at he
  unfold factor
  linarith only [he,hx]

theorem absorb (hn : 0 < n) (hk : 1 ≤ K) (hp : 1 ≤ P) (hd : 0 < d)
    (hh : 1 ≤ H) (hb : P*K^(n-1)*L < H) (hx : 0 ≤ X)
    (h : Y ≤ P*(K/d)^(n-1)*max X (L*d^n*Y/(H*d))) :
    Y ≤ P*(K/d)^(n-1)*X := by
  have he : 0 < H := zero_lt_one.trans_le hh
  have hn' : d^n = d^(n-1)*d := by rw [← pow_succ,Nat.sub_add_cancel hn]
  by_cases h₀ : L*d^n*Y/(H*d) ≤ X
  · rwa [max_eq_left h₀] at h
  rw [max_eq_right (le_of_not_ge h₀),div_pow,hn'] at h
  by_contra! h'
  have hy := lt_of_le_of_lt (by positivity) h'
  have heq : P*(K^(n-1)/d^(n-1))*(L*(d^(n-1)*d)*Y/(H*d)) = P*K^(n-1)*L*Y/H := by
    field_simp
  rw [heq,le_div_iff₀ he,mul_comm Y] at h
  exact (mul_lt_mul_of_pos_right hb hy).not_ge h


theorem on_cell (hn : 0 < n) (he : 0 < η) (hd : 0 < d) (hd' : d ≤ 1)
    (hk : 1 ≤ K) (hh : 1 ≤ H) (hL : 0 ≤ L)
    (hb : factor G*K^(n-1)*L < H) (hσ : H*d ≤ 1)
    (hroot : ∀ z, (cp A).eval z = 0 → ‖A‖+‖z‖ ≤ K-1)
    (hloss : ∀ t ∈ Icc a b, absc A + H*d ≤ p t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y
      ((1/η) • (A (y t) - p t • y t + r t)) (Icc a b) t)
    (hs : Lyapunov.Ready B a b e G) (hv : Lyapunov.Driven B D v w a b e G)
    (hsource : ∀ t ∈ Icc a b, size r w t ≤ L*d^n*size y v t)
    (ht : t ∈ Icc a b) :
    size y v t ≤ factor G*(K/d)^(n-1)*size y v a := by
  have hc : ContinuousOn (size y v) (Icc a b) :=
    (show ContinuousOn y (Icc a b) from fun t h => (hy t h).continuousWithinAt).norm.sup
      (show ContinuousOn v (Icc a b) from fun t h => (hv.eqn t h).continuousWithinAt).norm
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,ht⟩ hc
  have hp := factor_large hs.1.large
  apply (hm ht).trans
  apply absorb hn hk hp hd hh hb (size_nonneg y v a)
  let X := max (size y v a) (L*d^n*size y v u/(H*d))
  have hx : 0 ≤ X := le_max_of_le_left (size_nonneg _ _ _)
  have h₀ : size y v a ≤ X := le_max_left _ _
  have hsrc (t) (h : t ∈ Icc a b) : size r w t ≤ H*d*X := by
    refine (hsource _ h).trans ((mul_le_mul_of_nonneg_left (hm h) (by positivity)).trans ?_)
    exact (div_le_iff₀' (by positivity : 0 < H*d)).mp (le_max_right _ _)
  have hF : Forced A y r p a b η d H K X := ⟨he,hd,hd',hh,hk,hx,hroot,hy,hloss,
    fun s h => (le_max_left _ _).trans (hsrc s h),(le_max_left _ _).trans h₀⟩
  have hb' := lower_bound hs hv (X := X)
    (fun s h => (le_max_right _ _).trans ((hsrc s h).trans (mul_le_of_le_one_left hx hσ)))
    ((le_max_right _ _).trans h₀) hu
  rw [mul_assoc]
  apply max_le
  · exact (hF.bound hu).trans (le_mul_of_one_le_left (by positivity) hp)
  exact hb'.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hx (one_le_pow₀ hF.scale)) (zero_le_one.trans hp))

end Frozen
end ReturnLaws
