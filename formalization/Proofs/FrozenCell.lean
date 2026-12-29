module

public import Statement
public import Proofs.FrozenPair
public import Proofs.GradeBump

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Freezing a Lipschitz central matrix for one interval of length dⁿ -/

set_option synthInstance.maxHeartbeats 180000
namespace Frozen
variable {n j : ℕ} {A : Op n} {z : ℂ} {Z : Multiset ℂ}
    {s t a b d η K L M H C R X Y F G l δ α σ : ℝ}
variable {m : ℕ} {p : ℝ → ℝ} {y r : ℝ → Vec n} {v w : ℝ → Vec m}
    {B D : ℝ → Op m} {e u P : ℝ}
open ReturnLaws.Graded

structure Constants (n : ℕ) (M G K H C : ℝ) : Prop where
  positive : 0 < n
  bound : 1 ≤ M
  lower : 1 ≤ G
  roots : ∀ A : Op n, ‖A‖ ≤ M → ∀ z, (cp A).eval z = 0 → ‖A‖+‖z‖ ≤ K-1
  large : 1 ≤ K
  force : 1 ≤ H
  margin : factor G*K^(n-1)*(M+1) < H
  shift : ∀ A B : Op n, ‖A‖ ≤ M → ‖B‖ ≤ M → ∀ d > 0,
    ‖A-B‖ ≤ M*d^n → absc A + H*d ≤ absc B + C*d

theorem constants (hn : 0 < n) (hm : 1 ≤ M) (hg : 1 ≤ G) :
    ∀ᶠ C : ℝ in atTop, ∃ K H, Constants n M G K H C := by
  obtain ⟨R,hR,hr⟩ := ReturnLaws.root_bound M n
  obtain ⟨L,hL,hl⟩ := absc_variation hn M
  let K := M+R+1
  have hk : 1 ≤ K := by unfold K; linarith only [hm,hR]
  let H := factor G*K^(n-1)*(M+1)+1
  have hp := factor_large hg
  have hh : 1 ≤ H := le_add_of_nonneg_left (by positivity)
  let T := L*M+1
  have ht : 1 ≤ T := le_add_of_nonneg_left (by positivity)
  filter_upwards [eventually_ge_atTop (H+T)] with C hc
  refine ⟨K,H,hn,hm,hg,?_,hk,hh,lt_add_one _,?_⟩
  · intro A ha z hz
    exact (add_le_add ha (hr _ ha _ hz)).trans (by unfold K; linarith)
  intro A B ha hb d hd hnear
  have hu : |absc A-absc B| ≤ T*d := by
    apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
    rw [mul_pow]
    calc
      _ ≤ L*(M*d^n) := (hl A B ha hb).trans (mul_le_mul_of_nonneg_left hnear hL.le)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ ht hn)) (by positivity)
  linarith only [(abs_le.mp hu).2,mul_le_mul_of_nonneg_right hc hd.le]


variable {T : ℝ → Op n}

structure System (T : ℝ → Op n) (B D : ℝ → Op m) (y r : ℝ → Vec n) (v w : ℝ → Vec m)
    (a b η e d M G C : ℝ) : Prop where
  bound : ∀ t ∈ Icc a b, ‖T t‖ ≤ M
  lipschitz : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖T s-T t‖ ≤ M*|s-t|
  equation : ∀ t ∈ Icc a b, HasDerivWithinAt y
    ((1/η) • (T t (y t) - (absc (T t)+C*d) • y t + r t)) (Icc a b) t
  stable : Lyapunov.Ready B a b e G
  driven : Lyapunov.Driven B D v w a b e G
  error : ∀ t ∈ Icc a b, size r w t ≤ d^n*size y v t

namespace System

variable (h : System T B D y r v w a b η e d M G C)
include h

theorem sub (hi : Icc s t ⊆ Icc a b) : System T B D y r v w s t η e d M G C :=
  ⟨fun _ ht => h.bound _ (hi ht),fun _ hs _ ht => h.lipschitz _ (hi hs) _ (hi ht),
    fun _ ht => (h.equation _ (hi ht)).mono hi,⟨h.stable.1.sub hi,h.stable.2⟩,
    ⟨fun _ ht => (h.driven.eqn _ (hi ht)).mono hi,fun _ ht => h.driven.near _ (hi ht)⟩,
    fun _ ht => h.error _ (hi ht)⟩

theorem cell (hc : Constants n M G K H C) (he : 0 < η) (hd : 0 < d) (hd' : d ≤ 1)
    (hh : H*d ≤ 1) (hab : a ≤ b) (hu : b-a ≤ d^n) :
    size y v b ≤ factor G*(K/d)^(n-1)*size y v a := by
  let r' := fun t => (T t - T a) (y t) + r t
  let p := fun t => absc (T t) + C*d
  have hm := zero_le_one.trans hc.bound
  have ha := left_mem_Icc.mpr hab
  have hx (t) (ht : t ∈ Icc a b) : ‖T a - T t‖ ≤ M*d^n :=
    (h.lipschitz a ha t ht).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]; linarith only [ht.2,hu]) hm)
  refine on_cell (r := r') (p := p) hc.positive he hd hd' hc.large hc.force
    (add_nonneg hm zero_le_one) hc.margin hh (hc.roots _ (h.bound _ ha)) ?_ ?_
    h.stable h.driven ?_ (right_mem_Icc.mpr hab)
  · exact fun t ht => hc.shift _ _ (h.bound _ ha) (h.bound _ ht) d hd (hx _ ht)
  · intro t ht
    apply (h.equation t ht).congr_deriv
    simp only [r',p,sub_apply]
    abel_nf
  intro t ht
  have ht' := h.error t ht
  have h₁ : ‖(T t - T a) (y t)‖ ≤ M*d^n*size y v t :=
    ((T t - T a).le_opNorm _).trans (mul_le_mul (by rw [norm_sub_rev]; exact hx t ht)
      (le_max_left _ _) (norm_nonneg _) (by positivity))
  rw [add_mul,one_mul,add_mul]
  exact max_le ((norm_add_le _ _).trans (add_le_add h₁ ((le_max_left _ _).trans ht')))
    (le_add_of_nonneg_of_le (mul_nonneg (by positivity) (size_nonneg y v t))
      ((le_max_right _ _).trans ht'))

end System
end Frozen
end ReturnLaws
