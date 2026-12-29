module

public import Statement
public import Proofs.ScaleTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Subdivision for the finite-order estimate

An increment estimate on at most N pieces suffices. We state the result
directly for every real-valued function whose increase is bounded on a
good subinterval. The refinement rule multiplies the two counts. -/

namespace FiniteOrder

def Subdivide (P : ℝ → ℝ → Prop) (N : ℕ) (a b : ℝ) :=
  ∀ (F : ℝ → ℝ) (A : ℝ), 0 ≤ A →
    (∀ s t, a ≤ s → s < t → t ≤ b → P s t → F t ≤ F s + A) →
    F b ≤ F a + (N:ℝ)*A

variable {P Q : ℝ → ℝ → Prop} {a b s t x δ : ℝ} {m n : ℕ}

theorem sub_one (hab : a < b) (h : P a b) : Subdivide P 1 a b := by
  intro F A _ H
  simpa only [Nat.cast_one,one_mul] using H a b le_rfl hab le_rfl h

theorem sub_point (P : ℝ → ℝ → Prop) (n : ℕ) (a : ℝ) : Subdivide P n a a :=
  fun _ _ ha _ => le_add_of_nonneg_right (by positivity)

theorem Subdivide.weaken (h : Subdivide P n a b) (hn : n ≤ m) : Subdivide P m a b := by
  intro F A ha H
  exact (h F A ha H).trans (by gcongr)

theorem Subdivide.mono (h : Subdivide P n a b)
    (hp : ∀ s t, a ≤ s → s < t → t ≤ b → P s t → Q s t) : Subdivide Q n a b :=
  fun F A ha H => h F A ha (fun s t hs hst ht hp' => H _ _ hs hst ht (hp s t hs hst ht hp'))

theorem Subdivide.append (h1 : Subdivide P n a x) (h2 : Subdivide P m x b) (hx : x ∈ Icc a b) :
    Subdivide P (n+m) a b := by
  intro F A ha H
  have l := h1 F A ha (fun _ _ hs hst ht => H _ _ hs hst (ht.trans hx.2))
  have r := h2 F A ha (fun _ _ hs hst ht => H _ _ (hx.1.trans hs) hst ht)
  rw [Nat.cast_add,add_mul]
  linarith

theorem Subdivide.refine (h : Subdivide P n a b)
    (hp : ∀ s t, a ≤ s → s < t → t ≤ b → P s t → Subdivide Q m s t) :
    Subdivide Q (n*m) a b := by
  intro F A ha H
  rw [Nat.cast_mul,mul_assoc]
  apply h F _ (by positivity)
  intro s t hs hst ht hst'
  exact hp s t hs hst ht hst' F A ha
    (fun _ _ hu huv hv => H _ _ (hs.trans hu) huv (hv.trans ht))

theorem short (hab : a ≤ b) (hd : 0 < δ) (hn : b-a ≤ (n:ℝ)*δ) :
    Subdivide (fun s t => t-s ≤ δ) n a b := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    obtain rfl := le_antisymm hab (by linarith)
    exact sub_point _ _ _
  | succ n ih =>
    rcases hab.eq_or_lt with rfl|hab
    · exact sub_point _ _ _
    by_cases h : b-a ≤ δ
    · exact (sub_one (P := fun x y => y-x ≤ δ) hab h).weaken (by omega)
    have hcut : a+δ ∈ Icc a b := ⟨by linarith,by linarith⟩
    rw [add_comm n 1]
    apply Subdivide.append _ _ hcut
    · exact sub_one (by linarith) (by linarith)
    · push_cast at hn
      exact ih hcut.2 (by linarith)

/-- Distance to the closer of the two endpoints. -/
def depth (a b x : ℝ) := min (x-a) (b-x)

theorem depth_nn (hx : x ∈ Icc a b) : 0 ≤ depth a b x :=
  le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)

theorem depth_pos (hx : x ∈ Ioo a b) : 0 < depth a b x :=
  lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)

theorem depth_le (hs : a ≤ s) (ht : t ≤ b) (x : ℝ) : depth s t x ≤ depth a b x :=
  min_le_min (sub_le_sub_left hs x) (sub_le_sub_right ht x)

def Power (f : ℝ → ℝ) (r : ℕ) (c a b : ℝ) :=
  ∀ x ∈ Icc a b, c * depth a b x ^ r ≤ |f x|

theorem Power.sub {f : ℝ → ℝ} {r : ℕ} {c : ℝ} (h : Power f r c a b)
    (hc : 0 ≤ c) (hs : a ≤ s) (ht : t ≤ b) : Power f r c s t :=
  fun x hx => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (depth_nn hx)
    (depth_le hs ht x) r) hc).trans (h x (Icc_subset_Icc hs ht hx))

theorem Power.no_zero {f : ℝ → ℝ} {r : ℕ} {c : ℝ} (h : Power f r c a b)
    (hc : 0 < c) (hx : x ∈ Ioo a b) : f x ≠ 0 :=
  abs_pos.mp ((mul_pos hc (pow_pos (depth_pos hx) r)).trans_le (h x (Ioo_subset_Icc_self hx)))

end FiniteOrder
end ReturnLaws
