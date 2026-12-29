module

public import Statement
public import Proofs.Piece

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Paired and unpaired powers of width and area -/

variable {w B C D K : ℝ} {p : ℕ}

theorem scale_nonneg (hw : 0 ≤ w) (hb : 0 ≤ B) (p : ℕ) : 0 ≤ widthScale w B p :=
  mul_nonneg (pow_nonneg hw _) (pow_nonneg hb _)

@[simp] theorem scale_zero (w B : ℝ) : widthScale w B 0 = 1 := by simp [widthScale]
@[simp] theorem scale_one (w B : ℝ) : widthScale w B 1 = w := by simp [widthScale]

theorem scale_step (w B : ℝ) (p : ℕ) :
    widthScale w B (p+2) = widthScale w B p * B := by
  simp only [widthScale,Nat.add_div_right p (by decide : 0 < 2),
    show (p+2)%2 = p%2 by omega,pow_succ,mul_assoc]

theorem scale_succ (w B : ℝ) (p : ℕ) :
    widthScale w B (p+1) =
      if p%2 = 0 then w * B^(p/2) else B * B^(p/2) := by
  unfold widthScale
  split
  · rw [show (p+1)%2 = 1 by omega, show (p+1)/2 = p/2 by omega,pow_one]
  · rw [show (p+1)%2 = 0 by omega, show (p+1)/2 = p/2+1 by omega,pow_zero,one_mul,pow_succ']

theorem scale_mul_width (hw : 0 ≤ w) (hb : 0 ≤ B) (hK : 1 ≤ K)
    (h : w^2 ≤ K * B) (p : ℕ) :
    w * widthScale w B p ≤ K * widthScale w B (p+1) := by
  rw [scale_succ,widthScale]
  split
  · rename_i hp
    rw [hp,pow_zero,one_mul]
    exact le_mul_of_one_le_left (by positivity) hK
  · rw [show p%2 = 1 by omega,pow_one,← mul_assoc,← sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem scale_ratio (_hw : 0 ≤ w) (hb : 0 ≤ B) (hw' : w ≤ K)
    (h : B ≤ K*w) (p : ℕ) :
    widthScale w B (p+1) ≤ K * widthScale w B p := by
  rw [scale_succ,widthScale]
  split
  · rename_i hp
    rw [hp,pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_right hw' (by positivity)
  · rw [show p%2 = 1 by omega,pow_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem scale_add_pairs (w B : ℝ) (p m : ℕ) :
    widthScale w B (p+2*m) = widthScale w B p * B^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,scale_step,ih,pow_succ,mul_assoc]

theorem scale_recur (hw : 0 ≤ w) (hb : 0 ≤ B) (hK : 1 ≤ K) (h : w^2 ≤ K * B)
    (hC : 1 ≤ C) (p : ℕ) :
    Real.exp 1 * w * (C^p * widthScale w B p) +
        B * (if p = 0 then 0 else C^(p-1) * widthScale w B (p-1)) ≤
      (Real.exp 1 * K + 1) * (C^p * widthScale w B (p+1)) := by
  have cp := zero_le_one.trans hC
  rw [add_mul,one_mul]
  apply add_le_add
  · calc
      _ = (Real.exp 1 * C^p) * (w * widthScale w B p) := by ring
      _ ≤ (Real.exp 1 * C^p) * (K * widthScale w B (p+1)) :=
        mul_le_mul_of_nonneg_left (scale_mul_width hw hb hK h p) (by positivity)
      _ = _ := by ring
  cases p with
  | zero => simp [hw]
  | succ p =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,scale_step]
    calc
      _ = C^p * (widthScale w B p * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by omega))
        (mul_nonneg (scale_nonneg hw hb p) hb)


namespace Leaders
variable {n k h H : ℕ} {T : Leaders k h} {D : Blocks n k} {a b e M L s t : ℝ}

def stepK (H : ℕ) := (3:ℝ)^H * (Real.exp 1 * (2*Real.exp 1) + 1)

theorem stepK_ge (H : ℕ) : 1 ≤ stepK H := by
  unfold stepK
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by
    exact le_add_of_nonneg_left (by positivity))

theorem Valid.bound_cost (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L)
    (he : 0 < e) (hs : s ∈ Icc a b) (hh : h ≤ H) (p : ℕ) :
    pathBound D e s b p (stepK H ^ p * widthScale (T.w D e) (T.Bstar D e) p) := by
  have hab := hs.1.trans hs.2
  have hw := (ht.w_pos hk hd hab he).le
  have hb := ht.B_nonneg hk hd hab he
  have hwb : T.w D e ^ 2 ≤ 2*Real.exp 1 * T.Bstar D e := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 2*Real.exp 1)).mp (ht.w_area hk hd hab he)
  have bound (j : ℕ) := mul_nonneg (pow_nonneg (zero_le_one.trans (stepK_ge H)) j)
    (scale_nonneg hw hb j)
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero =>
      intro t ht f _
      rw [cost,pow_zero,scale_zero,mul_one]
      exact discount_le_one he ht.1 (fun _ _ => D.gap_nonneg _ _)
    | succ p =>
      let prev := if p = 0 then 0 else stepK H ^ (p-1) * widthScale (T.w D e) (T.Bstar D e) (p-1)
      have hp : 0 ≤ prev := by unfold prev; split; exact le_rfl; exact bound _
      have hpr : ∀ q : ℕ, p = q+1 → pathBound D e s b q prev := by
        rintro q rfl
        unfold prev
        rw [ite_eq_right (Nat.succ_ne_zero q),Nat.succ_sub_one]
        exact ih q (by omega)
      intro t ht' f hf
      apply (ht.path_step hk hd he hs hh (bound p) hp (ih p (by omega)) hpr t ht' f hf).trans
      have hK : 1 ≤ 2*Real.exp 1 :=
        one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr zero_le_one)
      apply (mul_le_mul_of_nonneg_left (scale_recur hw hb hK hwb (stepK_ge H) p)
        (by positivity : 0 ≤ (3:ℝ)^H)).trans
      rw [pow_succ']
      unfold stepK
      exact le_of_eq (by ring)

def massK (k H : ℕ) (a b L : ℝ) := Blocks.countK k a b L * stepK H

theorem massK_pos (hk : 0 < k) (H : ℕ) (a b L : ℝ) : 0 < massK k H a b L :=
  mul_pos (Blocks.countK_pos hk a b L) (one_pos.trans_le (stepK_ge _))

theorem Valid.bound_mass (ht : T.Valid D a b) (hk : 2 ≤ k) (hd : D.Bounded a b M L)
    (hL : 0 < L) (he : 0 < e) (hh : h ≤ H) (hs : s ∈ Icc a b) (ht' : t ∈ Icc s b)
    (p : ℕ) :
    D.mass e p t s ≤ (massK k H a b L)^(p+1) * widthScale (T.w D e) (T.Bstar D e) p := by
  have hab := hs.1.trans hs.2
  have cp := Blocks.countK_pos hd.1 a b L
  have nn := scale_nonneg (ht.w_pos hk hd hab he).le (ht.B_nonneg hk hd hab he) p
  apply (hd.mass_of_cost hL he hs ⟨hs.1.trans ht'.1,ht'.2⟩ ht'.1 p
    (mul_nonneg (pow_nonneg (zero_le_one.trans (stepK_ge H)) _) nn)
    (ht.bound_cost hk hd he hs hh p t ht')).trans
  rw [massK,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (stepK_ge H) (by omega)) nn) (by positivity)

end Leaders
end ReturnLaws
