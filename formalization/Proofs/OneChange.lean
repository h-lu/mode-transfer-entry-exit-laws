module

public import Statement
public import Proofs.Lower

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Prescribed nonnegative two-block gap -/

namespace Blocks
variable {n : ℕ} {a b e M L : ℝ} {g : ℝ → ℝ} {D : Blocks n 2}

theorem two_gap (hr : ∀ x ∈ Icc a b, D.rate 0 x - D.rate 1 x = g x)
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) {i j : Fin 2} (hij : i ≠ j) :
    EqOn (rateGap D.rate i + rateGap D.rate j) g (Icc a b) := by
  intro x hx
  have htop : D.topRate x = D.rate 0 x := by
    apply le_antisymm _ (D.le_top 0 x)
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨l,rfl⟩
    have hl : l = 0 ∨ l = 1 := by omega
    rcases hl with rfl|rfl
    · exact le_rfl
    · exact sub_nonneg.mp ((hr x hx).symm ▸ hg x hx)
  change D.topRate x - D.rate i x + (D.topRate x - D.rate j x) = g x
  rw [htop]
  have ij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hr x hx]

theorem two_gap_width (hr : ∀ x ∈ Icc a b, D.rate 0 x - D.rate 1 x = g x)
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) (hab : a ≤ b) (he : 0 ≤ e) :
    pairWidth a b e D.rate ≤ width a b e g :=
  pairWidth_le le_rfl (fun _ _ hij => (Excursion.width_congr hab he (two_gap hr hg hij)).le)

theorem onto_two (hn : 2 ≤ n) : ∃ f : Fin n → Fin 2, Function.Surjective f := by
  refine ⟨fun i => if i.val = 0 then 0 else 1, fun j => ?_⟩
  fin_cases j
  · exact ⟨⟨0,by omega⟩,rfl⟩
  · exact ⟨⟨1,by omega⟩,rfl⟩

theorem prescribed_upper (hab : a < b) (hL : 0 < L) (he : 0 < e)
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) (hD : D.Bounded a b M L)
    (hr : ∀ x ∈ Icc a b, D.rate 0 x - D.rate 1 x = g x) :
    OnPairs a b fun s t => ‖D.M e 1 t s‖ ≤ (manyK 2 a b L)^2 * width a b e g := by
  intro s hs t ht
  apply ((hD.many_upper le_rfl hab hL he).2 s hs t ht 1).trans
  norm_num
  exact mul_le_mul_of_nonneg_left (two_gap_width hr hg hab.le he.le) (sq_nonneg _)

theorem prescribed_lower (hn : 2 ≤ n) (hab : a ≤ b) (hM : 0 < M)
    (hL : 0 < L) (he : 0 < e) (cg : ContinuousOn g (Icc a b))
    (hg : ∀ x ∈ Icc a b, g x ∈ Icc 0 M) {tol : ℝ}
    (h : ∀ D : Blocks n 2, D.Bounded a b M L →
      (∀ x ∈ Icc a b, D.rate 0 x - D.rate 1 x = g x) →
      OnPairs a b fun s t => ‖D.M e 1 t s‖ < tol * (Real.exp (-1) * L)) :
    width a b e g ≤ tol := by
  obtain ⟨f,hf⟩ := onto_two hn
  have hr : ∀ i, ContinuousOn ((excursion g).rate i) (Icc a b) ∧
      ∀ x ∈ Icc a b, |(excursion g).rate i x| ≤ M := by
    intro i
    by_cases hi : i = 0
    · simp only [excursion,ite_eq_left hi,abs_zero]
      exact ⟨continuousOn_const,fun _ _ => hM.le⟩
    simp only [excursion,ite_eq_right hi,abs_neg]
    exact ⟨cg.neg,fun x hx => by rw [abs_of_nonneg (hg x hx).1]; exact (hg x hx).2⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [← Excursion.width_congr hab he.le (Excursion.gap_sum (fun x hx => (hg x hx).1) h01)]
  apply width_of_edge_bound (by decide) hab he hL hf hr 0 1 h01
  intro D _ hd bd
  exact h D bd (fun x _ => by rw [hd]; simp [excursion])


theorem one_change (hn : 2 ≤ n) (hab : a < b) (hM : 0 < M)
    (hL : 0 < L) {g : ℝ → ℝ → ℝ}
    (hg : Small fun e => ContinuousOn (g e) (Icc a b) ∧ ∀ x ∈ Icc a b, g e x ∈ Icc 0 M) :
    Tendsto (fun e => width a b e (g e)) (𝓝[>] 0) (𝓝 0) ↔ OneChange n a b M L g := by
  unfold Small at hg
  constructor
  · intro hw tol htol
    have hl := hw.const_mul (manyK 2 a b L ^ 2)
    rw [mul_zero] at hl
    unfold Small
    filter_upwards [self_mem_nhdsWithin,hg,hl.eventually_lt_const htol] with e he h h1
    intro D hD hr s hs t ht
    exact (prescribed_upper hab hL he (fun x hx => (h.2 x hx).1) hD hr s hs t ht).trans_lt h1
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro z hz
      filter_upwards [self_mem_nhdsWithin] with e he
      exact hz.trans_le (width_nonneg hab.le (le_of_lt he) _)
    intro z hz
    have hc := h (z/2 * (Real.exp (-1) * L)) (by positivity)
    unfold Small at hc
    filter_upwards [self_mem_nhdsWithin,hg,hc] with e he h' h1
    exact (prescribed_lower hn hab.le hM hL he h'.1 h'.2 h1).trans_lt (half_lt_self hz)

end Blocks
end ReturnLaws
