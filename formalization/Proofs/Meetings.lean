module

public import Statement
public import Proofs.Edge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform vanishing criterion with no bound on meetings -/

namespace Blocks
variable {n k : ℕ} {M L a b e tol : ℝ} {f : Fin n → Fin k} {r : Fin k → ℝ → ℝ}

theorem width_of_edge_bound (hk : 0 < k) (hab : a ≤ b) (he : 0 < e) (hL : 0 < L)
    (hf : Function.Surjective f)
    (hr : ∀ i, ContinuousOn (r i) (Icc a b) ∧ ∀ x ∈ Icc a b, |r i x| ≤ M)
    (i j : Fin k) (hij : i ≠ j)
    (bound : ∀ D : Blocks n k, D.label = f → D.rate = r → D.Bounded a b M L →
      OnPairs a b fun s t => ‖D.M e 1 t s‖ < tol * (Real.exp (-1) * L)) :
    width a b e (rateGap r i + rateGap r j) ≤ tol := by
  obtain ⟨q,rfl⟩ := hf i
  obtain ⟨p,rfl⟩ := hf j
  have hd := edge_bounded hk hL hf hr p q
  apply width_le hab he.le
  intro s hs t ht hm
  exact le_of_mul_le_mul_right ((edge_lower hd hij.symm hL he hs ht hm).trans
    (bound _ rfl rfl hd s hs t ht).le) (mul_pos (Real.exp_pos _) hL)

theorem many_necessary (hk : 2 ≤ k) (hab : a < b) (hL : 0 < L)
    (hf : Function.Surjective f) {r : ℝ → Fin k → ℝ → ℝ}
    (hr : Small fun e => ∀ i, ContinuousOn (r e i) (Icc a b) ∧ ∀ x ∈ Icc a b, |r e i x| ≤ M)
    (h : ∀ tol > 0, Small fun e => ∀ D : Blocks n k, D.label = f → D.rate = r e →
      D.Bounded a b M L → OnPairs a b fun s t => ‖D.V e t s - D.M e 0 t s‖ < tol) :
    Tendsto (fun e => pairWidth a b e (r e)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    filter_upwards [self_mem_nhdsWithin] with e he
    exact hz.trans_le (pairWidth_nonneg hk hab.le (le_of_lt he) (r e))
  intro z hz
  have hp : Small (fun e => ∀ D : Blocks n k, D.label = f → D.rate = r e →
      D.Bounded a b M L → OnPairs a b fun s t =>
        ‖D.V e t s - D.M e 0 t s‖ < z/2 * (Real.exp (-1) * L)) :=
    h _ (by positivity)
  unfold Small at hp hr
  filter_upwards [self_mem_nhdsWithin,hp,hr] with e he hb hc
  apply lt_of_le_of_lt _ (half_lt_self hz)
  apply pairWidth_le hk
  intro i j hij
  obtain ⟨q,rfl⟩ := hf i
  obtain ⟨p,rfl⟩ := hf j
  have hd := edge_bounded (by omega) hL hf hc p q
  have ep : 0 < e := he
  apply width_le hab.le ep.le
  intro s hs t ht hm
  have h1 := hb _ rfl rfl hd s hs t ht
  dsimp only at h1
  rw [edge_exact hd hij.symm ep hs ⟨hs.1.trans ht.1,ht.2⟩] at h1
  exact le_of_mul_le_mul_right ((edge_lower hd hij.symm hL ep hs ht hm).trans h1.le)
    (mul_pos (Real.exp_pos _) hL)

theorem many_uniform (hk : 2 ≤ k) (hab : a < b) (hL : 0 < L)
    (hf : Function.Surjective f) {r : ℝ → Fin k → ℝ → ℝ}
    (hr : Small fun e => ∀ i, ContinuousOn (r e i) (Icc a b) ∧ ∀ x ∈ Icc a b, |r e i x| ≤ M) :
    Tendsto (fun e => pairWidth a b e (r e)) (𝓝[>] 0) (𝓝 0) ↔
      ∀ tol > 0, Small fun e => ∀ D : Blocks n k, D.label = f → D.rate = r e →
        D.Bounded a b M L → OnPairs a b fun s t => ‖D.V e t s - D.M e 0 t s‖ < tol :=
  ⟨many_sufficient hk hab M hL f r, many_necessary hk hab hL hf hr⟩

end Blocks
end ReturnLaws
