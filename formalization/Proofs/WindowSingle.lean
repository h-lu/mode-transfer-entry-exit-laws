module

public import Statement
public import Proofs.WindowPass

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform data of one extended window including the signed conversion -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

structure Cross (W : Window n) (f : ℝ → Op n) (η C : ℝ) : Prop where
  valid : W.Valid f η
  bound : Cap (flow f η) η W.a W.b C
  cuts : ∀ p, LineAt f p W.a → LineAt f p W.b →
    W.p W.a (p W.a).r ≠ 0 ∧ W.p W.b (p W.b).r ≠ 0
  factors : ∀ p, LineAt f p W.a → LineAt f p W.b → Factor (W.gain f η p) C
  positive : ∀ p, LineAt f p W.a → LineAt f p W.b →
    0 < W.p W.a (p W.a).r → 0 < W.p W.b (p W.b).r → 0 < W.gain f η p
  action : ∀ p, LineAt f p W.a → LineAt f p W.b →
    ‖flow f η W.b W.a (p W.a).r - (W.cosine f η * W.gain f η p) • (p W.b).r‖ ≤ C*η

theorem Family.cross (h : W.Family F) : ∀ᶠ C : ℝ in atTop, ∀ᶠ q in approach,
    W.Cross (F q.1) q.2 C := by
  obtain ⟨K,_,hk⟩ := h.flow_bound
  obtain ⟨M,_,hm⟩ := h.gains
  obtain ⟨D,_,hd⟩ := h.pass
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop M,eventually_ge_atTop D]
    with C hK hM hD
  filter_upwards [h.valid_now,hk,hm,hd,step_pos,step_small] with q hv hu hg hp he ht
  exact ⟨hv,hu.mono he ht hK,
    fun p ha hb => ⟨(hg p ha hb).1,(hg p ha hb).2.1⟩,
    fun p ha hb => (hg p ha hb).2.2.1.mono hM,
    fun p ha hb => (hg p ha hb).2.2.2,
    fun p ha hb => (hp p ha hb).trans (mul_le_mul_of_nonneg_right hD he.le)⟩

theorem Family.along (h : W.Family F) {ι : Type} {l : Filter ι} {r δ : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hd : Tendsto δ l (𝓝[>] 0)) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ z in l, W.Cross (F (r z)) (δ z) C := by
  obtain ⟨hu,hp⟩ := tendsto_nhdsWithin_iff.mp hd
  have hh : Tendsto (fun z => (r z,δ z)) l approach :=
    tendsto_nhdsWithin_iff.mpr ⟨hr.prodMk_nhds hu,hp⟩
  exact h.cross.mono fun _ hk => hh.eventually hk

end Window
end ReturnLaws
