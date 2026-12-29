module

public import Statement
public import Proofs.PoleVector

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Compatibility of spatial differentiation and the first-order solvability condition -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

variable {l : ℝ → ℂ} {f : ℝ → Fin k → ℂ} {c f' V : Fin k → ℂ}

theorem increments (hl : HasDerivAt l w t) (hf : ∀ i, HasDerivAt (fun s => f s i) (f' i) t)
    (hg : ∀ i, gap d (l t) t i ≠ 0) (hn : ∀ i, f t i ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, ∀ i, c i * f s (finRotate k i) = gap d (l s) s i * f s i)
    (i : Fin k) :
    f' (finRotate k i) / f t (finRotate k i) - f' i / f t i = change d (l t) w t i := by
  have hd := ((hf (finRotate k i)).const_mul (c i)).congr_of_eventuallyEq
    (show (fun s => gap d (l s) s i * f s i) =ᶠ[𝓝 t] (fun s => c i * f s (finRotate k i))
      from he.mono fun s hs => (hs i).symm)
  have h := hd.unique ((gap_deriv (d := d) hl i).mul (hf i))
  rw [show c i = gap d (l t) t i*f t i / f t (finRotate k i) from
    (eq_div_iff (hn _)).mpr (he.self_of_nhds i)] at h
  unfold change
  field_simp [hn i,hn (finRotate k i),hg i] at h ⊢
  linear_combination h

theorem transport_rate (hlo : lo.val = 0) (h0 : f t lo ≠ 0)
    (hl : HasDerivAt l w t) (hf : ∀ i, HasDerivAt (fun s => f s i) (f' i) t)
    (hg : ∀ i, gap d (l t) t i ≠ 0) (hr : res (gap d (l t) t) ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, ∀ i, c i * f s (finRotate k i) = gap d (l s) s i * f s i) :
    rate (gap d (l t) t) (change d (l t) w t) =
      f' lo / f t lo - ∑ i, mass (gap d (l t) t) i * (f' i / f t i) :=
  gap_rate (Z := fun i => f' i/f t i) hlo hg hr
    (increments hl hf hg (vector_ne hlo h0 hg he.self_of_nhds) he)

theorem correction_rate (hlo : lo.val = 0) (h0 : ∀ᶠ s in 𝓝 t, f s lo = 1)
    (hl : HasDerivAt l w t) (hf : ∀ i, HasDerivAt (fun s => f s i) (f' i) t)
    (hg : ∀ i, gap d (l t) t i ≠ 0) (hr : res (gap d (l t) t) ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, ∀ i, c i * f s (finRotate k i) = gap d (l s) s i * f s i)
    (hv : ∀ i, c i * V (finRotate k i) - gap d (l t) t i * V i = f' i + L * f t i) :
    rate (gap d (l t) t) (change d (l t) w t) = L := by
  have hn := h0.self_of_nhds.trans_ne one_ne_zero
  have hz : f' lo = 0 := (hf lo).unique ((hasDerivAt_const t (1:ℂ)).congr_of_eventuallyEq h0)
  have hs := solvability hg (vector_ne hlo hn hg he.self_of_nhds) hr he.self_of_nhds hv
  rw [transport_rate hlo hn hl hf hg hr he,hz,zero_div,hs,sub_neg_eq_add,zero_add]

end Pole
end ReturnLaws
