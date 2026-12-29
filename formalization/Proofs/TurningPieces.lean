module

public import Statement
public import Proofs.TurningChange

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Regularized phase and growth integrals on the three moving pieces -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

theorem sqrt_max (x : ℝ) : Real.sqrt (max x 0) = Real.sqrt x := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h,Real.sqrt_zero,Real.sqrt_eq_zero_of_nonpos h]

theorem root_piece {f g : E → ℝ → ℝ} {w : ℝ → ℝ}
    (hl : ContDiffAt ℝ ∞ L p) (hr : ContDiffAt ℝ ∞ R p)
    (hg : L p < R p) (hw : ContDiff ℝ ∞ w) (hn : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ w u)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry g) (p,u) ∧ 0 < g p u)
    (he : ∀ᶠ e in 𝓝 p, ∀ u ∈ Icc (0:ℝ) 1, f e (mix (L e) (R e) u) = w u ^ 2 * g e u) :
    ContDiffAt ℝ ∞ (fun e => ∫ t in L e..R e, Real.sqrt (max (f e t) 0)) p := by
  apply piece (g := fun e u => w u * Real.sqrt (g e u)) hl hr hg
  · intro u hu
    exact (hw.contDiffAt.comp (p,u) contDiffAt_snd).mul ((hd u hu).1.sqrt (hd u hu).2.ne')
  filter_upwards [he] with e hq u hu
  simp only [hq _ hu,sqrt_max,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hn _ hu)]

namespace Profile
variable (h : Profile Q p a b)
include h

theorem middle :
    ContDiffAt ℝ ∞ (fun e => theta (Q e) (h.L e) (h.R e)) p := by
  let g := fun e u => ((h.R e-h.L e)*(3-2*u))*((h.R e-h.L e)*(1+2*u))*
    h.factor e (mix (h.L e) (h.R e) u)
  apply root_piece (f := fun e t => -Q e t) (g := g) (w := fun u => u*(1-u))
    h.left h.right h.gap (by fun_prop) (fun _ hu => mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
  · intro u hu
    have hx := mix_mem h.gap.le hu
    have ht := Icc_subset_Icc h.low.le h.high.le hx
    have hv := (h.cd ht).comp (p,u) (f := fun z : E × ℝ =>
      (z.1,mix (h.L z.1) (h.R z.1) z.2)) (contDiffAt_fst.prodMk (mix_cd h.left h.right u))
    have hd := (h.right.sub h.left).comp (p,u) contDiffAt_fst
    have hs := (contDiffAt_const (c := (2:ℝ))).mul
      (contDiffAt_snd (p := (p,u)) (𝕜 := ℝ) (n := ∞))
    have hp := sub_pos.mpr h.gap
    exact ⟨((hd.mul (contDiffAt_const.sub hs)).mul (hd.mul (contDiffAt_const.add hs))).mul hv,
      mul_pos (mul_pos (mul_pos hp (by linarith [hu.2])) (mul_pos hp (by linarith [hu.1])))
        (h.positive ht)⟩
  filter_upwards [h.equation] with e he u _
  dsimp only [g]
  rw [he,start,← neg_sub (h.R e) (mix _ _ _),stop]
  ring

theorem before :
    ContDiffAt ℝ ∞ (fun e => ∫ t in a..h.L e, positiveRoot (Q e) t) p := by
  let g := fun e u => ((h.L e-a)*(1+2*u))*(h.R e-mix a (h.L e) u)*h.factor e (mix a (h.L e) u)
  apply root_piece (f := Q) (g := g) (w := fun u => 1-u) contDiffAt_const h.left h.low
    (by fun_prop) (fun _ hu => sub_nonneg.mpr hu.2)
  · intro u hu
    have hx := mix_mem h.low.le hu
    have ht := Icc_subset_Icc le_rfl h.mem_l.2 hx
    have hm := mix_cd (L := fun _ => a) contDiffAt_const h.left u
    have hv := (h.cd ht).comp (p,u) (f := fun z : E × ℝ =>
      (z.1,mix a (h.L z.1) z.2)) (contDiffAt_fst.prodMk hm)
    have hd := h.left.comp (p,u) contDiffAt_fst
    have hs := h.right.comp (p,u) contDiffAt_fst
    exact ⟨((((hd.sub contDiffAt_const).mul (contDiffAt_const.add
      (contDiffAt_const.mul contDiffAt_snd))).mul (hs.sub hm)).mul hv),
      mul_pos (mul_pos (mul_pos (sub_pos.mpr h.low) (by linarith [hu.1]))
        (sub_pos.mpr (hx.2.trans_lt h.gap))) (h.positive ht)⟩
  filter_upwards [h.equation] with e he u _
  dsimp only [g]
  rw [he,← neg_sub (h.L e) (mix _ _ _),stop]
  ring

theorem after_turn :
    ContDiffAt ℝ ∞ (fun e => ∫ t in h.R e..b, positiveRoot (Q e) t) p := by
  let g := fun e u => (mix (h.R e) b u-h.L e)*((b-h.R e)*(3-2*u))*h.factor e (mix (h.R e) b u)
  apply root_piece (f := Q) (g := g) (w := fun u => u) h.right contDiffAt_const h.high
    contDiff_id (fun _ hu => hu.1)
  · intro u hu
    have hx := mix_mem h.high.le hu
    have ht := Icc_subset_Icc h.mem_r.1 le_rfl hx
    have hm := mix_cd (R := fun _ => b) h.right contDiffAt_const u
    have hv := (h.cd ht).comp (p,u) (f := fun z : E × ℝ =>
      (z.1,mix (h.R z.1) b z.2)) (contDiffAt_fst.prodMk hm)
    have hd := h.left.comp (p,u) contDiffAt_fst
    have hs := h.right.comp (p,u) contDiffAt_fst
    exact ⟨((hm.sub hd).mul ((contDiffAt_const.sub hs).mul
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_snd)))).mul hv,
      mul_pos (mul_pos (sub_pos.mpr (h.gap.trans_le hx.1))
        (mul_pos (sub_pos.mpr h.high) (by linarith [hu.2]))) (h.positive ht)⟩
  filter_upwards [h.equation] with e he u _
  dsimp only [g]
  rw [he,start]
  ring

end Profile

end Turning
end ReturnLaws
