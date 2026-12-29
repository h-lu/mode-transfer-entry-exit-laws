module

public import Statement
public import Proofs.CornerCutData

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The homogeneous scalar at arbitrary phase including the cosine zeros -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Window
variable {W : Window k}

theorem Chain.positive_constant (hc : G.Chain m a b) (hp : 0 < G.corner m)
    (hh : 0 < h) (hf : G.Homogeneous m a b) :
    ∃ C > 0, G.ConstantEstimate m a b h [] C := by
  obtain ⟨C,hC,he⟩ := hc.homogeneous_cuts hh hf
  have hc₀ := hc.cplus_positive
  refine ⟨2 * G.Cplus m * C,by positivity,?_⟩
  unfold ConstantEstimate
  filter_upwards [he,hc.eta_control C] with e h₀ h₁ u v hu P hP B hB
  obtain ⟨hst,hF,hb⟩ := h₀ u v hu
  have hl : Real.log B = _ := hc.empty_log hF hP.1 hst (chainScale k m e).η
  have hd : |Real.log B - Real.log (G.Cplus m)| ≤ C * (chainScale k m e).η := by
    rw [hl]
    exact hb [] P hP
  simp only [Graded.oscillation,Window.oscillation,List.map_nil,List.prod_nil,mul_one,
    homogeneousValue,ite_eq_right hp.not_gt]
  exact exp_log_error hB hc₀ hd h₁

theorem CornerPair.negative_constant (hw : G.CornerPair m a b W)
    (hh : 0 < h) (hf : G.Homogeneous m a b) :
    ∃ C > 0, G.ConstantEstimate m a b h [W] C := by
  obtain ⟨C,hC,he⟩ := hw.chain.homogeneous_cuts hh hf
  obtain ⟨K,hK,hg⟩ := hw.single_error
  have hc₀ := hw.chain.cplus_positive
  refine ⟨4 * G.Cplus m * (K+C) + 2 * G.Cplus m * K,by positivity,?_⟩
  unfold ConstantEstimate
  filter_upwards [he,hw.chain.eta_control (K+C),hw.chain.eta_tends.eventually hg]
    with e h₀ h₁ h₂ u v hu P hP B hB
  obtain ⟨_,hF,hb⟩ := h₀ u v hu
  obtain ⟨hl,hd⟩ := h₂ _ _ _ P hF hP
  have ha : |Real.log B - Real.log (G.Cplus m)| ≤ (K+C) * (chainScale k m e).η := by
    rw [add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hl (hb [W] P hP))
  simp only [Graded.oscillation,Window.oscillation,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,cosine,homogeneousValue,ite_eq_left hw.negative]
  exact scalar_cos_error hB hc₀ ha h₁ hd

theorem Chain.constant_estimate (hc : G.Chain m a b) (hh : 0 < h)
    (hf : G.Homogeneous m a b) :
    ∃ ws, G.Choice m ws ∧ ∃ C > 0, G.ConstantEstimate m a b h ws C := by
  rcases lt_or_gt_of_ne hc.corner_ne with hn|hp
  · obtain ⟨W,hw⟩ := hc.corner_pair hn
    exact ⟨[W],.inr ⟨hn,W,rfl,hw.pair⟩,hw.negative_constant hh hf⟩
  exact ⟨[],.inl ⟨hp,rfl⟩,hc.positive_constant hp hh hf⟩

end Graded
end ReturnLaws
