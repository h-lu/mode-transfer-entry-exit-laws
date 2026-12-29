module

public import Statement
public import Proofs.WindowCost
public import Proofs.LineCompact
public import Proofs.WindowShear

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The unique incident column in the cyclic coordinates -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open ReturnLaws.Graded Airy
variable {v : Vec n} {w : Row n}

theorem split_lower (hs : SplitPair A T) :
    Below (lowerBlock 2 (T.inverse*A*T) - absc A • (1:Op (n-2))) 0 := by
  intro z hz
  obtain ⟨u,hu,he⟩ := absc_attained (by decide) (groupBlock 2 (T.inverse*A*T))
  have hv := hs.2.2.2 u hu _ ((spectral_shift _ _ _).mp hz)
  rw [Complex.add_re,Complex.ofReal_re,he,← pair_absc hs] at hv
  linarith

theorem incident_top (hs : SplitPair A T) (hv : A v = absc A • v) :
    ∃ u, T (insertAt n 2 0 u) = v := by
  have he : (T.inverse*A*T) (T.inverse v) = absc A • T.inverse v := by
    rw [mul_apply_eq_comp,← mul_apply_eq_comp T,hs.2.1.1,
      one_apply_eq_self,mul_apply_eq_comp,hv,map_smul]
  have hz : sndC 2 n (T.inverse v) = 0 := by
    apply (split_lower hs).invertible.injective
    rw [map_zero,sub_apply,smul_apply,one_apply_eq_self,← snd_block hs.1 hs.2.2.1,he,map_smul,sub_self]
  refine ⟨fstC 2 n (T.inverse v),?_⟩
  have hh := fuse_split 2 (T.inverse v)
  rw [hz,fuse,map_zero,add_zero] at hh
  rw [hh,← mul_apply_eq_comp,hs.2.1.1,one_apply_eq_self]

def ray (f : ℝ → Op n) (t : ℝ) := planeVec 1 (absc (f t))
def incident (W : Window n) (f : ℝ → Op n) (t : ℝ) :=
  W.basis f t (insertAt n 2 0 (ray f t))

theorem Cyclic.column (hc : W.Cyclic f t) (hv : f t v = absc (f t) • v) :
    v = W.p t v • W.incident f t := by
  obtain ⟨u,hu⟩ := incident_top hc.split hv
  have h₁ := first (A := f t) (T := W.basis f t) (L := W.p t) hc.rows u
  have h₂ := second (A := f t) (T := W.basis f t) (L := W.p t) hc.rows u
  rw [hu] at h₁
  rw [hu,hv,map_smul,smul_eq_mul] at h₂
  have he : u = W.p t v • ray f t := by
    rw [ray,planeVec_smul,mul_one,mul_comm (W.p t v)]
    exact planeVec_ext (by rw [fst_planeVec,h₁]) (by rw [snd_planeVec,h₂])
  rw [he,map_smul,map_smul] at hu
  exact hu.symm

theorem Cyclic.observed (hc : W.Cyclic f t) (hv : UnitLine (f t) (absc (f t)) v w) :
    W.p t v ≠ 0 := by
  intro hz
  have he := hc.column hv.1.1
  rw [hz,zero_smul] at he
  have hn := hv.2
  rw [he,norm_zero] at hn
  exact zero_ne_one hn

theorem Cyclic.slope (hc : W.Cyclic f t) (hq : 0 ≤ W.Q f 0 t) :
    W.state f 0 t (ray f t) = axis 0 + Real.sqrt (W.Q f 0 t) • axis 1 := by
  apply planeVec_ext
  · rw [state_fst,ray,fst_planeVec]; simp [axis]
  have hv := congrArg (fun R : Row 2 => R (ray f t)) hc.head
  simp only [ContinuousLinearMap.comp_apply] at hv
  rw [state_snd,hv]
  simp only [ray,fst_planeVec,snd_planeVec,hc.rate,positiveRoot,max_eq_left hq,map_add,
    map_smul,smul_eq_mul]
  simp [axis]


end Window
end ReturnLaws
