module

public import Statement
public import Proofs.EntryGauge
public import Proofs.PlaneHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Control up to a first possible departure from the attracting neighborhood -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}

def Tiny (H : R.Gauge) (δ : ℝ) :=
  0 < δ ∧ δ < H.r ∧ 2*H.M*δ < H.r ∧ H.L*(2*H.M*δ)/H.μ < H.r

theorem tiny (H : R.Gauge) : Small H.Tiny := by
  filter_upwards [Ioo_mem_nhdsGT H.radius,ScaleLimit.mul_small (2*H.M) H.radius,
    ScaleLimit.mul_small (H.L*(2*H.M)/H.μ) H.radius] with δ hδ ht hu
  exact ⟨hδ.1,hδ.2,ht,by convert hu using 1; ring⟩

structure Walk (H : R.Gauge) (X : ℝ → ℝ) extends Forward R X where
  bound : ∀ t, |X t| ≤ H.r
  cdX : ContDiff ℝ ∞ X

theorem walk (H : R.Gauge) (hx : Stop X H.r) : Nonempty (H.Walk (Stop.reflect X H.r)) := by
  have hd := Stop.reflect_cd H.radius hx
  obtain ⟨_,hl⟩ := Stop.reflect_lipschitz H.radius hx
  obtain ⟨S⟩ := R.forward hd hl
  exact ⟨⟨S,Stop.reflect_bound H.radius hx,hd⟩⟩

namespace Walk
variable (F : H.Walk X)

def W (i : Vec q) (δ e s : ℝ) :=
  (F.run ((i,(D i).a),e) ((D i).w₀,δ • (D i).θ) s).1

def Y (i : Vec q) (δ e s : ℝ) :=
  (F.run ((i,(D i).a),e) ((D i).w₀,δ • (D i).θ) s).2

def loc (X : ℝ → ℝ) (P : Passage n d m) (e s : ℝ) := P.a + X (e*s)
def args (i : Vec q) (δ e s : ℝ) :=
  (point D i (loc X (D i) e s) e (F.W i δ e s),F.Y i δ e s)

theorem start_w (i : Vec q) (δ e : ℝ) : F.W i δ e 0 = (D i).w₀ := by rw [W,F.init]
theorem start_y (i : Vec q) (δ e : ℝ) : F.Y i δ e 0 = δ • (D i).θ := by rw [Y,F.init]

theorem w_deriv (i : Vec q) (δ e s : ℝ) :
    HasDerivAt (F.W i δ e) (R.pulse (F.args i δ e s)).1 s :=
  ReturnLaws.Flow.fst_deriv (F.ode ((i,(D i).a),e) ((D i).w₀,δ • (D i).θ) s)

theorem y_deriv (i : Vec q) (δ e s : ℝ) :
    HasDerivAt (F.Y i δ e) (R.pulse (F.args i δ e s)).2 s :=
  ReturnLaws.Flow.snd_deriv (F.ode ((i,(D i).a),e) ((D i).w₀,δ • (D i).θ) s)

theorem W_cd (i : Vec q) (δ : ℝ) : ContDiff ℝ ∞ (Function.uncurry (F.W i δ)) :=
  F.cd.fst.comp (f := fun p : ℝ × ℝ => (((i,(D i).a),p.1),((D i).w₀,δ • (D i).θ),p.2))
    (by fun_prop)

theorem Y_cd (i : Vec q) (δ : ℝ) : ContDiff ℝ ∞ (Function.uncurry (F.Y i δ)) :=
  F.cd.snd.comp (f := fun p : ℝ × ℝ => (((i,(D i).a),p.1),((D i).w₀,δ • (D i).θ),p.2))
    (by fun_prop)

theorem args_cd (i : Vec q) (δ : ℝ) : ContDiff ℝ ∞ (Function.uncurry (F.args i δ)) := by
  have hx := F.cdX.comp (f := fun p : ℝ × ℝ => p.1*p.2) (by fun_prop)
  exact (((contDiff_const.prodMk ((contDiff_const.add hx).prodMk contDiff_fst)).prodMk
    (F.W_cd i δ))).prodMk (F.Y_cd i δ)

theorem rhs_cont (i : Vec q) (δ e : ℝ) : Continuous (fun s => R.pulse (F.args i δ e s)) :=
  R.pulse_cd.continuous.comp ((F.args_cd i δ).continuous.comp
    (f := fun s => (e,s)) (by fun_prop))

include F in
theorem loc_mem (i : Vec q) (e s : ℝ) :
    |loc X (D i) e s - (D i).a| ≤ H.r := by
  rw [loc,add_sub_cancel_left]
  exact F.bound _

def distance (i : Vec q) (δ e s : ℝ) :=
  max ‖F.W i δ e s - (D i).w₀‖ ‖F.Y i δ e s‖

theorem distance_cont (i : Vec q) (δ e : ℝ) : Continuous (F.distance i δ e) :=
  ((continuous_iff_continuousAt.mpr fun s => (F.w_deriv i δ e s).continuousAt).sub
    continuous_const).norm.sup
    (continuous_iff_continuousAt.mpr fun s => (F.y_deriv i δ e s).continuousAt).norm

theorem fast (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t)
    (hh : ∀ s ∈ Icc 0 t, F.distance i δ e s ≤ H.r) :
    ‖F.Y i δ e t‖ ≤ 2*H.M*δ * Real.exp (((D i).lam (D i).a + H.μ)*t) := by
  have h₀ : ‖F.Y i δ e 0‖ = δ := by
    rw [F.start_y,norm_smul,Real.norm_eq_abs,abs_of_pos hδ.1,(R.base.entry i hi).unit,mul_one]
  conv_rhs => lhs; rhs; rw [← h₀]
  have hder (s) (hs : s ∈ Icc 0 t) := H.fast_error hi le_rfl (F.loc_mem i e s) he
    (max_le_iff.mp (hh s hs)).1 (max_le_iff.mp (hh s hs)).2
  exact Frozen.free (A := (D i).A₀ (D i).a) (d := (D i).lam (D i).a + H.μ)
    (H.metric _ hi) ht (fun s hs => ⟨_,F.y_deriv i δ e s,(hder s hs).trans
      (mul_le_mul_of_nonneg_right H.close (norm_nonneg _))⟩)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
