module

public import Kpz.Profile.WaveSquareProcess
public import Kpz.Profile.WaveSquareEstimate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The rectangle comparison from a family of finite squares

The difference is formed at the level of analytic kernels. Its
curvature is then the difference of the two measurements with the
finite-colour normalization retained.
-/

@[expose] public section

noncomputable section

open Set Filter Metric

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

variable {u x L : ℝ} {n : ℕ} {G : Type} [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [CompleteSpace G] {e : Basis G Space}
  {m : ℝ → ℂ × ℂ → ℂ} {Q : ℕ → ℝ}

def value (u x : ℝ) (g : ℂ × ℂ → ℂ) :=
  -(u^2 * scale u x ^ 2 * (iteratedDeriv 2
    (fun b => g (-(scale u x:ℂ),b)) (-(scale u x:ℂ))).re)

theorem value_sub {f g : ℂ × ℂ → ℂ} (h : Geometry u x)
    (hf : DifferentiableOn ℂ f nonzero) (hg : DifferentiableOn ℂ g nonzero) :
    value u x (f-g) = value u x f - value u x g := by
  have hx := closedBall_mem_nhds (-(scale u x:ℂ)) (show 0 < u/64 from
    div_pos h.positive (by norm_num))
  have hd := iteratedDeriv_fun_sub (n:=2)
    ((physical_analytic h hf).analyticAt hx).contDiffAt
    ((physical_analytic h hg).analyticAt hx).contDiffAt
  simp only [value,Pi.sub_apply,hd,Complex.sub_re]
  ring

/-- A finite-colour clock read by the second derivative at the
spectral anchor of a square. -/
def AtSquare (B Z J : Op Space) (n : ℕ) (L u x Q : ℝ) : Prop :=
  ∃ c g, Process B Z J n L (side u x) c g ∧
    (1-((n:ℝ)^2)⁻¹)*Q = value u x (g (side u x))

theorem comparison (r : Representation e m) (h : Geometry u x)
    (hL : 10^27 ≤ L) (hT : side u x ≤ L)
    (hf : ∀ k, n ≤ k → AtSquare (e.K 0) e.Z e.J k L u x (Q k)) :
    ∃ F, Kernel F L n u x (Q n) (value u x (m (side u x))) := by
  let T := side u x
  have ht : 0 ≤ T := h.side_positive.le
  choose! c g p hc using hf
  have hg (k) (hk : n ≤ k) : DifferentiableOn ℂ (g k T) nonzero :=
    (p k hk).analytic T ⟨ht,le_rfl⟩
  have ha : DifferentiableOn ℂ (m T) nonzero := r.analytic _ ht
  have hm (k) (hk : n ≤ k) : Realized k T (g k T) := (p k hk).realized ht
  have hy (k) (hk : n ≤ k) : Dynamics (g k T - m T) L k T :=
    (p k hk).dynamics r ht
  have h₀ := eventually_ge_atTop n
  refine ⟨g n T - m T, (hg n le_rfl).sub ha, ?_,hy n le_rfl,?_⟩
  · exact Difference.of_dynamics (g:=fun k => g k T) hL ht hT ha hm (h₀.mono hg) (h₀.mono hy)
  · rw [hc n le_rfl]
    exact (value_sub h (hg n le_rfl) ha).symm

end Kpz.Profile.UniformColour.Certificate.Square.Circle
