module

public import Squeezing.WaveQuantumHPGenerator

@[expose] public section

/-!
# A norm-controlled Schrödinger path for the auxiliary Hamiltonian
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

variable [Fintype ι] {S : Spins ι (E →L[ℂ] E)} {x y q q' : E}
variable {D Z : ι → ι → ℝ}

variable {t : ℝ} {V W : ℝ → E}
open WaveLocalization

/-- Here `L` is the per-letter creation estimate. One high moment
gives simultaneous control of every residual on the path. -/
structure Path (M : ℕ) (R : ℝ) (r : ℕ) (D Z : ι → ι → ℝ)
    (e : HilbertBasis (Config ι) ℂ E) (t L : ℝ) (k : ℕ) (V : ℝ → E) : Prop where
  equation : ∀ u ∈ Set.Icc 0 t, Equation M R r D Z e V u
  moment : ∀ u ∈ Set.Icc 0 t, Moment e L (2*k+2) (V u)

/-- On square-summable coefficient sequences this is inversion of
the basis transform. Its value elsewhere is immaterial. -/
def vector (e : HilbertBasis (Config ι) ℂ E) (v : Config ι → ℂ) : E := by
  classical
  exact if h : ∃ x, coeff e x = v then h.choose else 0

omit [Fintype ι] in
theorem coeff_vector (e : HilbertBasis (Config ι) ℂ E) (hv : Limited v L) :
    coeff e (vector e v) = v := by
  classical
  rw [vector,dite_eq_left (synthesize e hv)]
  exact (synthesize e hv).choose_spec

def correction (M : ℕ) (R : ℝ) (r : ℕ) (D Z : ι → ι → ℝ)
    (e : HilbertBasis (Config ι) ℂ E) (V : ℝ → E) (t : ℝ) (i j : ι) :=
  -vector e (errorAction M R r D Z i j (coeff e (V t)))

theorem Path.error (h : Path M R r D Z e t L k V) (hm : 0 < M) (hR : 4 ≤ R)
    {u : ℝ} (hu : u ∈ Set.Icc 0 t) (i j : ι) :
    Limited (errorAction M R r D Z i j (coeff e (V u)))
      (34*(|D i j|+|Z i j|)*pairTail M R L k) :=
  raw_rare hm hR r _ _ (h.moment u hu i) (h.moment u hu j)

theorem Path.correction (h : Path M R r D Z e t L k V) (hm : 0 < M) (hR : 4 ≤ R)
    {u : ℝ} (hu : u ∈ Set.Icc 0 t) (i j : ι) :
    coeff e (HP.correction M R r D Z e V u i j) = -errorAction M R r D Z i j (coeff e (V u)) := by
  rw [HP.correction,coeff_neg,coeff_vector e (h.error hm hR hu i j)]

theorem Path.deriv (h : Path M R r D Z e t L k V) (hs : Representation M e S)
    (hm : 0 < M) (hR : 4 ≤ R) {u : ℝ} (hu : u ∈ Set.Icc 0 t) :
    HasDerivAt V (Spin.drift (generator (size M) (xxz D Z) S) (V u)
      (HP.correction M R r D Z e V u)) u :=
  (h.equation u hu).deriv hs hm (h.correction hm hR hu)

variable [CompleteSpace E] [DecidableEq ι]

theorem Path.onInputs (h : Path M R r D Z e t L k V) (h' : Path M R r D Z e t L k W)
    (hs : Representation M e S) (hm : 0 < M) (hR : 4 ≤ R) (hk : 0 < k)
    {u : ℝ} (hu : u ∈ Set.Icc 0 t) (i j : ι) :
    OnInputs S {i,j} (V u) (W u) (HP.correction M R r D Z e V u i j)
      (HP.correction M R r D Z e W u i j) := by
  obtain ⟨X,hx,hl,hv,hw⟩ :=
    raw_onInputs (i:=i) (j:=j) (r:=r) (J:=D i j) (U:=Z i j) hs hm (by linarith : 0 < R)
      hk (h.moment u hu) (h'.moment u hu) (coeff_vector e (h.error hm hR hu i j))
      (coeff_vector e (h'.error hm hR hu i j))
  exact ⟨fun n => -X n,fun n => (hx n).neg,fun n l hl' a => (hl n l hl' a).neg_right,hv.neg,hw.neg⟩

theorem Path.inner_derivative (h : Path M R r D Z e t L k V) (h' : Path M R r D Z e t L k W)
    (hs : Representation M e S) (hm : 0 < M) (hR : 4 ≤ R) (hk : 0 < k)
    (hg : Symmetric (xxz D Z)) {u : ℝ} (hu : u ∈ Set.Icc 0 t) :
    HasDerivAt (fun v => ⟪V v,W v⟫_ℂ) 0 u := by
  let O (_ : ℝ) := (1 : E →L[ℂ] E)
  have ho : HasDerivAt O (bracket (O u) (generator (size M) (xxz D Z) S)) u := by
    simp only [O,bracket,one_mul,mul_one,sub_self]
    exact hasDerivAt_const _ _
  have hh := element_derivative ((hs.physical hm).skew hg) ho
    (h.deriv hs hm hR hu) (h'.deriv hs hm hR hu)
  have he (i j : ι) :=
    (h.onInputs h' hs hm hR hk hu i j).cancel (xxz D Z) (size M) u []
  simp only [product,List.map_nil,List.prod_nil,one_apply_eq_self] at he
  simpa only [O,response,one_apply_eq_self,he,sub_self,sum_const_zero,mul_zero] using hh

theorem Path.norm (h : Path M R r D Z e t L k V)
    (hs : Representation M e S) (hm : 0 < M) (hR : 4 ≤ R) (hk : 0 < k)
    (hg : Symmetric (xxz D Z)) {u : ℝ} (hu : u ∈ Set.Icc 0 t) :
    ‖V u‖ = ‖V 0‖ := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun v => ⟪V v,V v⟫_ℂ)
    (f':=fun _ => 0)
    (fun v hv => (h.inner_derivative h hs hm hR hk hg hv).hasDerivWithinAt)
    (fun _ _ => (norm_zero (E:=ℂ)).le) (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr (hu.1.trans hu.2)) hu
  rw [zero_mul] at he
  have he' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he'
  have hh := congrArg (fun z : ℂ => ‖z‖) he'
  simp only [norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

end HP
end Spin
end Squeezing.WaveQuantum
