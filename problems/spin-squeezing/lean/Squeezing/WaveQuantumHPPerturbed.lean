module

public import Squeezing.WaveQuantumHPPath

@[expose] public section

/-!
# Size-independent charge and field errors for the auxiliary path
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

variable [PseudoMetricSpace ι] {C d p : ℝ}

def coupling (D Z : ι → ι → ℝ) (p K : ℝ) : Prop :=
  ∀ i j, |D i j|+|Z i j| ≤ K*kernel p i j

omit [Fintype ι] in
theorem coupling.majorized (h : coupling D Z p K) : Majorized (xxz D Z) (kernel p) K := by
  intro a i j
  cases a
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (h i j)
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (h i j)
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (h i j)

def bondCost (M : ℕ) (R L : ℝ) (k : ℕ) (K : ℝ) := 34*K*pairTail M R L k

theorem bondCost_nonneg (M : ℕ) (hR : 0 < R) (L : ℝ) (k : ℕ) (hK : 0 ≤ K) :
    0 ≤ bondCost M R L k K :=
  mul_nonneg (mul_nonneg (by norm_num) hK) (pairTail_nonneg _ hR _ _)

def siteCost (M : ℕ) (R L : ℝ) (k : ℕ) := 16*pairTail M R L k/Real.sqrt (size M)

theorem siteCost_nonneg (hm : 0 < M) (hR : 0 < R) (L : ℝ) (k : ℕ) :
    0 ≤ siteCost M R L k := div_nonneg (mul_nonneg (by norm_num) (pairTail_nonneg _ hR _ _))
      (Real.sqrt_pos.mpr (size_pos hm)).le

theorem Path.small (h : Path M R r D Z e t L k V) (hm : 0 < M) (hR : 4 ≤ R)
    (hG : coupling D Z p K) (hk : 0 ≤ K)
    {u : ℝ} (hu : u ∈ Set.Icc 0 t) (i j : ι) :
    ‖HP.correction M R r D Z e V u i j‖ ≤ bondCost M R L k K*kernel p i j := by
  have hR' : 0 < R := by linarith
  apply norm_of_limited (e:=e) (mul_nonneg (bondCost_nonneg M hR' _ _ hk) (kernel_nonneg _ _ _))
  rw [h.correction hm hR hu i j]
  have h₀ := pairTail_nonneg M hR' L k
  apply (h.error hm hR hu i j).neg.mono (by positivity)
  rw [bondCost,mul_right_comm (34*K),mul_assoc 34 K]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG i j) (by norm_num)) h₀

omit [PseudoMetricSpace ι] in
theorem Path.close (h : Path M R r D Z e t L k V) (hs : Representation M e S)
    (hm : 0 < M) (hR : 4 ≤ R) (ht : 0 ≤ t) (i : ι) (a : Bool)
    (hy : coeff e ((Real.sqrt (size M):ℂ) • y) = modified M R r i a (coeff e (V t))) :
    ‖S i (axis a) (V t)-y‖ ≤ siteCost M R L k := by
  have hh := hs.close hm hR a (h.moment t (Set.right_mem_Icc.mpr ht) i) hy
  rw [←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_comm] at hh
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (size_pos hm))).mpr hh

variable [CompleteSpace E] [DecidableEq ι]

theorem Path.perturbed (h : Path M R r D Z e t L k V) (hs : Representation M e S)
    (hm : 0 < M) (hR : 4 ≤ R) (hk : 0 < k) (hg : Symmetric (xxz D Z))
    (hG : coupling D Z p K) (hK : 0 ≤ K) (h0 : ‖V 0‖ ≤ 1) :
    Perturbed S (xxz D Z) (size M) p t (bondCost M R L k K) V
      (HP.correction M R r D Z e V) :=
  ⟨fun _ hu => (h.norm hs hm hR hk hg hu).le.trans h0,
    fun _ hu => h.deriv hs hm hR hu,fun _ hu => h.small hm hR hG hK hu⟩

theorem Path.signal (h : Path M R r D Z e t L k V) (hs : Representation M e S)
    (hm : 0 < M) (hR : 4 ≤ R) (hk : 0 < k) (hg : Symmetric (xxz D Z))
    (g : Growth ι C d) (hp : d < p) (hG : coupling D Z p K) (hK : 0 ≤ K)
    (ht : 0 ≤ t) (h0 : V 0 = e 0) (h2 : Moment e L 2 (V t)) (i : ι) :
    |covarianceForm (solution (size M) (xxz D Z) S t i .x (e 0)) (e 0)-1| ≤
      responseCost C d p K t (bondCost M R L k K)+L^2/size M := by
  have hn : ‖V 0‖ = 1 := by rw [h0,e.orthonormal.norm_eq_one]
  have hh := (hs.physical hm).signal_transfer hg g hp hK hG.majorized ht
    (bondCost_nonneg M (by linarith : 0 < R) L k hK)
    (h.perturbed hs hm hR hk hg hG hK hn.le) (fun _ => h.onInputs h hs hm hR hk)
    i (hs.signal hm ((h.norm hs hm hR hk hg (Set.right_mem_Icc.mpr ht)).trans hn) (h2 i))
  rwa [h0] at hh

end HP
end Spin
end Squeezing.WaveQuantum
