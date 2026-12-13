module

public import Squeezing.WaveQuantumHPPerturbed

@[expose] public section

/-!
# From the restricted oscillator motion to the exact spin fluctuation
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

open DiffuseSpin (Schur len)
variable [CompleteSpace E] [DecidableEq ι] {θ m b : ℝ}

def transferCost (C d p K t θ m b : ℝ) (M : ℕ) (R L : ℝ) (k : ℕ) :=
  let δ := responseCost C d p K t (bondCost M R L k K)
  let η := siteCost M R L k
  (3*((2+m)*(δ+(1+η)*η)))^(1-θ)*(6*b^2*convolution C d p)^θ*volume C d (p*θ)

/-- The readout uses normalized spins, so the bound on the square
of a fluctuation in the usual square-root spin units picks up a
factor `size M`. The hypothesis on the modified readout is an
equality of number-basis coefficients on the evolved vacuum. -/
theorem Path.fluctuation (h : Path M R r D Z e t L k V) (hs : Representation M e S)
    (hm : 0 < M) (hR : 4 ≤ R) (hk : 0 < k) (hg : Symmetric (xxz D Z))
    (g : Growth ι C d) (hp : d < p) (hG : coupling D Z p K) (hK : 0 ≤ K)
    (ht : 0 ≤ t) (hθ : d < p*θ) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (h0 : V 0 = e 0) (hm' : 0 ≤ m)
    {a : ι → Bool} {Y F : ι → E} {T : E ≃ₗᵢ[ℂ] E} {v : ι → ℝ → E}
    (hv : ∀ j, Path M R r D Z e t L k (v j)) (hn : ∀ j, ‖v j 0‖ ≤ 1)
    (hf : ∀ j, F j = (m:ℂ) • v j 0) (hT : ∀ j, T (v j 0)=v j t)
    (hy : ∀ i, coeff e ((Real.sqrt (size M):ℂ) • T (Y i)) =
      modified M R r i (a i) (coeff e (V t)))
    (hb : 4*Real.exp (speed K (budget C d p)*t) ≤ b)
    (hY : ExcitationProfile e p b Y) (hF : ExcitationProfile e p b F)
    {B : ℝ} {dY : ι → ι → ℝ} (hB : Schur dY B)
    (hd : ∀ i j, Excitation j (coeff e (Y i-F i)) (dY i j))
    (w : ι → ℝ) :
    ‖collectiveVector (fun i => transverse (size M) (xxz D Z) S t e (axis ∘ a) i-F i) w‖^2 ≤
      (B^2+transferCost C d p K t θ m b M R L k)*len w^2 := by
  have hv₀ : ‖V 0‖ ≤ 1 := by rw [h0,e.orthonormal.norm_eq_one]
  have hR' : 0 < R := by linarith
  have ha (i : ι) : axis (a i) ≠ .x := by cases a i <;> decide
  have hz (i : ι) := hs.centered (size M) (xxz D Z) t i (ha i)
  exact (hs.physical hm).fluctuation (a:=axis ∘ a) (hs.polarized hm) hg g hp hK hG.majorized ht
    hθ hl hu (bondCost_nonneg M hR' L k hK) (siteCost_nonneg hm hR' L k) hm'
    (h.perturbed hs hm hR hk hg hG hK hv₀) h0 (fun _ => h.onInputs h hs hm hR hk)
    (fun j => (hv j).perturbed hs hm hR hk hg hG hK (hn j)) hf hT
    (fun j _ => h.onInputs (hv j) hs hm hR hk) hz hb hY hF
    (fun i => h.close hs hm hR ht i (a i) (hy i)) hB hd w

omit [CompleteSpace E] [DecidableEq ι] [PseudoMetricSpace ι] in
theorem unnormalize {X F : ι → E} (M : ℕ) (w : ι → ℝ) {q : ℝ}
    (h : ‖collectiveVector (fun i => X i-F i) w‖^2 ≤ q) :
    ‖collectiveVector (fun i => (Real.sqrt (size M):ℂ) • X i-
      (Real.sqrt (size M):ℂ) • F i) w‖^2 ≤ size M*q := by
  have he : collectiveVector (fun i => (Real.sqrt (size M):ℂ) • X i-
      (Real.sqrt (size M):ℂ) • F i) w =
        (Real.sqrt (size M):ℂ) • collectiveVector (fun i => X i-F i) w := by
    rw [collectiveVector,collectiveVector,smul_sum]
    exact sum_congr rfl fun i _ => by rw [←smul_sub,smul_comm]
  have hp : 0 ≤ size M := by unfold size; positivity
  rw [he,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hp]
  exact mul_le_mul_of_nonneg_left h hp

end HP
end Spin
end Squeezing.WaveQuantum
