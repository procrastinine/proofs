import Kpz.ThermalRegister.GradedRate

/-!
# Uniform buffer bound with arbitrary grade depth

Both sweeps lose at most a fixed polynomial depending on the rank,
the dimension bound and the leading coefficient bound. Grade
changes leave the exponential length scale unchanged.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

open DualSectors

variable [Nonempty α] {g : Fin (Sec.k+1) → ℕ} {D : Fin (Sec.k+1) → ℝ}

local notation "σ" => perm (A:=A) Sec
open Real Kpz.Experiment Kpz.Singlet Kpz.ThermalTransport

variable [NeZero d] {η : Bond d} {β B M : ℝ} {R : Gate α d} {r : ℕ}
  {m : Fin (Sec.k+1) → ℝ}

def degree (p r : ℕ) := 6*p+1 + (4*p+4)*(2*r)

lemma enlarged_poly {p : ℕ} (r : ℕ) {s k B n H K T : ℝ}
    (hs : 1 ≤ s) (hk : 0 ≤ k) (hB : 0 ≤ B) (hn : 0 ≤ n)
    (hH : 0 ≤ H) (hT : 0 < T)
    (hb : B ≤ (s+1)^p) (hd : n ≤ (s+1)^p) (hK : H*(2*T)^(2*r) ≤ K) :
    H * enlarged r B n (T*s^2*log (2*s)) k ^2 * n^4 * (k+1) ≤
      K * (s+(k+1))^(degree p r) := by
  let x := s+(k+1)
  have hs' := zero_lt_one.trans_le hs
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h₁ : s+1 ≤ x := by dsimp [x]; linarith
  have h₂ : k+1+1 ≤ x := by dsimp [x]; linarith
  have h₃ : s ≤ x := by dsimp [x]; linarith
  have h₄ : log (2*s) ≤ 2*x := by linarith [Real.log_le_sub_one_of_pos (show 0 < 2*s by positivity)]
  have h₅ : 0 ≤ log (2*s) := Real.log_nonneg (by linarith)
  have hm : T*s^2*log (2*s) ≤ T*x^2*(2*x) := by gcongr
  let w := (k+1+1)*(B*n)^2*(T*s^2*log (2*s))
  have hw : w ≤ 2*T*x^(4*p+4) := by
    calc
      _ ≤ x*(x^p*x^p)^2*(T*x^2*(2*x)) := by
        unfold w
        have hb' : B ≤ x^p := hb.trans (by gcongr)
        have hd' : n ≤ x^p := hd.trans (by gcongr)
        gcongr
      _ = _ := by rw [pow_add, mul_comm 4 p, pow_mul]; ring
  have hw' : 0 ≤ w := by dsimp [w]; positivity
  calc
    _ = (H*B^2*n^4*(k+1))*w^(2*r) := by
      rw [enlarged, mul_comm 2 r, pow_mul]
      unfold w
      ring
    _ ≤ (H*x^(6*p+1))*(2*T*x^(4*p+4))^(2*r) := by
      exact mul_le_mul (polynomial_bound hs (by linarith : 1 ≤ k+1) hB hn hH hb hd le_rfl)
        (pow_le_pow_left₀ hw' hw _) (by positivity) (by positivity)
    _ = H*(2*T)^(2*r)*x^(degree p r) := by
      rw [degree,pow_add x (6*p+1),pow_mul x (4*p+4),mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (pow_nonneg hx _)

variable {s p : ℕ} {T K c H : ℝ}

section
variable {e : ℕ} [NeZero e] {ξ : Bond e} {Q : Gate α e}

theorem GradeBounds.buffer (C : GradeBounds (A:=A) Sec g D B r)
    (hsym : SymmetricBlocks A ξ β Q)
    (L : Blocks C.grading (stepKernel (A:=A) ξ β Q Sec) (T*(s:ℝ)^2*log (2*s)))
    (L' : Blocks C.grading (reverseKernel (A:=A) ξ β Q Sec) (T*(s:ℝ)^2*log (2*s)))
    (hc : 0 < c) (hH : 0 ≤ H) (ht : ThermalRate ξ β c H)
    (hs : 1 ≤ s) (hb : B ≤ ((s:ℝ)+1)^p) (hd : Fintype.card α ≤ (s+1)^p)
    (hT : 0 < T)
    (hk : cost ξ β H * (2*T)^(2*r) ≤ K) (hk' : T / c ≤ K) :
    BufferDecay K (degree p r) s (weightedStep ξ β Q) ∧
    BufferDecay K (degree p r) s (reverseWeight ξ β Q) := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hd' : (Fintype.card α:ℝ) ≤ ((s:ℝ)+1)^p := by exact_mod_cast hd
  have h₁ := cost_nonneg ξ β hH
  have hK : 0 ≤ K := le_trans (by positivity) hk
  have hle (k : ℕ) := mul_le_mul
    (enlarged_poly r hs' (Nat.cast_nonneg k)
      (zero_le_one.trans C.size) (Nat.cast_nonneg _) h₁ hT hb hd' hk)
    (exponential_bound hs' (by positivity : (0:ℝ) ≤ k+1) hc hT hk')
    (exp_pos _).le (show 0 ≤ K * ((s:ℝ)+(k+1))^(degree p r) by positivity)
  exact ⟨fun k => (C.cost_bound hsym ht L L' hH k).1.trans (hle k),
    fun k => (C.cost_bound hsym ht L L' hH k).2.trans (hle k)⟩

end

theorem Graded.buffer (h : Graded (A:=A) Sec g D R.R)
    (C : GradeBounds (A:=A) Sec g D B r) (he : η.h = toCfg S.h)
    (hr : Rotates R A S.V)
    (h₀ : reverseKernel (A:=A) η β R Sec 0 = stepKernel (A:=A) η β R Sec 0)
    (hc : 0 < c) (hH : 0 ≤ H) (ht : ThermalRate η β c H)
    (hs : 1 ≤ s) (hb : B ≤ ((s:ℝ)+1)^p) (hd : Fintype.card α ≤ (s+1)^p)
    (hT : 0 < T)
    (hM : Absorbs (A:=A) Sec R (T*(s:ℝ)^2*log (2*s)))
    (hk : cost η β H * (2*T)^(2*r) ≤ K) (hk' : T / c ≤ K) :
    BufferDecay K (degree p r) s (weightedStep η β R) ∧
    BufferDecay K (degree p r) s (reverseWeight η β R) := by
  obtain ⟨⟨L⟩,⟨L'⟩⟩ := C.both he hr β h h₀ hM
  exact C.buffer (symmetric_blocks he hr β) L L' hc hH ht hs hb hd hT hk hk'

end Kpz.ThermalRegister
