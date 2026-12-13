module

public import Squeezing.WaveQuantumHPParity
public import Squeezing.WaveQuantumSpinApproximation

@[expose] public section

/-!
# Zero transverse mean for the exact spin evolution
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

theorem realizes_anti (h : Realizes e A X) (h' : Realizes e B Y)
    (ha : Anti A B) : Anti X Y := by
  have he := h.mul h'
  rw [ha] at he
  apply he.unique
  intro v
  funext m
  rw [LinearMap.neg_apply,Pi.neg_apply,neg_apply,←h'.mul h]
  exact inner_neg_right _ _

theorem realizes_commute (h : Realizes e A X) (h' : Realizes e B Y)
    (ha : Commute A B) : Commute X Y := by
  have he := h.mul h'
  rw [ha.eq] at he
  exact he.unique (h'.mul h)

variable [Fintype ι] {S : Spins ι (E →L[ℂ] E)}

theorem Representation.reflect_pair (h : Representation M e S)
    (hr : Realizes e (reflect ι) X) (i j : ι) (a : Axis) : Commute X (S i a*S j a) := by
  by_cases ha : a=.x
  · subst a
    have hf (k : ι) := realizes_commute hr (h k .x)
      ((reflect_axial M k).smul_right ((M:ℂ)⁻¹))
    exact (hf i).mul_right (hf j)
  exact (realizes_anti hr (h i a) (reflect_matrix M i ha)).pair
    (realizes_anti hr (h j a) (reflect_matrix M j ha))

theorem Representation.reflect_generator (h : Representation M e S)
    (hr : Realizes e (reflect ι) X) (s : ℝ) (G : Bonds ι) : Commute X (generator s G S) := by
  have hl (a : Axis) : Commute X (layer G S a) := by
    unfold layer component
    apply Commute.sum_right
    intro i _
    apply Commute.sum_right
    intro j _
    exact (h.reflect_pair hr i j a).smul_right _
  exact (((hl _).add_right (hl _)).add_right (hl _)).smul_right _

theorem reflected_centered (hr : Realizes e (reflect ι) X) (hy : Anti X Y) :
    coeff e (Y (e 0)) 0 = 0 := by
  have hy' : X (Y (e 0)) = -Y (e 0) := by
    rw [←mul_apply_eq_comp,hy,neg_apply,mul_apply_eq_comp,reflect_vacuum hr]
  have hz := hr.coeff_apply (Y (e 0)) 0
  rw [hy',reflect_apply,parity_zero,one_mul,coeff,inner_neg_right] at hz
  exact neg_eq_self.mp hz

theorem Representation.centered (h : Representation M e S) (s : ℝ) (G : Bonds ι) (t : ℝ)
    (i : ι) {a : Axis} (ha : a ≠ .x) :
    coeff e (solution s G S t i a (e 0)) 0 = 0 := by
  obtain ⟨X,hx,_⟩ := reflect_realize e
  have hc (u : ℝ) : Commute X (evolve (generator s G S) u) :=
    ((h.reflect_generator hx s G).smul_right u).exp_right
  have hm := realizes_anti hx (h i a) (reflect_matrix M i ha)
  apply reflected_centered hx
  rw [Anti,solution,conjugate_apply,←mul_assoc,←mul_assoc,(hc t).eq,mul_assoc _ X,hm,
    mul_neg,neg_mul,mul_assoc _ _ (evolve _ (-t)),mul_assoc _ X,(hc (-t)).eq]
  simp only [mul_assoc]

open WaveLocalization

variable [CompleteSpace E] [PseudoMetricSpace ι] {s t C d p K b : ℝ} {G : Bonds ι}

theorem Representation.profile (h : Representation M e S) (hm : 0 < M) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (hb : 4*Real.exp (speed K (budget C d p)*t) ≤ b)
    {a : ι → Axis} (ha : ∀ i, a i ≠ .x) :
    ExcitationProfile e p b (transverse ((M:ℝ)/2) G S t e a) :=
  (h.physical hm).profile (h.polarized hm) hg g hp hk hG ht hb
    (fun i => h.centered _ _ _ _ (ha i))

end HP
end Spin
end Squeezing.WaveQuantum
