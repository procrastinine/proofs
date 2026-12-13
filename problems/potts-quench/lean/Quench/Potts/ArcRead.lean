module

public import Quench.Potts.Marks.ArcTraces
public import Quench.Potts.Marks.Matrix

/-!
# The normalized heat pair in the simultaneous row basis

The shift of the Hamiltonian cancels in a finite thermal reading.
With the ground energy as shift, the heat and the square use the
same spin matrix and the same spatial phases.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix Real SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ} [NeZero n]

theorem Spatial.read_ground [Nonempty C] (e t u : ℝ) (f g : C → ℝ) (j : Fin n) (E : ℝ) :
    read e t u f g j.val n =
      trace (Twist.site (n := n) 0 f * heat (finRotate n) E t * Twist.site j g *
        heat (finRotate n) E u) / trace (heat (finRotate n) E (t+u) (C := C)) := by
  rw [read_eq,marked,ring]
  simp only [Quench.Potts.heat_eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    add_mul,exp_add]
  field_simp

namespace RowSpectrum

variable [Nonempty C] {S : RowSpectrum C n} (h : S.Orthonormal)
  {M m k : ℕ} {l : ℝ} {P : Bulk l} (D : Calibrated C P)

local notation "X" => (Fin n → C)
local notation "Ω" => ringVacuum C n

def markedSum (S : RowSpectrum C n) (f : C → ℝ) (j : Fin n) (W : X → X → ℝ) :=
  ∑ i, ∑ b, (↑(W i b * ‖S.spin f i b‖^2):ℂ) * star (S.ratio i b ^ j.val)

omit [Nonempty C] in
theorem markedSum_sub (S : RowSpectrum C n) (f : C → ℝ) (j : Fin n)
    (V W : X → X → ℝ) :
    S.markedSum f j V - S.markedSum f j W =
      S.markedSum f j (fun i b => V i b - W i b) := by
  simp only [markedSum,sub_mul,Complex.ofReal_sub,sum_sub_distrib]

include h

theorem Orthonormal.hot_expansion (l t u : ℝ) (f : C → ℝ) (j : Fin n) :
    (↑(trace (Twist.site (n := n) 0 f * heat (C := C) (finRotate n) (Ω).energy (t / velocity l) *
        Twist.site j f * heat (C := C) (finRotate n) (Ω).energy (u / velocity l))):ℂ) =
      S.markedSum f j (fun i b => S.hot l u i * S.hot l t b) := by
  have he (B : Matrix X X ℝ) : ((trace B : ℝ):ℂ) = trace (B.map Complex.ofRealHom) := by
    simp [Matrix.trace]
  rw [he,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,h.trace_eq,markedSum]
  refine sum_congr rfl fun i _ => ?_
  erw [← Matrix.mulVec_mulVec,(S.line i).heat_action Ω l u,Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    ← h.resolve ((Twist.site j f).map Complex.ofReal *ᵥ (S.line i).v),
    Matrix.mulVec_sum,Matrix.mulVec_sum,dotProduct_smul,dotProduct_sum,
    smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  erw [Matrix.mulVec_smul,(S.line b).heat_action Ω l t,Matrix.mulVec_smul,
    Matrix.mulVec_smul,dotProduct_smul,dotProduct_smul]
  have hw : S.spin f i b * star (S.spin f i b) = ((‖S.spin f i b‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hv : S.entry (fun x => f (x j)) b i = star (S.ratio i b ^ j.val * S.spin f i b) := by
    rw [S.entry_swap,S.spin_site]
  simp only [Complex.ofReal_mul,← hw]
  rw [star_mul] at hv
  unfold entry at hv
  erw [hv]
  simp only [smul_eq_mul,spin,entry,hot,Twist.site]
  ring_nf
  rfl

theorem Orthonormal.hot_read (e t u : ℝ) (f : C → ℝ) (j : Fin n) :
    (↑(Spatial.read e (t/velocity l) (u/velocity l) f f j.val n):ℂ) =
      S.markedSum f j (fun i b => S.hot l u i * S.hot l t b) /
        ↑(heatSize C l n (t+u)) := by
  rw [Spatial.read_ground _ _ _ _ _ _ (Ω).energy,Complex.ofReal_div,h.hot_expansion,
    ← add_div,heatSize]

include D in
theorem Orthonormal.cold_read [NeZero M] (f : C → ℝ) (i : Fin M) (j : Fin n) :
    (↑(correlation P f i j / unmarked C (scale P) (bond l) n M):ℂ) =
      S.markedSum f j (fun a b => S.cold l (M-i.val) a * S.cold l i.val b) /
        ↑(S.squareSize l M) := by
  rw [Complex.ofReal_div,h.correlation_expansion D,← S.squareSize_mul D,
    Complex.ofReal_mul]
  have hg := (pow_pos (growth_pos D n) M).ne'
  have hg' : (↑(growth C P n ^ M):ℂ) ≠ 0 := by exact_mod_cast hg
  have he : (∑ a, ∑ b, ↑(S.strength P f i.val (M-i.val) a b) *
        star (S.ratio a b^j.val) : ℂ) =
      S.markedSum f j (fun a b => S.cold l (M-i.val) a * S.cold l i.val b) *
        ↑(growth C P n ^ M) := by
    simp only [markedSum,Finset.sum_mul,strength,S.base_growth D,mul_pow,cold]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have ht : growth C P n ^ M = growth C P n ^ (M-i.val) * growth C P n ^ i.val :=
      by rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
    rw [ht]
    simp only [Complex.ofReal_mul]
    ring
  rw [he,mul_div_mul_right _ _ hg']

end RowSpectrum

end Quench.Potts
