module

public import Kpz.Profile.WaveSchurColumns
public import Kpz.Profile.WaveSchurDivision
public import Kpz.Profile.WaveSquareAct

/-!
# The regular part of the Cauchy kernel
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.ComplexKernel

open UniformColour.Certificate.Square.Circle
open HalfLine Axis

attribute [local instance] nontrivial_space
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L)


def correction : Kernels :=
  ⟨fun p => 2 * coordinate p.2 * quotient (M b L) (coordinate p.1,coordinate p.2),
    continuous_iff_continuousAt.mpr fun p => by
      have he : ContinuousAt (fun q : Point × Point => (coordinate q.1, coordinate q.2)) p :=
        (coordinate.continuous.continuousAt.comp continuousAt_fst).prodMk
        (coordinate.continuous.continuousAt.comp continuousAt_snd)
      exact (continuousAt_const.mul (coordinate.continuous.continuousAt.comp
        continuousAt_snd)).mul ((continuous_quotient h hL
          (p:=(coordinate p.1,coordinate p.2)) ⟨nz _,nz _⟩).comp
            (f:=fun q : Point × Point => (coordinate q.1,coordinate q.2)) he)⟩

lemma formula (x y : Point) : (mode 1 y-mode 1 x) * correction h hL (x,y) =
    2 * mode 1 y * (M b L (mode 1 x,mode 1 y) - 1) := by
  change (coordinate y-coordinate x) * (2 * coordinate y *
    ((M b L (coordinate x,coordinate y)-1)/(coordinate y-coordinate x))) =
      2 * coordinate y * (M b L (coordinate x,coordinate y)-1)
  by_cases he : coordinate y = coordinate x
  · rw [he,unit h hL (nz x),sub_self,sub_self,zero_mul,mul_zero]
  · rw [mul_left_comm,mul_div_cancel₀ _ (sub_ne_zero.mpr he)]

lemma conj_pair (a : ℕ → ℝ) (t c : ℝ) (z : ℂ) (n : ℕ) :
    (conj (g a t c z n),conj (j a t c z n)) = pair a t c (conj z) n := by
  unfold g j
  induction n with
  | zero =>
    simp only [pair,weight,map_mul,map_inv₀,map_pow,map_add,map_div₀,map_neg,
      Complex.conj_ofReal,← Complex.exp_conj,map_ofNat]
  | succ n ih =>
    rw [pair,pair,← ih]
    simp only [map_mul,map_add,map_inv₀,map_div₀,Complex.conj_ofReal]

lemma reflected (a : ℕ → ℝ) (t c : ℝ) (x : Point) (n : ℕ) :
    conj (j a t c (coordinate x) n) = coordinate x * g a t c (coordinate x) n ∧
    conj (g a t c (coordinate x) n) = coordinate x * j a t c (coordinate x) n := by
  have hv : conj (coordinate x) = (coordinate x)⁻¹ :=
    (Circle.coe_inv_eq_conj _).symm.trans (Circle.coe_inv _)
  have he := conj_pair a t c (coordinate x) n
  rw [hv,Prod.mk.injEq] at he
  constructor
  · rw [he.2]
    change j a t c (coordinate x)⁻¹ n = _
    rw [reversal _ _ _ (inv_ne_zero (nz x)),inv_inv]
  · rw [he.1,reversal _ _ _ (nz x),mul_inv_cancel_left₀ (nz x)]
    rfl

def upper (b : ℝ → ℕ → ℝ) (L : ℝ) (n : ℕ) := (displayed (b L) L (scale b L) n).1
def lower (b : ℝ → ℕ → ℝ) (L : ℝ) (n : ℕ) := (displayed (b L) L (scale b L) n).2

def tensor (f g : Functions) : Kernels :=
  ⟨fun p => f p.1 * conj (g p.2), by fun_prop⟩

def piece (b : ℝ → ℕ → ℝ) (L : ℝ) (n : ℕ) : Kernels :=
  (2*b L n) • tensor (upper b L n) (lower b L n) +
  (2*b L (n+1)) • tensor (lower b L n) (upper b L n)

lemma piece_value (b : ℝ → ℕ → ℝ) (L : ℝ) (n : ℕ) (p : Point × Point) :
    piece b L n p =
    2 * coordinate p.2 * term (b L) L (scale b L) (coordinate p.1) (coordinate p.2) n := by
  have hf (x : Point) : upper b L n x = g (b L) L (scale b L) (coordinate x) n :=
    congrArg Prod.fst (values (b L) L (scale b L) n x)
  have hg (x : Point) : lower b L n x = j (b L) L (scale b L) (coordinate x) n :=
    congrArg Prod.snd (values (b L) L (scale b L) n x)
  have hr := reflected (b L) L (scale b L) p.2 n
  simp only [piece,ContinuousMap.add_apply,ContinuousMap.smul_apply,Complex.real_smul,
    tensor,ContinuousMap.coe_mk,hf,hg,hr.1,hr.2,term]
  push_cast
  ring

end Kpz.Profile.Schur.ComplexKernel
