import Kpz.Yangian.Coordinates
import Kpz.Yangian.LieMetric

/-!
# Singlet and adjoint selection in a tensor square

Acting with a spin difference on a singlet increases the Casimir by
the adjoint value. Acting on an adjoint summand gives an intertwiner
from two adjoint factors. If a constituent does not occur in that
product, the corresponding spin-difference block vanishes.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.TensorSquare

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type*} [Fintype J] (S : TensorSquare V J)

def Singlet (s : J) : Prop := ∀ a, total (V.T a) * S.P s = 0

lemma second_spin (a : Fin N) :
    ∑ b, adM (total (V.T b)) (adM (total (V.T b)) (diffSpin V a)) =
        (G.Cadj : ℂ) • diffSpin V a := by
  change ∑ b, adM (total (V.T b)) (adM (total (V.T b)) (contrast (V.T a))) =
    (G.Cadj : ℂ) • contrast (V.T a)
  simp only [ad_contrast,← map_sum,← map_smul]
  exact congrArg contrast (V.cas_T a)

lemma no_spin {s : J} (hs : S.Singlet s) (a : Fin N) (X : Two d) :
    adM (total (V.T a)) X * S.P s = total (V.T a) * (X * S.P s) := by
  rw [ad_apply,sub_mul,mul_assoc,mul_assoc,hs a,mul_zero,sub_zero]

lemma total_square (V : Rep G (Fin d)) :
    ∃ z : ℂ, (∑ a, total (V.T a) * total (V.T a)) = z • 1 + (2 : ℂ) • coupling V :=
  total_casimir V

theorem singlet_gap {s j : J} (hs : S.Singlet s) (he : S.graph.Adj j s) :
    S.C j - S.C s = G.Cadj := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨z,hz⟩ := total_square V
  have hval (l : J) : S.P l * (∑ b, total (V.T b) * total (V.T b)) =
      (z + ((S.C l : ℂ) - S.shift)) • S.P l := by
    rw [hz,mul_add,mul_smul_comm,mul_one,mul_smul_comm,S.casimir_right,smul_smul,
      Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sub,add_smul]
    congr 2
    ring
  have hz' : z + ((S.C s : ℂ) - S.shift) = 0 := by
    have hzero : S.P s * (∑ b, total (V.T b) * total (V.T b)) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hh : S.P s * total (V.T b) = 0 := (S.inv s b).trans (hs b)
      rw [← mul_assoc,hh,zero_mul]
    rw [hval] at hzero
    exact (smul_eq_zero.mp hzero).resolve_right (S.nonzero _)
  have hspin : (∑ b, total (V.T b) * total (V.T b)) * (diffSpin V a * S.P s) =
      (G.Cadj : ℂ) • (diffSpin V a * S.P s) := by
    have sh := congrArg (fun X => X * S.P s) (second_spin (V := V) a)
    simp only [Finset.sum_mul,S.no_spin hs,smul_mul_assoc] at sh
    simpa only [Finset.sum_mul,mul_assoc] using sh
  have heq := congrArg (fun X => S.P j * X) hspin
  rw [← mul_assoc,hval,smul_mul_assoc,mul_smul_comm,← mul_assoc] at heq
  have hc := smul_left_injective ℂ ha heq
  have hn : (S.C j : ℂ) - S.C s = G.Cadj := by linear_combination hc - hz'
  exact_mod_cast hn

/-- A spanning matrix family identifying a summand with a copy
of the adjoint representation. -/
structure AdjointSector (j : J) where
  U : Fin N → Two d
  dual : Fin N → Two d
  span : S.P j = ∑ b, U b * dual b
  action : ∀ c b, total (V.T c) * U b =
    Complex.I • ∑ e, (G.f c b e : ℂ) • U e

/-- Zero multiplicity of a summand in the tensor square of
the adjoint representation, expressed by equivariant bilinear maps. -/
def AbsentFromAdjointSquare (j : J) : Prop :=
  ∀ F : Fin N → Fin N → Two d,
    (∀ a b, S.P j * F a b = F a b) →
    (∀ c a b, total (V.T c) * F a b =
      Complex.I • ∑ e, ((G.f c a e : ℂ) • F e b + (G.f c b e : ℂ) • F a e)) →
    ∀ a b, F a b = 0

lemma contrast_comm (V : Rep G (Fin d)) (c a : Fin N) :
    adM (total (V.T c)) (diffSpin V a) =
      Complex.I • ∑ e, (G.f c a e : ℂ) • diffSpin V e := by
  change adM (total (V.T c)) (contrast (V.T a)) =
    Complex.I • ∑ e, (G.f c a e : ℂ) • contrast (V.T e)
  rw [ad_contrast,ad_apply,V.comm,map_smul,map_sum]
  simp only [map_smul]

theorem no_adjoint_edge {j k : J} (hj : S.AbsentFromAdjointSquare j)
    (U : S.AdjointSector k) : ¬ S.graph.Adj j k := by
  let F := fun a b => S.P j * (diffSpin V a * U.U b)
  have hi (a b : Fin N) : S.P j * F a b = F a b := by
    dsimp only [F]
    rw [← mul_assoc,S.idem]
  have he (c a b : Fin N) : total (V.T c) * F a b =
      Complex.I • ∑ e, ((G.f c a e : ℂ) • F e b + (G.f c b e : ℂ) • F a e) := by
    have hc : total (V.T c) * diffSpin V a =
        Complex.I • (∑ e, (G.f c a e : ℂ) • diffSpin V e) + diffSpin V a * total (V.T c) :=
      sub_eq_iff_eq_add.mp (contrast_comm V c a)
    have hp : total (V.T c) * S.P j = S.P j * total (V.T c) := (S.inv j c).symm
    dsimp only [F]
    rw [← mul_assoc,hp,mul_assoc,← mul_assoc (total _),hc,add_mul,
      mul_assoc (diffSpin _ _),U.action]
    simp only [Finset.sum_mul,Finset.mul_sum,mul_add,smul_mul_assoc,mul_smul_comm,
      Finset.sum_add_distrib,smul_add]
  have hz := hj F hi he
  rintro ⟨a,ha⟩
  apply ha
  rw [U.span,Finset.mul_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← mul_assoc,mul_assoc (S.P j)]
  exact mul_eq_zero_of_left (hz a b) _

end Kpz.Yangian.TensorSquare
