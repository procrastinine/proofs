import Kpz.Ballistic.BlockDimension

/-!
# Testing a direction by the averages on field eigenspaces

The trace pairing with a central direction depends only on the
trace in each block. Since Lie directions have trace zero, equal
averages force all those traces to vanish.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalOrder
open Kpz.ThermalDefect.Slots.Rectangular

namespace Colours

variable {d n : ℕ} {S : Kpz.LaxFamily.Setting n d} {p q : Fin n → ℝ}

def Frame.sites (F : Frame d) (b : F.Blocks) := univ.filter fun i => F.block i = b

def Frame.total (F : Frame d) (S : Kpz.LaxFamily.Setting n d) (v : Fin n → ℝ)
    (b : F.Blocks) := ∑ i ∈ F.sites b, entries (F.read S v) i

/-- Mean of the diagonal in the eigenspace, in the defining representation. -/
def Frame.average (F : Frame d) (S : Kpz.LaxFamily.Setting n d) (v : Fin n → ℝ)
    (b : F.Blocks) := F.total S v b / (F.sites b).card

lemma Frame.size_ne (F : Frame d) (b : F.Blocks) : ((F.sites b).card : ℝ) ≠ 0 := by
  exact_mod_cast (Finset.card_pos.mpr (show (F.sites b).Nonempty from
    ⟨F.index b,mem_filter.mpr ⟨mem_univ _,F.block_index _⟩⟩)).ne'

lemma Frame.sum_total (F : Frame d) (S : Kpz.LaxFamily.Setting n d) (v : Fin n → ℝ) :
    ∑ b, F.total S v b = 0 := by
  rw [show ∑ b, F.total S v b = ∑ i, entries (F.read S v) i from
    sum_fiberwise univ F.block _,sum_entries,F.traceless,Complex.zero_re]

variable {F : Frame d} [NeZero d]

theorem averages_iff (F : Frame d) (S : Kpz.LaxFamily.Setting n d) (v : Fin n → ℝ) :
    (∃ a b, F.average S v a ≠ F.average S v b) ↔ ∃ b, F.total S v b ≠ 0 := by
  constructor
  · rintro ⟨a,b,h⟩
    by_contra! hz
    exact h (by simp [Frame.average,hz])
  rintro ⟨b,hb⟩
  by_contra! he
  have hs (a : F.Blocks) : F.total S v a = ∑ _i ∈ F.sites a, F.average S v b := by
    rw [sum_const,nsmul_eq_mul,← he a b,Frame.average,mul_div_cancel₀ _ (F.size_ne a)]
  have ht := F.sum_total S v
  simp_rw [hs,Frame.sites] at ht
  rw [sum_fiberwise,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact hb ((div_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left
    (by exact_mod_cast NeZero.ne d))).resolve_right (F.size_ne b))

lemma block_pair (hS : IsDefiningSU S) (hp : F.Adapted S p)
    (x : Drude.center (algebra S) p × ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ x.1.val = ∑ b, F.total S v b * F.values S p x b := by
  have hd : v ⬝ᵥ x.1.val = ∑ i, entries (F.read S v) i * entries (F.read S x.1) i := by
    have hh := F.pairing hS v x.1
    conv_lhs at hh => rw [(central_form hS hp x.1.property).1]
    simp only [trace,diag_apply,diagR,mul_diagonal] at hh
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,entries] using congrArg Complex.re hh.symm
  calc
    _ = ∑ i, entries (F.read S v) i * F.values S p x (F.block i) := by
      simp only [hd,values_read hS hp,mul_add,sum_add_distrib,← sum_mul,
        sum_entries,F.traceless,Complex.zero_re,zero_mul,add_zero]
    _ = _ := by
      rw [← sum_fiberwise univ F.block (fun i => entries (F.read S v) i *
        F.values S p x (F.block i))]
      refine sum_congr rfl fun b _ => ?_
      rw [Frame.total,sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem block_criterion (hS : IsDefiningSU S) (hp : F.Adapted S p) (v : Fin n → ℝ) :
    (∃ q ∈ Drude.center (algebra S) p, v ⬝ᵥ q ≠ 0) ↔
      ∃ a b, F.average S v a ≠ F.average S v b := by
  rw [averages_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    by_contra! hz
    have he := block_pair hS hp (⟨q,hq⟩,0) v
    exact h (he.trans (by simp [hz]))
  rintro ⟨b,hb⟩
  obtain ⟨x,hx⟩ := values_surjective hS hp (Pi.single b 1)
  refine ⟨x.1,x.1.property,?_⟩
  rw [block_pair hS hp x,hx]
  simpa [Pi.single_apply,mul_ite] using hb

end Colours

end Kpz.Ballistic
