module

public import Quench.Thermal.Towers.Exclusion

/-!
# The second Fourier identity on product tests

While the lower matrix may still have infinite mass, the identity
can be tested against functions decreasing at a controlled rate.
Later it will apply to every bounded test.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def transport (D ν : Matrix) (k l : ℕ) := pair ν (D k) (D l)

def Source (o : Offsets) (ν μ : Matrix) :=
  ∀ k l, transport o.P ν k l = ν k l + transport o.E μ k l

private def quad (D ν : Matrix) (f g : ℕ → ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)) :=
  ν p.1.1 p.1.2 * ((D p.2.1 p.1.1 * f p.2.1) * (D p.2.2 p.1.2 * g p.2.2))

variable {ν μ D : Matrix} {f g w u : ℕ → ℝ}

private theorem quad_sum (hn : Positive ν) (hw : Moment ν w)
    (hf : Column D w f) (hg : Column D w g) : Summable (quad D ν f g) := by
  rw [← summable_norm_iff,summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  constructor
  · intro p
    exact ((summable_norm_iff.mp ((hf.sum p.1).norm.mul_norm (hg.sum p.2).norm)).mul_left
      (ν p.1 p.2)).norm
  refine (hn.test hw hf.bound hg.bound).summable.congr fun p => ?_
  rw [term,tensor,absolute,absolute]
  simp only [← Real.norm_eq_abs]
  rw [tsum_mul_tsum_of_summable_norm (hf.sum p.1).norm.norm (hg.sum p.2).norm.norm,
    ← tsum_mul_left]
  exact tsum_congr fun x => by simp only [quad,norm_mul,Real.norm_of_nonneg (hn.nonneg _ _)]

private theorem quad_col (D ν : Matrix) (f g : ℕ → ℝ) (p : ℕ × ℕ) :
    ∑' q, quad D ν f g (q,p) = term (transport D ν) (tensor f g) p := by
  rw [term,transport,pair,total,← tsum_mul_right]
  exact tsum_congr fun q => by rw [term,tensor,tensor,quad];ring

theorem transport_test (hn : Positive ν) (hw : Moment ν w)
    (hf : Column D w f) (hg : Column D w g) : FiniteTest (transport D ν) (tensor f g) := by
  have hh := (Equiv.prodComm _ _).summable_iff.mpr (quad_sum hn hw hf hg)
  exact hh.prod.congr fun p => quad_col D ν f g p

theorem transport_pair (hn : Positive ν) (hw : Moment ν w)
    (hf : Column D w f) (hg : Column D w g) :
    pair ν (act D f) (act D g) = pair (transport D ν) f g := by
  have ht := quad_sum hn hw hf hg
  have hh := (Equiv.prodComm _ _).summable_iff.mpr ht
  calc
    pair ν (act D f) (act D g) = ∑' p, quad D ν f g p := by
      rw [pair,total,ht.tsum_prod]
      refine tsum_congr fun p => ?_
      rw [term,tensor,act,act,tsum_mul_tsum_of_summable_norm (hf.sum p.1).norm
        (hg.sum p.2).norm,← tsum_mul_left]
      rfl
    _ = ∑' p, (quad D ν f g ∘ Equiv.prodComm _ _) p := ((Equiv.prodComm _ _).tsum_eq _).symm
    _ = pair (transport D ν) f g := by
      rw [hh.tsum_prod]
      exact tsum_congr (quad_col D ν f g)

theorem Source.pair {o : Offsets} (h : Source o ν μ) (hn : Positive ν) (hm : Positive μ)
    (hw : Moment ν w) (hu : Moment μ u) (hf : Bound w f) (hg : Bound w g)
    (pf : Column o.P w f) (pg : Column o.P w g)
    (ef : Column o.E u f) (eg : Column o.E u g) :
    pair ν (act o.P f) (act o.P g) = pair ν f g + pair μ (act o.E f) (act o.E g) := by
  rw [transport_pair hn hw pf pg,transport_pair hm hu ef eg]
  have hh := hn.test hw hf hg
  have hk := transport_test hm hu ef eg
  unfold Quench.Tower.pair total
  rw [← hh.summable.tsum_add hk.summable]
  exact tsum_congr fun p => by rw [term,term,term,h,add_mul]

end Quench.Tower
end
