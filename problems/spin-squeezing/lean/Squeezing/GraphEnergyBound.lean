module

public import Squeezing.GraphEnergyLocal

@[expose] public section

/-!
# The quadratic spin bound

The first inequality applies to any triple of symmetric matrices.
Applying it twice and truncating the negative spectrum gives a bound
in terms of the squared Frobenius norms and the absolute diagonals
whenever each matrix is bounded above by the identity.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {x y z : Mat N}

theorem quadratic (hx : x.IsSymm) (hy : y.IsSymm) (hz : z.IsSymm) (v : Space N) :
    expval (V x y z) v ≤ N/8*‖v‖^2 + expval (V (x^2) (y^2) (z^2)) v/2 +
      ((frob x+frob y+frob z)/4 + (diag x+diag y+diag z)/2)*‖v‖^2 := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => local_bound x y z i v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.sum_div,←Finset.sum_mul,rowSq,rowForm] at hh
  rw [evaluate,evaluate,component_norms x_axis hx,component_norms y_axis hy,
    component_norms z_axis hz,component_rows,component_rows,component_rows,
    eval_sum,eval_sum,eval_sum]
  unfold frob diag
  linarith only [hh]

theorem frob_le_trace (hx : x.IsSymm) (hp : (x-x^2).PosSemidef) :
    frob x ≤ x.trace := by
  have hh := hp.trace_nonneg
  rwa [Matrix.trace_sub,trace_square hx,sub_nonneg] at hh

theorem positive_bound (hx : x.PosSemidef) (hy : y.PosSemidef) (hz : z.PosSemidef)
    (h₁ : (x-x^2).PosSemidef) (h₂ : (y-y^2).PosSemidef) (h₃ : (z-z^2).PosSemidef)
    (v : Space N) :
    expval (V x y z) v ≤ (N/4+3/2*(x.trace+y.trace+z.trace))*‖v‖^2 := by
  have sx := Matrix.isHermitian_iff_isSymm.mp hx.isHermitian
  have sy := Matrix.isHermitian_iff_isSymm.mp hy.isHermitian
  have sz := Matrix.isHermitian_iff_isSymm.mp hz.isHermitian
  have hh := quadratic sx sy sz v
  rw [diag_psd hx,diag_psd hy,diag_psd hz] at hh
  have he := add_le_add (add_le_add (frob_le_trace sx h₁) (frob_le_trace sy h₂))
    (frob_le_trace sz h₃)
  linarith only [hh,V_mono h₁ h₂ h₃ v,mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)]

theorem contraction_bound (hx : x.IsSymm) (hy : y.IsSymm) (hz : z.IsSymm)
    (h₁ : (x^2-(x^2)^2).PosSemidef) (h₂ : (y^2-(y^2)^2).PosSemidef)
    (h₃ : (z^2-(z^2)^2).PosSemidef) (v : Space N) :
    expval (V x y z) v ≤
      (N/4+(frob x+diag x/2)+(frob y+diag y/2)+(frob z+diag z/2))*‖v‖^2 := by
  have hh := positive_bound (psd_square hx) (psd_square hy) (psd_square hz) h₁ h₂ h₃ v
  rw [trace_square hx,trace_square hy,trace_square hz] at hh
  linarith only [hh,quadratic hx hy hz v]

theorem spectral_bound (hx : x.IsSymm) (hy : y.IsSymm) (hz : z.IsSymm)
    (h₁ : (1-x).PosSemidef) (h₂ : (1-y).PosSemidef) (h₃ : (1-z).PosSemidef)
    (v : Space N) :
    expval (V x y z) v ≤
      (N/4+(frob x+diag x/2)+(frob y+diag y/2)+(frob z+diag z/2))*‖v‖^2 := by
  obtain ⟨X',sx,bx,tx,cx⟩ := truncate_cost hx h₁
  obtain ⟨Y',sy,by',ty,cy⟩ := truncate_cost hy h₂
  obtain ⟨Z',sz,bz,tz,cz⟩ := truncate_cost hz h₃
  exact (V_mono bx by' bz v).trans ((contraction_bound sx sy sz tx ty tz v).trans
    (mul_le_mul_of_nonneg_right (add_le_add (add_le_add (add_le_add le_rfl cx) cy) cz)
      (sq_nonneg ‖v‖)))

end Squeezing.GraphEnergy
