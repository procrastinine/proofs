import Kpz.ThermalCurrent.VertexReachInvisible
import Kpz.ThermalCurrent.VertexQuadraticExchange

/-!
# Observability for reducible Yangian registers

Assign degree one to an ordinary spin and degree two to a level-one
charge. Exchanging the order of a physical spin and the register
changes only the lower-degree terms in the latter. The criterion
therefore applies to the whole register without resolving the
multiplicities in its algebra of operators.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary
open Filter Topology

namespace Reach

variable {ι : Type} {A : ι → Mat α} {g : ι → ℕ} {R : Gate α d}
    {n m : ℕ} {X Y : Mat α}

open Kpz.Profile.Scatter.Gap Quadratic Kpz.ThermalRegister.Casimir

variable [NeZero d] [Nonempty α]

lemma step_norm (R : Gate α d) (X : Mat α) :
    (∑ i, ∑ j, hn (step R i j X)^2) = (d:ℝ) * hn X^2 := by
  change (∑ i, ∑ j, hn (blkM (vcj R.R X) i j)^2) = _
  rw [← hn_sq_blkM,vcj_apply,hn_mul_unitary_right R.unit_right,
    hn_mul_unitary_left R.unit_right,← ip_self,← auxHom_apply,ip_aux,auxHom_apply,
    trR_kron_one,ip_self]

lemma fixed_commutes (hx : Quadratic.singleton R X = X) :
    Commute (auxHom α _ X) R.R := by
  rw [Quadratic.singleton,channel,LinearMap.comp_apply,contract_eq,map_one,one_mul] at hx
  have hc := center_norm_sq (vcj R.R X)
  rw [center_apply,hx] at hc
  have hh : hn (vcj R.R X) = hn (auxHom α (Fin d) X) := by
    rw [vcj_apply,hn_mul_unitary_right R.unit_right,hn_mul_unitary_left R.unit_right,
      auxHom_apply]
  rw [hh] at hc
  have hs : hn (vcj R.R X - auxHom α (Fin d) X)^2 = 0 := by linarith
  have he := sub_eq_zero.mp (hn_eq_zero (sq_eq_zero_iff.mp hs))
  change R.Rᴴ * auxHom α (Fin d) X * R.R = _ at he
  have hy := congrArg (fun M => R.R*M) he
  simp only [← Matrix.mul_assoc,R.unit_right,one_mul] at hy
  exact hy

theorem Triangular.observes {U W : ι → PairM α (Fin d)} (rel : Triangular R A g U W)
    (ha : ∀ i, (A i)ᴴ = A i)
    (hc : ∀ Z, (∀ i, Commute Z (A i)) → ∃ z : ℂ, Z = z • 1)
    (hf : ∀ Z, Commute (auxHom α _ Z) R.R → ∃ z : ℂ, Z = z • 1) :
    invisible R = ⊥ := by
  apply rel.visible ha hc
  intro Z ht hz
  obtain ⟨z,rfl⟩ := hf Z (fixed_commutes hz)
  have he : ntr (z • (1 : Mat α)) = 0 := by rw [ntr,ht,mul_zero]
  rw [ntr_smul,ntr_one,mul_one] at he
  rw [he,zero_smul]

variable (P : Quadratic V α s h)

def charges (P : Quadratic V α s h) (i : Bool × Fin N) :=
  if i.1 then P.J i.2 else P.T i.2

def level (i : Bool × Fin N) := if i.1 then 2 else 1

def dressed (u : ℝ) (t : Bool) (i : Bool × Fin N) : PairM α (Fin d) :=
  if i.1 then
    let B := (u:ℂ) • (P.T i.2 ⊗ₖ 1) + P.J i.2 ⊗ₖ 1
    let F := twist G (fun a => P.T a ⊗ₖ 1) (siteR V) i.2
    if t then B - F else B + F
  else P.T i.2 ⊗ₖ 1 + siteR V i.2

omit [Nonempty α] [NeZero d] in
lemma dressed_lower (u : ℝ) (t : Bool) (i : Bool × Fin N) :
    dressed P u t i - charges P i ⊗ₖ 1 ∈ lower (charges P) level d (level i) := by
  rcases i with ⟨_|_,i⟩
  · simpa only [dressed,charges,level,Bool.false_eq_true,ite_false,add_sub_cancel_left,
      product,List.map_nil,List.prod_nil,siteR] using
      lower_mem (charges P) (g := level) (n := 1) (w := []) (by simp [degree]) (V.T i)
  have hT (a : Fin N) (B : Mat (Fin d)) :
      P.T a ⊗ₖ B ∈ lower (charges P) level d 2 := by
    simpa only [product,List.map_singleton,List.prod_singleton,charges,Bool.false_eq_true,ite_false]
      using lower_mem (charges P) (g := level) (n := 2) (w := [(false,a)])
        (by simp [level,degree]) B
  have hJ : twist G (fun a => P.T a ⊗ₖ 1) (siteR V) i ∈ lower (charges P) level d 2 := by
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ ?_
    rw [siteR,← mul_kronecker_mul,mul_one,one_mul]
    exact hT b _
  have hB := (lower (charges P) level d 2).smul_mem (u:ℂ) (hT i 1)
  cases t
  · simp only [dressed,charges,level,ite_true,Bool.false_eq_true,ite_false]
    rw [add_sub_right_comm,add_sub_cancel_right]
    exact Submodule.add_mem _ hB hJ
  · simp only [dressed,charges,level,ite_true,sub_right_comm,add_sub_cancel_right]
    exact Submodule.sub_mem _ hB hJ

omit [Nonempty α] [NeZero d] in
lemma dressed_pair (u : ℝ) :
    Triangular (P.gate u) (charges P) level (dressed P u false) (dressed P u true) where
  relations
    | (false,i) => (P.rotate u i).eq
    | (true,i) => by
      simpa only [dressed,ite_true,Bool.false_eq_true,ite_false,sub_zero,Complex.ofReal_zero,
        zero_smul,add_zero] using P.exchange u 0 i
  input := dressed_lower P u false
  output := dressed_lower P u true

theorem quadratic_visible (hv : 0 < V.cT) (u : ℝ) :
    invisible (P.gate u) = ⊥ := by
  apply (dressed_pair P u).observes
  · rintro ⟨_|_,i⟩
    · exact P.hermT i
    · exact P.hermJ i
  · intro Z hZ
    exact P.connected Z (fun i => hZ (false,i)) (fun i => hZ (true,i))
  · exact fun Z hZ => P.scalar hv hZ

end Reach
end Kpz.ThermalCurrent
