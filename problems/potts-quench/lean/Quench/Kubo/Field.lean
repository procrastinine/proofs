module

public import Quench.Kubo.Ring

/-!
# Response to an arbitrary static preparation

For a fixed detector and physical time, the Gibbs reading is an
analytic function of the matrix source in a neighbourhood of zero.
Its derivative is therefore a linear functional on all preparations.
In particular it can be evaluated at a sum of localized spin fields.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

/-- Here B is the term subtracted from the preparing Hamiltonian. -/
def prepared (β : ℝ) (B : Matrix X X ℝ) :=
  NormedSpace.exp (β • ((n * bulkEnergy C) • (1 : Matrix X X ℝ) - H (finRotate n) + B))

def released (β t : ℝ) (f : C → ℝ) (n : ℕ)
    (B : Matrix (Fin n → C) (Fin n → C) ℝ) :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    observe f t (prepared β B) / trace (prepared β B)

def responseForm (β t : ℝ) (f : C → ℝ) (n : ℕ) :=
  fderiv ℝ (released β t f n) 0

theorem released_eq [NeZero n] (β t : ℝ) (f : C → ℝ) (B : Matrix X X ℝ) :
    released β t f n B = observe f t (prepared β B) / trace (prepared β B) := by
  rw [released,dite_eq_right (NeZero.ne n)]

theorem prepared_analytic (β : ℝ) (B : Matrix X X ℝ) :
    AnalyticAt ℝ (prepared β) B := by
  let g := fun A : Matrix X X ℝ => β • ((n * bulkEnergy C) • (1 : Matrix X X ℝ) -
    H (finRotate n) + A)
  let X₀ : Matrix X X ℝ := (n * bulkEnergy C) • (1 : Matrix X X ℝ) - H (finRotate n)
  have ha : AnalyticAt ℝ g B := by
    change AnalyticAt ℝ (β • ((fun _ : Matrix X X ℝ => X₀) + id)) B
    exact (analyticAt_const.add analyticAt_id).const_smul
  exact (NormedSpace.exp_analytic (g B)).comp ha

theorem released_analytic (β t : ℝ) (f : C → ℝ) (n : ℕ) :
    AnalyticAt ℝ (released β t f n) 0 := by
  by_cases hn : n = 0
  · rw [show released β t f n = fun _ => 0 by ext; simp [released,hn]]
    exact analyticAt_const
  let : NeZero n := ⟨hn⟩
  let tr := (traceLinearMap (Fin n → C) ℝ ℝ).toContinuousLinearMap
  have h := prepared_analytic (n := n) (C := C) β 0
  have hz : (tr ∘ prepared β) 0 ≠ 0 := by
    change trace (prepared β (0 : Matrix (Fin n → C) (Fin n → C) ℝ)) ≠ 0
    rw [prepared,add_zero]
    exact (partition_pos C n β).ne'
  rw [funext (released_eq β t f)]
  exact (((observe f t).analyticAt _).comp h).div ((tr.analyticAt _).comp h) hz

theorem field_deriv (β t : ℝ) (f : C → ℝ) (B : Matrix X X ℝ) :
    HasDerivAt (fun h : ℝ => released β t f n (h • B)) (responseForm β t f n B) 0 := by
  have h : HasFDerivAt (released β t f n) (responseForm β t f n) ((0:ℝ) • B) := by
    rw [zero_smul]
    exact (released_analytic β t f n).differentiableAt.hasFDerivAt
  have he : HasDerivAt (fun h : ℝ => h • B) B (0:ℝ) := by
    have hu := (hasDerivAt_id' (0:ℝ)).smul_const B
    rw [one_smul] at hu
    exact hu
  exact h.comp_hasDerivAt (0:ℝ) he

theorem released_cos (β t p : ℝ) (f : C → ℝ) (n : ℕ) (h : ℝ) :
    released β t f n (h • source p f n) = release β p t f n h := by
  by_cases hn : n = 0
  · simp [released,release,hn]
  let : NeZero n := ⟨hn⟩
  rw [released_eq,release_eq]
  rfl

theorem response_cos (β t p : ℝ) (f : C → ℝ) (n : ℕ) :
    responseForm β t f n (source p f n) = deriv (release β p t f n) 0 := by
  have h := field_deriv β t f (source p f n)
  simp only [released_cos] at h
  exact h.deriv.symm

/-- A single source at the indicated lattice site. -/
def localized (β t : ℝ) (f g : C → ℝ) (n j : ℕ) (h : ℝ) :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    released β t f n (h • Twist.site (Fin.ofNat n j) g)

theorem localized_eq [NeZero n] (β t : ℝ) (f g : C → ℝ) (j : Fin n) (h : ℝ) :
    localized β t f g n j.val h = released β t f n (h • Twist.site j g) := by
  rw [localized,dite_eq_right (NeZero.ne n)]
  have he : Fin.ofNat n j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [he]

theorem localized_deriv [NeZero n] (β t : ℝ) (f g : C → ℝ) (j : Fin n) :
    HasDerivAt (localized β t f g n j.val) (responseForm β t f n (Twist.site j g)) 0 := by
  rw [funext (localized_eq β t f g j)]
  exact field_deriv _ _ _ _

end Quench.Potts.Kubo
end
