import Kpz.ThermalCurrent.VertexLaurentFejer
import Kpz.ThermalCurrent.VertexLaurentRawBound

/-!
# Choice of polynomial scales for the physical wave bound
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

open Kpz.ThermalTransport Kpz.ThermalTransport.Train
namespace Kpz.ThermalCurrent.Laurent.Powers

variable {a M i r p J d : ℕ} [NeZero d] {η : Bond d} {β C H V D Q : ℝ}


/-- After i averages, this is the next (descending) auxiliary level. -/
def levelAt (a M i r : ℕ) := r^((a+2)*(M-1-i+2))

def suffix (a M i r : ℕ) :=
  ((List.range M).drop (M-i)).map fun j => (r^((a+2)*(j+2)),copies a r)

lemma suffix_zero (a M r : ℕ) : suffix a M 0 r = [] := by simp [suffix]

lemma suffix_all (a M r : ℕ) : suffix a M M r =
    (List.range M).map fun j => (r ^ ((a+2)*(j+2)),r^(2*a+1)) := by simp [suffix,copies]

lemma suffix_step (a r : ℕ) (hi : i < M) : suffix a M (i+1) r =
    (levelAt a M i r,copies a r) :: suffix a M i r := by
  unfold suffix levelAt
  rw [List.drop_eq_getElem_cons (show M-(i+1) < (List.range M).length by
    rw [List.length_range];omega),List.getElem_range,List.map_cons,
    show M-(i+1)+1 = M-i by omega,show M-(i+1)=M-1-i by omega]

lemma levelAt_ge (a M i : ℕ) (hr : 1 < r) : r ≤ levelAt a M i r :=
  le_self_pow₀ hr.le (by positivity)

lemma levelAt_ratio (a r : ℕ) (hi : i+1 < M) :
    spacing a r * levelAt a M (i+1) r = levelAt a M i r := by
  unfold spacing levelAt
  rw [← pow_add,show M-1-i+2 = (M-1-(i+1)+2)+1 by omega,mul_add _ _ 1,mul_one,add_comm (a+2)]

/-- The exponent in the final, corrected Gibbs norm. -/
def exponent (a M : ℕ) := a*(M-1)+1

def rate (a M i : ℕ) := min (a*i) (exponent a M)

def size (V : ℝ) (a M i r : ℕ) := V / (r:ℝ)^rate a M i

def slack (a M r : ℕ) := 1 / (r:ℝ)^(exponent a M+1)

lemma size_zero (V : ℝ) (a M r : ℕ) : size V a M 0 r = V := by simp [size,rate]

lemma size_nonneg (hV : 0 ≤ V) (a M i r : ℕ) : 0 ≤ size V a M i r :=
  div_nonneg hV (by positivity)

lemma size_le (hV : 0 ≤ V) (a M i : ℕ) (hr : 1 < r) : size V a M i r ≤ V :=
  div_le_self hV (one_le_pow₀ (by exact_mod_cast hr.le))

lemma slack_nonneg (a M r : ℕ) : 0 ≤ slack a M r := by unfold slack; positivity

lemma rate_of_lt (a : ℕ) (hi : i < M) : rate a M i = a*i := by
  exact min_eq_left ((Nat.mul_le_mul_left a (show i ≤ M-1 by omega)).trans (Nat.le_succ _))

lemma rate_final (ha : 1 ≤ a) (hM : 1 ≤ M) : rate a M M = exponent a M := by
  apply min_eq_right
  unfold exponent
  exact (Nat.add_le_add_left ha _).trans (by rw [←Nat.mul_succ,show (M-1).succ=M by omega])

lemma cost_per_stack (hh : 0 ≤ H) (a M i : ℕ) (hr : 1 < r) :
    copies a r * (H / levelAt a M i r) ≤ H / r := by
  have h : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have hp : 0 < (r:ℝ) := by positivity
  rw [copies,levelAt,Nat.cast_pow,Nat.cast_pow,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hp,mul_comm _ H,mul_assoc,← pow_succ]
  apply mul_le_mul_of_nonneg_left _ hh
  apply pow_le_pow_right₀ h
  rw [mul_add]
  omega

lemma loss_per_stack (hh : 0 ≤ H) (hV : 0 ≤ V) (a : ℕ) (hi : i < M) (hr : 1 < r) :
    r * (copies a r * (H / levelAt a M i r)) * size V a M i r ≤
      H * V * slack a M r := by
  have h : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have hp : 0 < (r:ℝ) := by positivity
  rw [size,rate_of_lt a hi,slack,copies,levelAt,Nat.cast_pow,Nat.cast_pow]
  have he : 1 + (2*a+1) + (exponent a M + 1) ≤ (a+2)*(M-1-i+2) + a*i := by
    unfold exponent
    have hx : M-1 = (M-1-i)+i := by omega
    have hy := congrArg (a * ·) hx
    rw [mul_add] at hy
    rw [mul_add,add_mul]
    omega
  rw [← mul_div_assoc _ H,← mul_div_assoc (r:ℝ),div_mul_div_comm,← mul_div_assoc (H*V),mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),← pow_add]
  calc
    _ = H*V*((r:ℝ)^(1+(2*a+1)+(exponent a M+1))) := by rw [pow_add,pow_add,pow_one];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h he) (by positivity)

end Kpz.ThermalCurrent.Laurent.Powers
