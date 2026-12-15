import Std

/- P = N * P 是一个代数等式。这里没有定义复杂性类。 -/
namespace BeyondDean

-- 01 先验证两个充分条件。intro 把前提放进上下文。
theorem easy (p n : Int) : p = 0 ∨ n = 1 → p = n * p := by
  intro h
  rcases h with hp | hn
  · rw [hp, Int.mul_zero]
  · rw [hn, Int.one_mul]

-- 02 只给出推理需要的法则，避免借用未经声明的消去律。
section Abstract
variable {R : Type} [OfNat R 0] [OfNat R 1] [Mul R] [Sub R] [Add R]

def DeanRule (R : Type) [OfNat R 0] [OfNat R 1] [Mul R] : Prop :=
  ∀ p n : R, p = n * p ↔ p = 0 ∨ n = 1

def NoZeroProducts (R : Type) [OfNat R 0] [Mul R] : Prop :=
  ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0

-- 任意含幺环都满足下面这些假设。乘法次序始终保留。
variable (dist : ∀ a b c : R, (a - b) * c = a * c - b * c)
  (unitL : ∀ a : R, 1 * a = a)
  (zeroR : ∀ a : R, a * 0 = 0)
  (diff : ∀ a b : R, a - b = 0 ↔ a = b)
  (undo : ∀ a : R, a + 1 - 1 = a)

include dist unitL diff in
omit [Add R] in
theorem factor (p n : R) : p = n * p ↔ (n - 1) * p = 0 := by
  rw [dist, unitL, diff]
  exact eq_comm

-- 固定 p，所有解 n 恰为 1 加上 p 的左零化子中的元素。
include dist unitL diff undo in
theorem allSolutions (restore : ∀ a : R, a - 1 + 1 = a) (p n : R) :
    p = n * p ↔ ∃ a : R, a * p = 0 ∧ n = a + 1 := by
  rw [factor dist unitL diff]
  constructor
  · intro h
    exact ⟨n - 1, h, (restore n).symm⟩
  · rintro ⟨a, ha, rfl⟩
    rw [undo]
    exact ha

include dist unitL zeroR diff undo in
theorem criterion : DeanRule R ↔ NoZeroProducts R := by
  constructor
  · intro rule a b hab
    have h : b = (a + 1) * b := by
      rw [factor dist unitL diff, undo]
      exact hab
    rcases (rule b (a + 1)).mp h with hb | ha
    · exact Or.inr hb
    · left
      rw [← undo a, diff]
      exact ha
  · intro nz p n
    constructor
    · intro h
      have hz := (factor dist unitL diff p n).mp h
      rcases nz _ _ hz with hn | hp
      · exact Or.inr ((diff n 1).mp hn)
      · exact Or.inl hp
    · rintro (hp | hn)
      · rw [hp, zeroR]
      · rw [hn, unitL]
end Abstract

-- 03 反例的三个条件缺一不可。
theorem modSix :
    (2 : Fin 6) = 4 * 2 ∧ (2 : Fin 6) ≠ 0 ∧ (4 : Fin 6) ≠ 1 := by
  decide

theorem failure : ¬ DeanRule (Fin 6) := by
  intro rule
  exact ((rule 2 4).mp modSix.1).elim modSix.2.1 modSix.2.2

-- 04 整数实例。先用短证明观察 rw 怎样逐步改写目标。
theorem integers (p n : Int) : p = n * p ↔ p = 0 ∨ n = 1 := by
  rw [factor Int.sub_mul Int.one_mul (fun _ _ => Int.sub_eq_zero),
      Int.mul_eq_zero, Int.sub_eq_zero]
  exact or_comm

-- 再把整数运算的具体定理传给一般判据。
theorem viaCriterion : DeanRule Int :=
  (criterion Int.sub_mul Int.one_mul Int.mul_zero
    (fun _ _ => Int.sub_eq_zero) (fun a => Int.add_sub_cancel a 1)).mpr
    (fun _ _ h => Int.mul_eq_zero.mp h)

-- 05 程序输入为正模数 m 和代表元 p，返回所有标准代表元 n。
def solve (m p : Nat) : List Nat :=
  (List.range m).filter fun n => decide (p % m = (n * p) % m)

theorem solve_spec (m p n : Nat) :
    n ∈ solve m p ↔ n < m ∧ p % m = (n * p) % m := by
  simp [solve]

example : solve 6 2 = [1, 4] := by decide
example : solve 6 0 = [0, 1, 2, 3, 4, 5] := by decide
example : solve 7 2 = [1] := by decide

#eval (List.range 6).map fun p => (p, solve 6 p)
#print axioms integers
#print axioms viaCriterion
#print axioms allSolutions
#print axioms failure
#print axioms solve_spec
end BeyondDean
