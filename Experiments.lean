import BeyondDean

namespace BeyondDean
namespace MatrixWitness

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

instance : Mul Mat where
  mul x y := ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
              x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩
instance : Add Mat where
  add x y := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩

def I : Mat := ⟨1, 0, 0, 1⟩
def O : Mat := ⟨0, 0, 0, 0⟩
def p : Mat := ⟨1, 0, 0, 0⟩
def a : Mat := ⟨0, 1, 0, 0⟩

-- 同一组输入，只交换乘法次序。
theorem orderMatters :
    a * p = O ∧ p * a = a ∧ p = (I + a) * p ∧ p ≠ p * (I + a) := by
  decide

end MatrixWitness

-- 模数为零时，规格仍要求输出为空，但已无法区分任何两个判定条件。
theorem zeroModulus (p : Nat) : solve 0 p = [] := by
  rfl

theorem zeroBlind (p n : Nat) (Q : Nat → Prop) :
    n ∈ solve 0 p ↔ n < 0 ∧ Q n := by
  simp [zeroModulus]

-- 只要模数为正，代表元 1 % m 就能排除永远判假的条件。
theorem positiveControl (m p : Nat) (h : 0 < m) :
    1 % m ∈ solve m p := by
  rw [solve_spec]
  exact ⟨Nat.mod_lt _ h, by rw [Nat.mul_mod (1 % m) p, Nat.mod_mod, ← Nat.mul_mod 1 p, Nat.one_mul]⟩

-- 表 2 固定 p = 2。只替换判定条件 Q，枚举器和范围限制保持不变。
def Matches (m : Nat) (Q : Nat → Prop) : Prop :=
  ∀ n : Nat, n ∈ solve m 2 ↔ n < m ∧ Q n

def target (m n : Nat) : Prop := 2 % m = (n * 2) % m

-- 0 揭穿“永真”，1 揭穿其余三个替代条件。
theorem sixColumn :
    Matches 6 (target 6) ∧
    ¬ Matches 6 (fun _ => True) ∧
    ¬ Matches 6 (fun _ => False) ∧
    ¬ Matches 6 (fun n => n = 42) ∧
    ¬ Matches 6 (fun _ => (2 : Nat) = 3) := by
  have hit : 1 ∈ solve 6 2 := by decide
  have miss : 0 ∉ solve 6 2 := by decide
  refine ⟨solve_spec 6 2, ?_, ?_, ?_, ?_⟩
  · exact fun h => miss ((h 0).mpr ⟨by decide, trivial⟩)
  · exact fun h => ((h 1).mp hit).2
  · exact fun h => (by decide : (1 : Nat) ≠ 42) ((h 1).mp hit).2
  · exact fun h => (by decide : (2 : Nat) ≠ 3) ((h 1).mp hit).2

theorem zeroColumn :
    Matches 0 (target 0) ∧
    Matches 0 (fun _ => True) ∧
    Matches 0 (fun _ => False) ∧
    Matches 0 (fun n => n = 42) ∧
    Matches 0 (fun _ => (2 : Nat) = 3) := by
  have anyQ : ∀ Q, Matches 0 Q := fun Q n => zeroBlind 2 n Q
  exact ⟨anyQ _, anyQ _, anyQ _, anyQ _, anyQ _⟩

#print axioms MatrixWitness.orderMatters
#print axioms zeroModulus
#print axioms zeroBlind
#print axioms positiveControl
#print axioms sixColumn
#print axioms zeroColumn
end BeyondDean
