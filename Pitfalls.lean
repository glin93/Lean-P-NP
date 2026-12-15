-- 隔离的反面教材。不要在正式证明中导入本文件。
import Std
namespace Pitfalls

-- 1. 有意留下缺口。默认只警告。检查依赖可发现 sorryAx。
theorem unfinished : (2 : Nat) = 3 := by
  sorry
#print axioms unfinished

-- 2. 即使警告视作错误，也要检查未证的公理。
axiom gift : (2 : Nat) = 3
theorem fromGift : (2 : Nat) = 3 := gift
#print axioms fromGift

-- 3. 假前提使蕴含式成立。没有额外公理。
theorem emptyCase (p : Int) (h : p ≠ p) : (2 : Nat) = 3 :=
  False.elim (h rfl)
#print axioms emptyCase

-- 4. 同名符号的指代由定义决定。
def P : Nat := 7
def NP : Nat := 7
theorem headline : P = NP := rfl
#print axioms headline
#print P
#print NP

-- 5. 运行某个输入没有产生全称证明。
#eval decide ((2 : Nat) = 1 * 2)
end Pitfalls
