import BeyondDean
open BeyondDean

-- 先读冒号右边。两个名字后面跟着完全相同的命题。
theorem flipTactic (A B : Prop) : A ∨ B → B ∨ A := by
  intro h
  cases h with
  | inl a => exact Or.inr a
  | inr b => exact Or.inl b

theorem flipTerm (A B : Prop) : A ∨ B → B ∨ A :=
  fun h => Or.elim h (fun a => Or.inr a) (fun b => Or.inl b)

#print flipTactic
#print flipTerm
#check @Or.elim
#check @criterion

-- 把论文第 III 节的每一次重写拆开。命令行可见目标。
theorem steps (p n : Int) :
    p = n * p <-> Or (p = 0) (n = 1) := by
  rw [factor Int.sub_mul Int.one_mul (fun _ _ => Int.sub_eq_zero)]
  trace_state
  rw [Int.mul_eq_zero]
  trace_state
  rw [Int.sub_eq_zero]
  trace_state
  exact or_comm

-- 只保留 n=1。对 p=2 模 6，程序没有给出错误值，却漏掉一个解。
def naive (m : Nat) := (List.range m).filter fun n => decide (n = 1)
example : ∀ n ∈ naive 6, 2 % 6 = (n * 2) % 6 := by
  intro n h
  have hn : n = 1 := (of_decide_eq_true (List.mem_filter.mp h).2)
  rw [hn, Nat.one_mul]
example : 4 ∈ solve 6 2 ∧ 4 ∉ naive 6 := by decide

-- 换一个模数，手算后再运行。
#eval solve 12 8
example : solve 12 8 = [1, 4, 7, 10] := by decide
#print axioms criterion
#print axioms steps
