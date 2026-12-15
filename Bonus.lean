import BeyondDean

namespace BeyondDean

-- 加赛一：把名单复印两份。门卫只查“在不在”，能发现吗？
theorem doubleList_spec (m p n : Nat) :
    n ∈ solve m p ++ solve m p ↔ n < m ∧ p % m = (n * p) % m := by
  simp [solve_spec]

example : ¬ (solve 6 2 ++ solve 6 2).Nodup := by decide

-- 筛选只会删项，保留严格递增的顺序，自然也不会重复。
theorem solve_increasing (m p : Nat) : (solve m p).Pairwise (· < ·) := by
  unfold solve
  exact List.Pairwise.filter _ (List.pairwise_lt_range m)

theorem solve_nodup (m p : Nat) : (solve m p).Nodup := by
  exact (solve_increasing m p).imp Nat.ne_of_lt

-- 加赛二：Fin 的值已经在范围内，去掉 p.val 上多余的取模。
theorem solve_fin {m : Nat} (p n : Fin m) :
    n.val ∈ solve m p.val ↔ p = n * p := by
  rw [solve_spec, and_iff_right n.isLt, Nat.mod_eq_of_lt p.isLt]
  constructor
  · intro h
    exact Fin.ext h
  · intro h
    exact congrArg Fin.val h

-- 同一个 4，既是列表成员，也是推翻分类的证人。
example : 4 ∈ solve 6 2 := by
  exact (solve_fin (2 : Fin 6) (4 : Fin 6)).mpr modSix.1

-- 模 1 只有代表元 0。模数 0 时程序返回空表，不作同余解释。
example : solve 1 7 = [0] := by decide
example : solve 0 7 = [] := by decide

end BeyondDean
