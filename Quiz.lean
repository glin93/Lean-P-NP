import BeyondDean

/- 面试官只负责判卷。真正的答案由已验证的 solve 计算。 -/
namespace Quiz

def parse (s : String) : Option (List Nat) :=
  ((s.trim.splitOn " ").filter (· != "")).mapM String.toNat?

inductive Verdict where
  | correct
  | outside (n : Nat)
  | wrong (n : Nat)
  | repeated
  | missing (n : Nat)
  deriving DecidableEq

def grade (m p : Nat) (guess : List Nat) : Verdict :=
  let answers := BeyondDean.solve m p
  if let some n := guess.find? (· ≥ m) then .outside n
  else if let some n := guess.find? (fun n => !answers.contains n) then .wrong n
  else if guess.eraseDups.length != guess.length then .repeated
  else if let some n := answers.find? (fun n => !guess.contains n) then .missing n
  else .correct

def feedback (m p : Nat) : Verdict → String
  | .correct => "全对！"
  | .outside n => s!"{n} 超出范围，代表元要小于 {m}。"
  | .wrong n => s!"{n} 混进来了。{n} × {p} 除以 {m} 余 {n*p%m}，再看看等号左边。"
  | .repeated => "同一个人领了两张面试证！每个数只写一次。"
  | .missing n => s!"写下的都对，但漏了 {n}。{n} × {p} 除以 {m} 余 {n*p%m}。"

#guard parse "  4  1 " == some [4, 1]
#guard parse "1 four" == none
example : grade 6 2 [4, 1] = .correct := by decide
example : grade 6 2 [1] = .missing 4 := by decide
example : grade 6 2 [1, 4, 4] = .repeated := by decide
example : grade 6 2 [1, 2, 4] = .wrong 2 := by decide
example : grade 6 2 [1, 4, 7] = .outside 7 := by decide

end Quiz

def main : IO Unit := do
  IO.println "Jeff Dean 面试加试 | P = N × P"
  IO.println "写出所有 n，用空格分隔，顺序随意。回车看答案，输入 q 退出。"
  let stdin ← IO.getStdin
  let mut score := 0
  for (m, p) in [(7, 2), (6, 2), (12, 8)] do
    IO.println s!"模 {m}，p = {p}。哪些 n 满足 {p} ≡ n × {p}？只取 0 到 {m-1}。"
    let line ← stdin.getLine
    if line.isEmpty || line.trim == "q" then return
    if !line.trim.isEmpty then
      match Quiz.parse line with
      | none => IO.println "没读懂，请用空格分隔非负整数。"
      | some guess =>
        let result := Quiz.grade m p guess
        IO.println (Quiz.feedback m p result)
        if result = .correct then score := score + 1
    IO.println s!"Lean 的名单是 {BeyondDean.solve m p}。"
  IO.println s!"答对 {score}/3。面试官追问：为什么第二轮不能直接约掉 2？"
