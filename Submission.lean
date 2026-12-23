import FtpEvalBench.E1207_prove
import JSP1012

namespace Submission

/-- Official MathDB `E1207_prove` entry point (`Submission.solution : Problem.Target`). -/
theorem solution : Problem.Target := by
  have hP : Problem.P = Erdos1207.P := rfl
  simpa only [Problem.Target, hP] using Erdos1207.erdos_1207

end Submission
