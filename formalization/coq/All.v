(* All.v -- single topological Load chain for the Coq route.
   Why: the jsCoq 0.17.1 SDK CLI has NO working .vo compilation
     (`CLI.compile()` is an empty stub; `run --compile` is not wired into
     HeadlessCoqManager.options), so `Require` of generated .vo files is
     unavailable. Coq's `Load` re-defines constants in the current session,
     therefore F1_Syntax.v must be loaded EXACTLY ONCE.
   Each .v declares its dependencies in a comment and carries no Load.
   Run with: node /path/to/jscoq/dist-cli/cli.cjs run -l All.v
   NO axioms, NO Admitted. *)

Load "./F1_Syntax.v".
Load "./F1_Assign.v".
Load "./F1_Enum.v".
Load "./F1_EnumExact.v".
Load "./F2_Nam.v".
Load "./F2_Sat.v".
Load "./F2_Oracle.v".
Load "./F2_RR.v".
Load "./F3_Hierarchy.v".
Load "./F3_Lambda123.v".
Load "./F3_Monotonicity.v".
Load "./F3_Interpretation.v".
Load "./F3_Adequate.v".
Load "./F4_ConcreteStep.v".
Load "./F4_AdequateInstance.v".
Load "./F4_TowerSkeleton.v".
Load "./F4_StructuralBarrier.v".
