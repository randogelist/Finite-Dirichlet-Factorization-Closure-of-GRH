import Lake
open Lake DSL

package finiteDirichletFactorizationClosure where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

lean_lib Statements
lean_lib ConditionalSpine
@[default_target]
lean_lib Audit
