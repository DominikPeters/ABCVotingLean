This project is about formalizing and verifying properties of approval-based committee voting rules in Lean.

When looking at the project structure, look for lean files in the directories under ABCVoting/, to not accidentally get a listing of mathlib files etc. Also when listing files, consider looking at their size or line count too, to avoid being flooded with huge files, or strategically only reading the start of a large file first. For example `find ABCVoting -maxdepth 2 -type f -print0 | xargs -0 wc -l`.

Note [added 2025-12-21]: The lean lsp mcp diagnostics tool has a bug: often when initially querying a file, it outputs `[]` even when there are errors. Probably it's an issue with having to wait for the file to "warm up". The workaround is to wait 3 seconds and then re-query the diagnostics for the file. Be particularly suspicious of empty outputs when there should still be linter warnings that were visible before editing and that weren't addressed by recent edits -- in that case the output cannot be correct.

# Lean LSP MCP Workflow

This project has a Lean LSP MCP server configured. Follow this workflow to avoid context flooding and staleness issues.

## Core Workflow

1. **Check goal state first**: `lean_goal(file, line)` - see what needs to be proved
2. **Test tactics WITHOUT editing**: `lean_multi_attempt(file, line, ["  tactic1", "  tactic2", ...])` - test multiple approaches in parallel
3. **Edit file ONCE** with the winning tactic
4. **Verify with diagnostics**: `lean_diagnostic_messages(file)` - lightweight check for errors

## Critical Rules

### When calling `lean_build` only do so if you can restrict the number of output lines
- `lean_build` runs a full `lake build` and outputs thousands of lines
- Only use it when adding imports that haven't been compiled yet
- For verification after edits, use `lean_diagnostic_messages` instead (instant, lightweight)

### Use `lean_multi_attempt` for exploration
- Tests tactics without modifying the file
- Avoids edit/check cycles that can cause staleness
- Shows exactly why tactics succeed or fail

### After editing a file
- Call `lean_diagnostic_messages` to check for errors (fast). If this looks stale, try sleep 2 seconds and call again.
- Call `lean_goal` to confirm proof state (fast)
- Do NOT call `lean_build` just to verify

## When `lean_build` IS needed
- Adding a new import that requires compilation
- LSP is completely broken/unresponsive
- Starting work after pulling new dependencies

## Tool Quick Reference

| Tool | Use For | Speed |
|------|---------|-------|
| `lean_goal` | See proof state at a line | Instant |
| `lean_multi_attempt` | Test tactics without editing | Instant |
| `lean_diagnostic_messages` | Check errors after edits | Instant |
| `lean_local_search` | Find lemma names | Instant |
| `lean_hover_info` | Get type/docs at position | Instant |
| `lean_build` | Rebuild project (AVOID) | Very slow |

## Search tools

lean_local_search
Search for Lean definitions and theorems in the local Lean project and stdlib. This is useful to confirm declarations actually exist and prevent hallucinating APIs.

lean_leansearch
Search for theorems in Mathlib using leansearch.net (natural language search).
Supports natural language, mixed queries, concepts, identifiers, and Lean terms.
Example: bijective map from injective, n + 1 <= m if n < m, Cauchy Schwarz, List.sum, {f : A → B} (hf : Injective f) : ∃ h, Bijective h

lean_loogle
Search for Lean definitions and theorems using loogle.lean-lang.org.
Supports queries by constant, lemma name, subexpression, type, or conclusion.
Example: Real.sin, "differ", _ * (_ ^ _), (?a -> ?b) -> List ?a -> List ?b, |- tsum _ = _ * tsum _

lean_leanfinder
Semantic search for Mathlib theorems using Lean Finder.
Supports informal descriptions, user questions, proof states, and statement fragments.
Examples: algebraic elements x,y over K with same minimal polynomial, Does y being a root of minpoly(x) imply minpoly(x)=minpoly(y)?, ⊢ |re z| ≤ ‖z‖ + transform to squared norm inequality, theorem restrict Ioi: restrict Ioi e = restrict Ici e