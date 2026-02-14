#!/usr/bin/env python3
"""
Condense Lean files by keeping only:
- Import statements
- Comments (-- and /-- ... -/)
- Definitions (structure, def, noncomputable def, lemma/theorem declarations)
- Namespace declarations
- open/variable statements

Remove proof bodies (anything after := or where in definitions/lemmas).
"""

import re
import os
import shutil
from pathlib import Path

def condense_lean_file(content):
    """Remove proof bodies from Lean file content."""
    lines = content.split('\n')
    result = []
    i = 0

    while i < len(lines):
        line = lines[i]
        stripped = line.lstrip()

        # Always keep: imports, open, namespace, variable, comments
        if (stripped.startswith('import ') or
            stripped.startswith('open ') or
            stripped.startswith('namespace ') or
            stripped.startswith('end ') or
            stripped.startswith('variable ') or
            stripped.startswith('--') or
            stripped == '' or
            stripped.startswith('class ') or
            stripped.startswith('instance ')):
            result.append(line)
            i += 1
            continue

        # Handle doc comments /-- ... -/
        if stripped.startswith('/--'):
            # Keep the entire doc comment
            result.append(line)
            i += 1
            # Continue until we find the closing -/
            while i < len(lines) and '-/' not in lines[i]:
                result.append(lines[i])
                i += 1
            if i < len(lines):
                result.append(lines[i])
                i += 1
            continue

        # Handle definitions: structure, def, noncomputable def, lemma, theorem
        if (stripped.startswith('structure ') or
            stripped.startswith('def ') or
            stripped.startswith('noncomputable def ') or
            stripped.startswith('lemma ') or
            stripped.startswith('theorem ') or
            stripped.startswith('abbrev ')):

            # Collect the full declaration (may span multiple lines)
            decl_lines = [line]
            i += 1

            # Track if we're in the signature part (before := or where)
            found_proof_start = ':=' in line or ' where' in line or line.rstrip().endswith('where')

            if not found_proof_start:
                # Keep reading until we find := or where
                while i < len(lines):
                    current = lines[i]
                    decl_lines.append(current)
                    if ':=' in current or ' where' in current or current.rstrip().endswith('where'):
                        found_proof_start = True
                        break
                    # Stop if we hit another definition or end of block
                    stripped_current = current.lstrip()
                    if (stripped_current.startswith('def ') or
                        stripped_current.startswith('lemma ') or
                        stripped_current.startswith('theorem ') or
                        stripped_current.startswith('structure ') or
                        stripped_current.startswith('end ') or
                        stripped_current.startswith('namespace ')):
                        break
                    i += 1

            if found_proof_start:
                # For structures with 'where', keep field declarations but remove := values
                if 'structure ' in decl_lines[0] or ' where' in decl_lines[-1]:
                    # Keep everything up to and including 'where'
                    for decl_line in decl_lines:
                        if ':=' in decl_line and 'where' not in decl_line:
                            # For structure fields with := default values, remove the := part
                            result.append(decl_line.split(':=')[0].rstrip())
                        else:
                            result.append(decl_line)

                    # Skip indented lines that follow (field defaults and proofs)
                    while i < len(lines):
                        next_line = lines[i]
                        # Stop when we hit a non-indented line or a new definition
                        if next_line and not next_line[0].isspace():
                            break
                        i += 1
                else:
                    # For def/lemma/theorem, keep signature only (remove := and proof)
                    for decl_line in decl_lines:
                        if ':=' in decl_line:
                            # Keep everything before :=
                            result.append(decl_line.split(':=')[0].rstrip())
                        else:
                            result.append(decl_line)

                    # Skip the proof body (indented lines or 'by' blocks)
                    indent_level = len(line) - len(line.lstrip())
                    while i < len(lines):
                        next_line = lines[i]
                        if not next_line.strip():
                            i += 1
                            continue
                        next_indent = len(next_line) - len(next_line.lstrip())
                        # Stop when indentation returns to original level or less
                        if next_indent <= indent_level and next_line.strip():
                            break
                        i += 1
            else:
                # No proof found, just keep the declaration
                for decl_line in decl_lines:
                    result.append(decl_line)
                i += 1

            continue

        # Default: skip unknown lines (likely proof tactics or continuations)
        i += 1

    return '\n'.join(result)

def main():
    # Create output directory
    output_dir = Path('ABCVoting_condensed')
    if output_dir.exists():
        shutil.rmtree(output_dir)
    output_dir.mkdir()

    # Process all .lean files in ABCVoting
    source_dir = Path('ABCVoting')
    lean_files = list(source_dir.rglob('*.lean'))

    for lean_file in lean_files:
        # Read original file
        with open(lean_file, 'r') as f:
            content = f.read()

        # Condense it
        condensed = condense_lean_file(content)

        # Write to output directory (preserving structure)
        relative_path = lean_file.relative_to(source_dir)
        output_file = output_dir / relative_path
        output_file.parent.mkdir(parents=True, exist_ok=True)

        with open(output_file, 'w') as f:
            f.write(condensed)

        print(f"Processed: {lean_file} -> {output_file}")

    # Create zip file
    shutil.make_archive('ABCVoting_condensed', 'zip', '.', 'ABCVoting_condensed')
    print(f"\nCreated ABCVoting_condensed.zip")

if __name__ == '__main__':
    main()
