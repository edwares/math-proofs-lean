# The covering number C(14,6,3)

Eric Dwares · Computational supplement · 27 December 2026

[Read the paper](covering-14-6-3.pdf) · [LaTeX source](covering-14-6-3.tex) · [25-block construction](known_upper_25.json)

The paper gives a computer-assisted argument that 25 six-element subsets are necessary and sufficient to cover every triple on 14 points. The search excludes a putative 24-block covering by reducing it to 41 families of paired links and checking the seven remaining blocks.

This is an independent computational proof. A [separate Lean source package](https://github.com/junzhenl673-cloud/open-math-lean/commit/622558fc653a93cecb9b385c88e54f703b73bf23) by junzhenl673-cloud and Dot (AI assistant) states the same exact result. The present proof fixes a three-block overlap of two degree-ten points and relies on the programs here and their execution. The 25-block construction was already known. OpenAI models developed the arguments and programs, ran the computational checks, reviewed the proof and drafted the manuscript.

The [La Jolla construction](https://github.com/daniel-munro/leaps-in-bounds/blob/1e939febe3753070c219613f464ad75a5fa5431a/certificates/covering-design/covering-design-14-6-3-upper-25.yml) comes from D. M. Gordon’s La Jolla Covering Repository via D. Munro’s Leaps in Bounds. We subtract one from each label. [Gordon’s repository license](https://github.com/dmgordo/LJCR/blob/459bcaf247bd8d34610d946b0465864f7d4dfa37/LICENSE) is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Reproduction

Extract the computational supplement in a fresh directory and enter the directory containing this README. Run

    python3 -u reproduce.py

The final line must read

    PASS 41 branches, 301742136 pairs, 35976 whole-block checks, no completions

The expected stage totals are 49,797,267 choices in 39 families after incidence bounds, 978,816 in 27 after the component bound, 35,976 in 15 after local assignments and zero after completion. The full direct search starts from all 301,742,136 choices. The reference run is in [uniform.txt](audit/uniform.txt).

Build the manuscript with pdfLaTeX in a separate copy of the source. Run it at least twice to resolve citations. Overwriting the supplied PDF changes its hash and prevents the integrity check.

The proof replay uses only Python's standard library and GNU C++17 on a little-endian 64-bit Linux machine. The reference versions are CPython 3.12.16 and g++ 14.2.0 with libstdc++ and libubsan. Versions are recorded as reference pins. The driver reports actual versions and allows other compatible installations. No solver packages or network access are needed. Set JOBS to adjust the default six parallel workers. Use a normal Python interpreter with assertions enabled. Temporary files are created in a fresh private directory. Failure is indicated by a nonzero exit or absence of the final PASS line.

The driver checks SHA256.json before building. Hashes detect accidental changes and cannot authenticate the archive's origin. The expected.json data are regression checks on ordered case lists from the original computation. No problem instance is selected by these hashes. The same degree floor of ten applies to each outer point in all 41 branches. The direct verifier uses freshly generated literal rows. The staged solver records the original link indices as little-endian 32-bit words with the first index in the upper half. All hashes and counts must agree. Each progress row reports the branch name, total ordered choices, and number passed to the third solver. The separate stderr counts are recursive calls and complete local assignments in the staged final search.

## Review map

- campaign.py, two_root_orbits.py and branch_frontier.py construct seeds, relabelings and features. referee_structure.py independently rebuilds the group action, verifies all 816 second-root choices, checks the upper bound and reconstructs every feature file.
- enumerate_links.cpp, audit_link_enum.cpp and referee_local.cpp enumerate link completions. Their full solution sets must agree. literals.py creates direct verifier inputs from the second enumeration.
- verify.cpp implements the proof in Section 4. It allows repeated rows. It exits with error on any uncovered search case or possible completion. The driver rejects partial results.
- scan.cpp, local.cpp and finish.cpp with their respective headers form the second path. Inputs are regenerated for every invocation. The driver compares each stage with the complete reference inventory and checks every output hash.
- referee_remainder.cpp checks the final 35,976 choices with whole blocks. Its per-instance node budget is 100,000. Any exhausted budget or possible completion fails the run. This corroborates the last stage only.
- controls.cpp and referee_oracle_control.cpp provide planted and randomized tests. The latter compares against exhaustive small instances and runs under undefined-behavior sanitization. The other executables use optimized GNU builds.

