# God's number for 4 × 4 Loopover NRG

**God's number is 39.** Of 10,461,394,944,000 reachable boards, **40** are at maximum distance. This directory contains the [paper](manuscript/paper.pdf), [all distance counts](distances.csv), [the farthest boards with solutions](solutions.txt), a standalone lower-bound check and the enumeration code.

**Verification status.** This is a computer-assisted proof with partial Lean verification. Lean proves the distance-39 example from the rules and checks a two-step exit from each of 2,862,546 listed boards. The formal upper bound has one remaining premise. The list must contain every reachable even board that cannot be solved in 36 moves. To reproduce this external computation, [regenerate the layers and compare the complete set of boards](#repeat-the-full-enumeration). The quick checks alone cannot test this premise.

Hold A throughout. At each step move its row or column cyclically by one square. Restore all sixteen labels to their absolute home squares. The letters R, D, L and U are right, down, left and up. A half-turn costs two. One example has exact distance 39.

```text
Start         Goal
L K J I       A B C D
H M F O       E F G H
B A C D       I J K L
P E N G       M N O P

RRDRRURRDDLURULULDRDLDLLULURDLLUULDLURU
```

The [ordinary 4 × 4 puzzle](https://www.speedsolving.com/threads/loopover-gods-number-upper-bounds-4%C3%974-asymptotics-etc.75180/post-1444389) permits changing the grip. For NRG, earlier public work reported [a 38-move board](https://www.speedsolving.com/threads/loopover-nrg-gods-number-upper-and-lower-bounds.84819/post-1444663), [layer counts through depth 28](https://www.speedsolving.com/threads/loopover-nrg-gods-number-upper-and-lower-bounds.84819/post-1447219) and [a 57-move upper bound](https://www.speedsolving.com/threads/loopover-nrg-gods-number-upper-and-lower-bounds.84819/post-1536486). Our small and large searches run independently. No priority claim is needed to reproduce either result.

## Start here

Download the [ZIP](https://github.com/Myles-Li/loopover-nrg-4x4/archive/refs/heads/main.zip) and extract it, or clone this repository. From the extracted folder, use Python 3.11 or later. No pip packages are needed for the quick checks.

```sh
python -B reproduce.py
```

This command checks the distance totals, reconstructs the last two transitions on physical boards and replays all 40 solutions. It also compares the orbit table. Allow about 1 GB of free RAM. The run took 13 seconds on the test laptop. Use `python3` if that is the Python 3 executable on your system.

To rebuild every layer and compare the full depth-36 list, use an x86-64 computer with a C++20 compiler, OpenMP, SSE4.2, POPCNT and BMI2. On Windows install Visual Studio 2022 Build Tools with Desktop development with C++. On Linux use GCC 11 or later. Replace `nrg-work` with a **new** scratch directory on an SSD with at least **320 GB free**. Its parent directory must already exist. The large search uses 28 OpenMP threads. The full run includes nine extra independent searches after the main enumeration.

```sh
python -B reproduce.py --full --scratch nrg-work
```

Use `--smoke` in place of `--full` for an initial build and smaller C++ tests. This was checked on Windows with Visual Studio 2022 and on Ubuntu with GCC 11.4. The large computation was performed on Windows. The [Lean checks](#lean-scope) have a separate entry point.

## Quick checks

Use Python 3.11 or later with assertions enabled. Run from the project root. The Python verification scripts use the standard library. Choose a fresh scratch directory on a drive with enough space. The following commands use an x64 Developer Command Prompt for Visual Studio 2022 on Windows.

```bat
mkdir work
python -B verification/counts.py checkpoints records/sparse.log records/layers26.log records/layers29.log --output work/counts.csv
fc /b distances.csv work\counts.csv
python -B verification/tail.py checkpoints 38 --replay records/solve.log --solutions work/solutions.txt
fc /b solutions.txt work\solutions.txt
lean -j 1 verification/Proof.lean
```

The first check independently reconstructs the block orbits, verifies the index layout and weights, and checks that both colours add up. The second expands the saved complements into physical boards, tests consecutive layers using plain row and column shifts, and replays every extremal solution. The early and middle bitmaps are not included. These short checks alone cannot establish that the large search visited every required board.

## Independent lower bound

The C++ build uses 64-bit little-endian x86, C++20, OpenMP, SSE4.2 CRC and POPCNT. The shared header includes BMI2 intrinsics. The tested processor supports BMI2. The standalone checks in `direct.cpp` and `meet39.cpp` require only standard C++.

```bat
call build.cmd work
work\direct.exe
work\meet39.exe 18
work\edge_audit.exe 4
work\bitmap_audit.exe src/layers.cpp
```

- `direct` expands all four directions without pruning and checks ordinary radius-19 balls. Each has 49,821,823 boards. They are disjoint. The 186 joining edges support 18,072 shortest move strings. Allow about 2 GiB of RAM.
- `meet39` sorts two independently generated lists at even lengths through 18 and odd lengths through 19. Expect 14,747,807 and 35,074,016 distinct boards and zero matches.
- `edge_audit` checks every block transition against moving individual physical squares. It tests every blue ordering and every red ordering, including the omitted sign, separately on each edge.
- `bitmap_audit` compares full-size packed unions with pointwise images across both storage thresholds. Its argument is a readable file used to initialize a stream. No search data is read from it.

## Repeat the full enumeration

Use a fast local SSD. Start with at least 320 GB free. The main search rotates two work files with a combined peak of about 176 GB. The depth-25 restart file takes 3.3 GB. The code checks for 120 GB free before starting each disk layer. The tested laptop had 32 GB RAM. We used Visual Studio 2022, Windows x64 and 28 OpenMP threads. The main three logged stages took about 30 minutes in total. Runtime depends on disk throughput as well as CPU performance. No GPU is used.

Run the commands below only in a new work area. The layer executable overwrites its own even and odd scratch files. Never point it at the supplied checkpoints. Keep the input to layer 26 in the parent directory of the layer files.

```bat
mkdir work\sweep
work\sparse.exe 25 work/early25.bin > work/sparse.log
work\layers.exe work/sweep 26 28 > work/layers26.log
work\layers.exe work/sweep 29 47 > work/layers29.log
python -B verification/compare36.py work/sweep
python -B verification/counts.py work/sweep work/sparse.log work/layers26.log work/layers29.log --output work/rerun.csv
fc /b distances.csv work\rerun.csv
python -B verification/tail.py work/sweep 38 --reps work/rep.txt
work\solve.exe work/rep.txt 39 > work/solve.log
python -B verification/tail.py work/sweep 38 --replay work/solve.log --solutions work/replayed.txt
python -B verification/orbits.py solutions.txt records/farthest.reps records/nine.log --exe work/direct.exe --output work/orbits.csv
fc /b orbits.csv work\orbits.csv
```

The stop argument 47 is a safety limit. The program exits on the first completely filled colour. Expect depth 38 with 5,230,697,472,000 marked boards, zero missing, and 40 boards missing in the preceding layer. The last command invoking `direct` reruns nine separate unpruned searches. It can take longer than the other short checks.

`compare36.py` independently decodes the archived and regenerated depth-36 complements. It compares the two sets of absolute labelled boards for exact equality. The printed SHA-256 values summarize sorted 16-byte boards, with A represented by byte zero. File offsets can vary with thread scheduling. A successful repeat checks reproducibility of the enumeration. The same implementation could still share a systematic error. The independent move, layer and endpoint tests address different parts of that risk.

A completed index ends in `COMMIT`. To resume, use the latest complete index and its corresponding work file, then start at the next depth with a new log name. Preserve any incomplete index elsewhere before restarting. An old index without its matching work file cannot serve as a restart point. The previous layer's payload is read with per-block CRC checks from depth 26 onward. Earlier layers have independent count checks through distance 28. CRCs catch accidental corruption. They do not certify search correctness. Offsets, timings and the order of solutions can differ across runs.

The nine classes in [orbits.csv](orbits.csv) are under simultaneous square and label symmetries fixing the target. Each line of [solutions.txt](solutions.txt) has a physical board in reading order, then one solution. The solver's raw hit lines in [records/solve.log](records/solve.log) instead give words *from* the solved board. The independent verifier reverses them, exchanges opposite directions and tests every board.

## Lean scope

Use Lean 4.8.0 with Init only. Run the following from the root with Lean on PATH and a fresh scratch directory. No additional packages are required.

```bat
python -B verify_lean.py work/lean
```

Use `--lower-only` for the self-contained lower bound. For a more detailed statement of what the computation proves, see [verification/Conclusion.lean](verification/Conclusion.lean).

- [Proof.lean](verification/Proof.lean) defines the physical puzzle, checks the 39 moves and final position, and proves the parity, centering, symmetry and coverage lemmas.
- [Lower.lean](verification/Lower.lean) and [Enumeration.lean](verification/Enumeration.lean) prove that shortened runs cover all needed paths, that the compact transition matches a real move, and that a negative meet result suffices. Equality of endpoint keys for equal boards is enough. A key collision can only obstruct this separation test.
- [Separation.lean](verification/Separation.lean) evaluates the two searches within Lean. [Lower39.lean](verification/Lower39.lean) establishes the distance-39 witness and the necessary lower bound without external data. The computation uses `native_decide`, which trusts Lean's evaluator via `Lean.ofReduceBool`.
- [make_tail.py](verification/make_tail.py) deterministically emits a Lean string of centered records from the saved complement at depth 36. [Exit.lean](verification/Exit.lean) proves that two-step exits suffice. [ExitTest.lean](verification/ExitTest.lean) checks every entry in Lean. An exit reaches a record outside the list.
- [Conclusion.lean](verification/Conclusion.lean) combines these results. **One premise remains** for the exact upper bound. Every reachable even-colour board lacking a 36-step walk must occur in the 2,862,546-record list. This premise and the full distance distribution rely on the external enumeration. The Lean result for the maximum is conditional. The cardinality of the extremal set and the multiplicities in the tables are also external.

## Paper and reuse

[Build instructions](manuscript/BUILD.md) give the pinned upstream JMLR style URL and SHA-256. Place the unmodified style beside `paper.tex` before building. The paper uses the preprint option. No submission or endorsement is implied.

Original C++, Python, command scripts and Lean files are available under the [MIT License](LICENSE). The original paper, text, tables and newly computed data are shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Please credit the Loopover NRG 4x4 contributors, link to the source and license, and identify changes. The manuscript helper scripts retain their [own license](manuscript/STYLE-LICENSE). Third-party software, forum posts and the JMLR style retain their respective notices and terms. Historical distance counts appear as factual regression checks attributed to Rokicki above. Algorithms, code, verification and text were developed with OpenAI Codex.
