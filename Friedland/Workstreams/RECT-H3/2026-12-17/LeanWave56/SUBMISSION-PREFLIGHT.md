# Local static preflight, not an official checker run

The [current checker rules](https://lefttosolve.com/join) require the prescribed first import, local proof helpers in one file, the exact upstream target, and resource limits of about 7 GB / 30 minutes. The modular archive is not submitted as-is. For example, the verified MidLowerResult.lean begins with 13 local helper imports and has standalone set_option commands; it is suitable as a research module, not directly as an official proof file. The axiom audit output is kept separately, not embedded as hash commands in a submission.

The first complete submission build must copy/assemble only required helper declarations, retain the official first import, scope options to their declarations, run upstream lint and checking, then record pinned hashes, elapsed time and peak RSS. This note is a static import/command review only. No bundling compile, official checker run, PR, or external submission was performed.
