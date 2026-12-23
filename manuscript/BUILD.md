# Rebuild the preprint

The source loads the [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with its preprint option. This is an independent manuscript. The style does not imply submission, acceptance or endorsement.

Use the unmodified [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) in the same directory as the main source. If omitted from a public distribution, obtain it from that pinned URL. Preserve LF line endings. Its SHA-256 is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The upstream file retains its own notices. The MIT terms in STYLE-LICENSE apply to the local helper scripts and blank starter only.

The tested engine is Tectonic 0.17.0. Install Tectonic on PATH and use Python 3.11 or newer. In the manuscript directory run the following commands. For the sample, substitute `sample.tex` and `sample.pdf`.

~~~sh
python -m pip install -r requirements.txt
python -B build.py paper.tex
python -B check_pdf.py paper.pdf
~~~

Tectonic fetches missing TeX components on first use. Run `python -B build.py paper.tex --cached` to use a populated cache offline. The script puts intermediate files in a fresh, automatically disposed build directory. A failed build does not replace the previous PDF. Check any TeX warnings and inspect each page, especially wide equations, proofs, figures, citations and page breaks. The checker tests common PDF problems and cannot validate the mathematics or all visible text.
