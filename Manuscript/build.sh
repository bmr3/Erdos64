#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
stem=Girth31
out="$PWD/build/paper"
mkdir -p "$out"
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
cp "Manuscript/$stem.tex" "$temp/"
cd "$temp"
export TZ=UTC
export SOURCE_DATE_EPOCH=1798675200
# A minimal Debian image may have the packages but no generated format or maps.
# Generate both from the installed TeX files locally, without changing TeX Live.
dist=/usr/share/texlive/texmf-dist
if ! kpsewhich pdflatex.fmt >/dev/null && [[ -d "$dist" ]]; then
  export TEXINPUTS=".:$dist/tex//:/usr/share/texmf/tex//:"
  export TEXFONTMAPS=".:$dist/fonts/map//:/usr/share/texmf/fonts/map//:"
  export TFMFONTS="$dist/fonts/tfm//:/usr/share/texmf/fonts/tfm//:"
  export T1FONTS="$dist/fonts/type1//:/usr/share/texmf/fonts/type1//:"
  export ENCFONTS="$dist/fonts/enc//:/usr/share/texmf/fonts/enc//:"
  export TEXFORMATS=".:"
  cat "$dist"/fonts/map/dvips/amsfonts/*.map /usr/share/texmf/fonts/map/dvips/lm/lm.map > pdftex.map
  pdftex -ini -etex -jobname=pdflatex -progname=pdflatex -halt-on-error -interaction=nonstopmode pdflatex.ini > format.log || { tail -30 format.log; exit 1; }
fi
for pass in 1 2; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$stem.tex" > typeset.log || { tail -30 typeset.log; exit 1; }
done
if grep -Ei 'undefined references|citation .* undefined|reference .* undefined|there were undefined citations|missing character:|overfull .[hv]box' typeset.log; then
  exit 1
fi
test -s "$stem.pdf"
cp "$stem.pdf" "$out/"
grep 'Output written on' typeset.log
# The submission archive contains just the self-contained TeX source.
python3 - "$stem.tex" "$out/$stem-arXiv.zip" <<'PYZIP'
from pathlib import Path
from time import gmtime
from zipfile import ZipFile, ZipInfo, ZIP_STORED
import os
import sys

src, target = map(Path, sys.argv[1:])
entry = ZipInfo(src.name, gmtime(int(os.environ["SOURCE_DATE_EPOCH"]))[:6])
entry.create_system = 3
entry.external_attr = 0o100644 << 16
with ZipFile(target, "w", compression=ZIP_STORED) as archive:
    archive.writestr(entry, src.read_bytes())
PYZIP
echo "PASS paper and arXiv source"
