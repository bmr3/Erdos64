#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
stem=Erdos64_FourPorts
out="$PWD/build/paper"
mkdir -p "$out"
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
cp "FourPorts/$stem.tex" "$temp/"
cd "$temp"
export TZ=UTC
export SOURCE_DATE_EPOCH=1798156800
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
echo "PASS paper"
