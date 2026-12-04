# Build and check the preprint

Run these commands from this directory. Tectonic 0.15.0 built the retained PDF. The first run may download its TeX bundle.

```sh
tectonic --untrusted --outdir . build/main.tex
python certificate.py
```

Tectonic writes `main.pdf`. The certificate uses only the Python 3.10 or later standard library. It computes the origin constants and signed cyclotomic integral enclosures for both index choices, checks the two witness inequalities, and recomputes the transported October comparison at the unequal-border parameters.
