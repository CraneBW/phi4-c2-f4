"""Reproducible native point counter. Build outputs are confined to the system temp directory."""

from hashlib import sha256
from pathlib import Path
import os
import subprocess
import tempfile


def executable(name="count.cpp"):
    source = Path(__file__).with_name(name)
    key = sha256(source.read_bytes()).hexdigest()[:24]
    directory = Path(tempfile.gettempdir()) / f"phi4-c2-{os.getuid()}"
    directory.mkdir(mode=0o700, exist_ok=True)
    binary = directory / f"count-{key}"
    if not binary.exists():
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            target = Path(tmp) / "counter"
            subprocess.run(
                [
                    "g++",
                    "-std=c++17",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    str(source),
                    "-o",
                    str(target),
                ],
                check=True,
            )
            os.replace(target, binary)
    return binary


def point_counts(n, terms, fields):
    # Factor out dummy coordinates; they still contribute to the exact affine count.
    fields = list(fields)
    if n < 0 or any(
        len(e) != n or any(k not in (0, 1, 2) for k in e) for _, e in terms
    ):
        raise ValueError("expected a multiquadratic polynomial of the stated dimension")
    if len({sum(e) for _, e in terms}) > 1:
        raise ValueError("the projective counter requires homogeneity")
    used = [i for i in range(n) if any(e[i] for _, e in terms)]
    lines = []
    for q in fields:
        if q not in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31):
            raise ValueError("unsupported field order")
        if q ** len(used) >= (1 << 128):
            raise OverflowError(
                "active affine space exceeds native exact-count capacity"
            )
        lines.append(f"{q} {len(used)} {len(terms)}")
        p = {4: 2, 8: 2, 9: 3, 16: 2, 25: 5, 27: 3}.get(q, q)
        for c, exp in terms:
            lines.append(" ".join(map(str, [c % p] + [exp[i] for i in used])))
    out = subprocess.check_output(
        [executable()], input="\n".join(lines) + "\n", text=True
    )
    return {
        str(q): int(x) * q ** (n - len(used))
        for q, x in zip(fields, out.split(), strict=True)
    }
