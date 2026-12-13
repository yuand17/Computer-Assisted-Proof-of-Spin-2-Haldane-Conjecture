"""Make the two upload archives, or check every member against its source."""
from hashlib import sha256
from pathlib import Path
import argparse
import io
import zipfile

ROOT = Path(__file__).resolve().parent


def contents(folder):
    d = ROOT / folder
    if folder == "lean":
        names = ["SHA256SUMS"]
        for line in (d / "SHA256SUMS").read_text("utf-8").splitlines():
            digest, name = line.split("  ")
            if sha256((d / name).read_bytes()).hexdigest() != digest:
                raise ValueError(f"Source hash mismatch: {name}")
            names.append(name)
    else:
        names = ["README.md", "claim.json", "run.py"]
    files = {}
    for name in sorted(names):
        p = d / name
        if not p.resolve().is_relative_to(d.resolve()) or p.is_symlink():
            raise ValueError(f"Invalid member: {name}")
        files[name] = p.read_bytes()
    return files


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build", action="store_true", help="recreate archives in dist/")
    args = ap.parse_args()
    for topic in ("lean", "physics"):
        files = contents(topic)
        out = ROOT / "dist" / f"spin2-120000-{topic}.zip"
        if args.build:
            buf = io.BytesIO()
            with zipfile.ZipFile(buf, "w") as archive:
                for name, data in files.items():
                    info = zipfile.ZipInfo(name, (2026, 12, 13, 0, 0, 0))
                    info.create_system = 3
                    info.external_attr = 0o100644 << 16
                    archive.writestr(info, data, zipfile.ZIP_DEFLATED, 9)
            out.parent.mkdir(exist_ok=True)
            out.write_bytes(buf.getvalue())
        with zipfile.ZipFile(out) as archive:
            if sorted(archive.namelist()) != sorted(files):
                raise ValueError(f"Archive inventory mismatch: {out.name}")
            for item in archive.infolist():
                if (item.external_attr >> 16) != 0o100644 or item.flag_bits & 1:
                    raise ValueError(f"Invalid attributes: {item.filename}")
                if archive.read(item) != files[item.filename]:
                    raise ValueError(f"Archive mismatch: {item.filename}")
        print(out.name, len(files), "files", out.stat().st_size, "bytes",
              sha256(out.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
