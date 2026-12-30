"""Master verification runner for the 1D delta'-interaction gap paper."""
import subprocess
import sys
from pathlib import Path

CODE_DIR = Path(__file__).resolve().parent


def main():
    for script in ("check_exact.py", "check_asymptotics.py"):
        print(f"=== Running {script} ===")
        r = subprocess.run([sys.executable, "-B", str(CODE_DIR / script)], check=False)
        if r.returncode != 0:
            sys.exit(r.returncode)
    print("ALL PASS")


if __name__ == "__main__":
    main()
