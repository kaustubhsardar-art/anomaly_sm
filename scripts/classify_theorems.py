"""Split theorems into one-tactic checks and the rest.

A theorem counts as a one-tactic check when its proof after `:= by` is a single
line that starts with norm_num, decide, rfl, simp, ring, linarith, nlinarith,
omega or positivity (or `constructor <;>` one of these). Rough proxy: a short
proof can be deep, a long one shallow.
"""
import re, sys, pathlib
CHECK = ("norm_num", "decide", "rfl", "simp", "ring", "linarith", "nlinarith", "omega", "positivity")
total = checks = 0
for f in pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "EmergentPhysics").rglob("*.lean"):
    lines = f.read_text().splitlines()
    for i, l in enumerate(lines):
        if not re.match(r"(theorem|lemma)\s", l): continue
        total += 1
        block = []
        for m in lines[i:]:
            if block and (m.startswith(("/--", "theorem", "lemma", "end ", "def ", "/-!")) or not m.strip()): break
            block.append(m)
        text = "\n".join(block)
        if ":= by" not in text: continue
        proof = [x.strip() for x in text.split(":= by", 1)[1].splitlines() if x.strip()]
        if len(proof) == 1:
            p = re.sub(r"^constructor\s*<;>\s*", "", proof[0])
            if p.startswith(CHECK): checks += 1
        elif not proof: pass
print(f"theorems {total}, one-tactic checks {checks}, longer proofs {total - checks}")
