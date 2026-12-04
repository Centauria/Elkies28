# Reproducible extraction from the independently reviewed p=7 generator.
from pathlib import Path
src=Path(".ultramath/smx471lbj/m5/K28PrimeSeven.lean").read_text()
prefix=src[:src.index("local instance : Fact (Nat.Prime 7)")]
prefix=prefix.replace("Elkies28.K28PrimeSeven","Elkies28.K28EtaGenerator")
Path("research/elkies28-rank/formal/K28EtaGenerator.lean").write_text(
    prefix+"\nend\nend Elkies28.K28EtaGenerator\n")
