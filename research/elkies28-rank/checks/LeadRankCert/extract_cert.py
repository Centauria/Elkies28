#!/usr/bin/env python3
"""Extract a distinct-leading-column certificate from the KSW relation payload.

Reads  research/elkies28-rank/checks/FullMatrix/data/RelationReduced.csr
(sha256 d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2,
as recorded in checks/FullMatrix/MatrixAudit.json) and selects, for every column c
that occurs as the least nonzero column of some row, exactly one such row.  The
selected rows have pairwise distinct leading columns, so they are linearly
independent over F2 (soundness: LeadRankCert.lean, `linearIndependent_of_leads`).

Writes:  cert_rows.txt     (row index, lead, support) for all selected rows
         data_<S>.lean     (generated Lean file with the first S supports)
         extraction_report.txt
"""
import hashlib, sys, os

PAYLOAD = ("/workspace/nucleus/work/projects/p-07bf544c1b8d43219f4ab1330ca01c21/repo/"
           "research/elkies28-rank/checks/FullMatrix/data/RelationReduced.csr")
EXPECT = "d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2"
NCOL = 92638

def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def main():
    real = sha256(PAYLOAD)
    print("payload sha256 :", real)
    print("expected       :", EXPECT)
    assert real == EXPECT, "payload hash mismatch -- refusing to certify"
    rows = []
    with open(PAYLOAD) as f:
        hdr = f.readline().split()
        nrows, ncols = int(hdr[2]), int(hdr[4])
        for line in f:
            s = line.split()
            if s:
                rows.append([int(x) for x in s])
    assert len(rows) == nrows and ncols == NCOL
    chosen = {}
    for i, r in enumerate(rows):
        assert r == sorted(r) and len(set(r)) == len(r)
        assert all(0 <= c < ncols for c in r)
        lead = r[0]
        if lead not in chosen:
            chosen[lead] = i
    sel = sorted(chosen.items())                      # (lead, row index), lead ascending
    data = [(i, lead, rows[i]) for lead, i in sel]
    # sanity: supports strictly increasing in lead, no duplicate supports
    assert all(a[1] < b[1] for a, b in zip(data, data[1:]))
    assert len({tuple(d[2]) for d in data}) == len(data)
    with open("cert_rows.txt", "w") as f:
        f.write("# row_index lead support_size support\n")
        for i, lead, supp in data:
            f.write(f"{i} {lead} {len(supp)} {' '.join(map(str, supp))}\n")
    rep = [f"payload            : {os.path.basename(PAYLOAD)}",
           f"payload sha256     : {real}",
           f"rows x cols        : {nrows} x {ncols}",
           f"distinct leads     : {len(data)}",
           f"max support size   : {max(len(d[2]) for d in data)}",
           f"total support bits : {sum(len(d[2]) for d in data)}"]
    # generated Lean instances for several sizes
    for S in [int(a) for a in sys.argv[1:]] or [128, 256, 512]:
        assert S <= len(data)
        chunk = data[:S]
        lines = []
        lines.append("import Mathlib")
        lines.append("import LeadRankCert")
        lines.append("")
        lines.append(f"/-! # Real certificate of size {S} from the KSW payload.")
        lines.append("")
        lines.append("The supports below are the literal rows (given by their nonzero column lists)")
        lines.append("of `checks/FullMatrix/data/RelationReduced.csr`, selected one per distinct least")
        lines.append("column.  `cert_rows.txt` records the source row index of each entry, and")
        lines.append("`extract_cert.py` refuses to run unless the payload sha256 is")
        lines.append(f"`{EXPECT}`. -/")
        lines.append("")
        lines.append("namespace Elkies28.LeadRankCert.Payload")
        lines.append("")
        lines.append(f"def certData : List (List ℕ) :=")
        for k, (i, lead, supp) in enumerate(chunk):
            head = "  [" if k == 0 else "   "
            tail = "]" if k == len(chunk) - 1 else ","
            lines.append(head + "[" + ", ".join(map(str, supp)) + "]" + tail)
        lines.append("")
        lines.append("set_option maxRecDepth 1000000 in")
        lines.append(f"theorem certData_length : certData.length = {S} := by decide")
        lines.append("")
        lines.append("set_option maxRecDepth 1000000 in")
        lines.append("theorem hne : ∀ i : Fin certData.length, certData.get i ≠ [] := by decide")
        lines.append("")
        lines.append("set_option maxRecDepth 1000000 in")
        lines.append("theorem hmin : ∀ i : Fin certData.length, ∀ c ∈ certData.get i,"
                     " (certData.get i).headD 0 ≤ c := by decide")
        lines.append("")
        lines.append("set_option maxRecDepth 1000000 in")
        lines.append("theorem hinj : ∀ i j : Fin certData.length,"
                     " (certData.get i).headD 0 = (certData.get j).headD 0 → i = j := by decide")
        lines.append("")
        lines.append("set_option maxRecDepth 1000000 in")
        lines.append("theorem hbdd : ∀ i : Fin certData.length,"
                     " (certData.get i).headD 0 < 92638 := by decide")
        lines.append("")
        lines.append("def certRow : Fin certData.length → Fin 92638 → ZMod 2 :=")
        lines.append("  fun i j => if j.val ∈ certData.get i then 1 else 0")
        lines.append("")
        lines.append("theorem certRow_independent : LinearIndependent (ZMod 2) certRow :=")
        lines.append("  linearIndependent_of_supports certData hne hmin hinj hbdd (ZMod 2)")
        lines.append("")
        lines.append("/-- Transport: any matrix whose rows contain these rows has rank at least")
        lines.append(f"{S}. -/")
        lines.append("theorem payload_rank_ge (m : ℕ) (M : Matrix (Fin m) (Fin 92638) (ZMod 2))")
        lines.append("    (ρ : Fin certData.length → Fin m) (hM : ∀ i, M.row (ρ i) = certRow i) :")
        lines.append(f"    {S} ≤ M.rank := by")
        lines.append("  have hLI : LinearIndependent (ZMod 2) (fun i => M.row (ρ i)) := by")
        lines.append("    rw [show (fun i => M.row (ρ i)) = certRow from funext hM]")
        lines.append("    exact certRow_independent")
        lines.append("  have h2 : certData.length ≤ M.rank := le_rank_of_independent_rows M ρ hLI")
        lines.append("  simpa [certData_length] using h2")
        lines.append("")
        lines.append("end Elkies28.LeadRankCert.Payload")
        lines.append("")
        path = f"data_{S}.lean"
        with open(path, "w") as f:
            f.write("\n".join(lines))
        rep.append(f"generated          : {path}")
        print(f"wrote {path}  ({S} supports)")
    with open("extraction_report.txt", "w") as f:
        f.write("\n".join(rep) + "\n")

main()
