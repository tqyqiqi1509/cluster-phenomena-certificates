# Part II computational certificate

This repository contains the computational certificate for Theorem 5.1
of Part II, *Planar models for quantum cluster exchanges*, in
*New Cluster Phenomena and Cluster Structures (I)* by Qiyue Tang.

## Run the certificate

Download `part_ii_certificate.py` from this revision and run it in a
writable directory with CPython 3.10 or later:

    python part_ii_certificate.py

The single file contains the programs, all input data, the manifest, and the
archival verification receipt. It uses the Python standard library and does
not contact the network. It writes fresh receipts to a new
`certificate-results-*` directory. Its SHA-256 is:

    f855b4e1c7aad8a342be00d7d21adfeada8a3446fc89dd53a0ab7ccbab31ead7

To run the browsable sources directly with standard-library CPython on Linux
or WSL, work from the repository root:

    python3 -I code/replay_compact.py --package . --output verification_receipt.json
    python3 -I code/verify_frozen_link_connectivity.py

The seven original `.sage` programs are Python sources. Sage is not required.
The portable single-file runner normalizes three path lookups in memory so
it also runs under native Windows. The recorded source hashes identify those
changes. The compact storage adapter changes one initialization in memory and
checks lossless round-trip equality of the complete integer matrices.

## Inputs and receipts

- `code/` contains the seven archived programs and the reconstructed
  compact replay and independent frozen-link connectivity tools.
- `data/` contains the 22 archived JSON inputs and their byte and
  SHA-256 manifest.
- `receipts/` contains the archived CPython 3.12.16 run and a fresh
  replay of this portable distribution.
- `ARCHIVAL_GUIDE.txt` documents the original program interfaces.
  The commands above describe this distribution.

The finite replay checks the ordered exchange records, terminal and
primary formulas, and the complete matrix traversal of 25,080 E8 seeds
and 9,438 D8 seeds. It also checks the E7/E6 frozen links and small D
links. The independent connectivity checker checks the codimension-one
extensions and reachability from each retained initial cluster.
