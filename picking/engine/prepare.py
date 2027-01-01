"""Generate one experimental translation unit outside the upstream source tree."""

from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
expected = "b149c77d90cedc34346f9e8f73d1a0e49c8e2b880b2ec3d11d593dfb414dc2bb"
if __name__ == "__main__":
    tree = Path(sys.argv[1]).resolve(strict=True)
    out = Path(sys.argv[2]).resolve()
    if out.is_relative_to(tree):
        raise ValueError("use an output directory outside the upstream source")
    data = (tree / "db/compaction/compaction_picker_level.cc").read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(
            "need original git archive of RocksDB 4735ecb1bdcc26c037cca6ecd0107a07caa5017a"
        )
    text = data.decode()
    begin = text.index("  const std::vector<int>& file_scores =")
    end = text.index("  unsigned int cmp_idx;", begin)
    if text[begin:end].count("FilesByCompactionPri") != 1 or text.count("file_scores =") != 1:
        raise ValueError("unexpected selector")
    insertion = r"""  const auto& original_order = vstorage_->FilesByCompactionPri(start_level_);
  std::vector<int> changed_order;
  if (start_level_ == 1 && output_level_ == 2 &&
      ioptions_.compaction_pri == kMinOverlappingRatio &&
      vstorage_->NextCompactionIndex(start_level_) == 0) {
    pick_lab::Rank(vstorage_, original_order, &changed_order);
  }
  const auto& file_scores =
      changed_order.empty() ? original_order : changed_order;

"""
    result = text[:begin] + insertion + text[end:]
    spot = result.index("namespace ROCKSDB_NAMESPACE {")
    result = result[:spot] + '#include "rank.h"\n\n' + result[spot:]
    out.mkdir(parents=True, exist_ok=True)
    (out / "picker.cc").write_text(result, encoding="utf8", newline="\n")
    setup = (
        (HERE / "targets.cmake").read_text(encoding="utf8").replace("@DRIVER@", HERE.as_posix())
    )
    (out / "setup.cmake").write_text(setup, encoding="utf8", newline="\n")
