set -e
WORK=${WORK:-$PWD/lean_dl}; mkdir -p "$WORK"; cd "$WORK"
curl -sSfL -o elan-init.sh https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh
sh elan-init.sh -y --default-toolchain none >/dev/null 2>&1
curl -sSfL -o lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst
python3 -m pip install -q zstandard
python3 -c "import zstandard,sys;d=zstandard.ZstdDecompressor();d.copy_stream(open('lean.tar.zst','rb'),open('lean.tar','wb'))"
tar xf lean.tar
~/.elan/bin/elan toolchain link leanprover/lean4:v4.36.0 "$WORK"/lean-4.36.0-linux
echo LEAN_INSTALL_DONE
