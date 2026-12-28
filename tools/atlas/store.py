"""Byte format for frozen proof inputs. Hash the UNPACKED bytes too.

A .lx is XZ-compressed. Each page has a count n, n delta bytes and then
one little-endian unsigned word per escaped (255) delta. The accumulator
resets on every page and wraps modulo 2^32. Order and duplicates survive.
"""
from __future__ import annotations

from array import array
from functools import lru_cache
import hashlib
import itertools
import json
import lzma
from pathlib import Path
import struct
import sys

from ..towpath import ROOT, require, sha

HEADER = struct.Struct("<I")


def undelta(raw):
    require(sys.byteorder=="little" and array("I").itemsize == 4, "requires uint32 LE")
    src = memoryview(raw)
    pos = 0
    while pos < len(src):
        require(pos+4 <= len(src), "lens header")
        n, = HEADER.unpack_from(src,pos)
        require(n <= 24000000 and pos+4+n <= len(src), "lens page size")
        tags = src[pos+4:pos+4+n].tobytes()
        pos2 = pos+4+n
        end = pos2+4*tags.count(b"\xff")
        require(end <= len(src), "lens payload")
        extra = iter(src[pos2:end].cast("I"))
        digest = array("I", (u & 0xffffffff for u in itertools.accumulate(
            x if x!=255 else next(extra) for x in tags)))
        yield n, HEADER.pack(n), digest.tobytes()
        pos = end


def location(name):
    path = (ROOT/name).resolve()
    require(path.is_relative_to(ROOT) and path.is_file(), "unavailable artifact " + name)
    return path


def inflate(record):
    b = location(record["file"]).read_bytes()
    if "compressed" in record:
        require(sha(b) == record["compressed"], "compressed table " + record["file"])
        b = lzma.decompress(b)
        if "lens" in record:
            yield from (piece for _,x,y in undelta(b) for piece in (x,y))
            return
    if "pad" in record:
        lines = b.split(b"\n")
        for k,v in record["pad"].items():
            i = int(k)
            require(0 <= i < len(lines) and 0 < v <= 1024, "source padding")
            lines[i] += b" "*v
        b = b"\n".join(lines)
    if record.get("crlf"):
        b = b.replace(b"\n",b"\r\n")
    yield b


def extract(record, sink=None):
    h, size = hashlib.sha256(), 0
    for block in inflate(record):
        h.update(block)
        size += len(block)
        if sink is not None:
            sink.write(block)
    require(h.hexdigest() == record["id"] and size == record.get("size",size),
            "unpacked artifact " + record["file"])


def raw(record):
    import io
    sink = io.BytesIO()
    extract(record, sink)
    return sink.getvalue()


def manifests():
    return {p.stem:json.loads(p.read_bytes()) for p in sorted((ROOT/"packages").glob("*.json"))}
