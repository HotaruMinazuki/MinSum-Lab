package main

import kv "minsumkv"

func init() {
	policies["whole"] = func(c Config) kv.Policy {
		return &kv.Deadline{BytesPerUnit: c.UnitBytes, InputBytesLimit: uint64(c.TempBytes) / 2, CarryBase: true}
	}
	policies["deadline"] = func(c Config) kv.Policy {
		return &kv.Deadline{BytesPerUnit: c.UnitBytes, InputBytesLimit: uint64(c.TempBytes) / 2}
	}
}
