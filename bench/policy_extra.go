package main

import kv "minsumkv"

func init() {
	policies["whole"] = func(c Config) kv.Policy {
		return &kv.Deadline{BytesPerUnit: c.UnitBytes, InputBytesLimit: uint64(c.TempBytes) / 2, CarryBase: true}
	}
	for _, key := range []string{"mapped", "filtered", "metered"} {
		policies[key] = policies["whole"]
	}
	policies["metered-ab"] = policies["adaptive"]
	policies["deadline"] = func(c Config) kv.Policy {
		return &kv.Deadline{BytesPerUnit: c.UnitBytes, InputBytesLimit: uint64(c.TempBytes) / 2}
	}
}

func (c Config) readerSettings() (mapped bool, filter int, metered bool) {
	switch c.Policy {
	case "mapped":
		return true, 0, false
	case "filtered":
		return true, 12, false
	case "metered", "metered-ab":
		return true, 12, true
	default:
		return false, 0, false
	}
}
