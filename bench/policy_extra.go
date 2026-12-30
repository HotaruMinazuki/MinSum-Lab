package main

import kv "minsumkv"

func init() {
	policies["whole"] = func(c Config) kv.Policy {
		return &kv.Deadline{BytesPerUnit: c.UnitBytes, InputBytesLimit: uint64(c.TempBytes) / 2, CarryBase: true}
	}
	for _, key := range []string{"mapped", "filtered", "metered", "index", "heads", "collect", "skip", "hold", "isolate", "churn"} {
		policies[key] = policies["whole"]
	}
	policies["metered-ab"] = policies["adaptive"]
	policies["collect-ab"] = policies["adaptive"]
	policies["churn-ab"] = policies["adaptive"]
	policies["deadline"] = func(c Config) kv.Policy {
		return &kv.Deadline{BytesPerUnit: c.UnitBytes, InputBytesLimit: uint64(c.TempBytes) / 2}
	}
}

func (c Config) directorySettings() (rowIndex bool, heads int, retire bool) {
	switch c.Policy {
	case "index":
		return true, 0, false
	case "heads", "collect", "collect-ab", "skip", "hold", "isolate", "churn", "churn-ab":
		return true, min(c.CacheBytes/3, 4<<20), c.Policy != "heads"
	default:
		return false, 0, false
	}
}

func (c Config) churnSettings() (skip, hold, base bool) {
	switch c.Policy {
	case "skip":
		return true, false, false
	case "hold":
		return false, true, false
	case "isolate":
		return false, false, true
	case "churn", "churn-ab":
		return true, true, true
	}
	return false, false, false
}

func (c Config) readerSettings() (mapped bool, filter int, metered bool) {
	switch c.Policy {
	case "mapped":
		return true, 0, false
	case "filtered":
		return true, 12, false
	case "metered", "metered-ab", "index", "heads", "collect", "collect-ab", "skip", "hold", "isolate", "churn", "churn-ab":
		return true, 12, true
	default:
		return false, 0, false
	}
}
