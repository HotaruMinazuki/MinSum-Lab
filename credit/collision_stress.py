"""Adversarial all-collision replay of complete small LSM traces."""
from random import Random
from collections import Counter
from filtered_audit import audit,random_trace
from promoted import Promoted


def main():
    rng = Random(376)
    totals=Counter()
    for i in range(800):
        trace=random_trace(rng)
        a,k=audit(trace,i,factory=Promoted,remember=True,collide=True)
        b,r=audit(trace,i)
        assert a==b
        totals.update(k)
    print('all-collision repeated-key random input traces',800)
    for name in ('input_winners','index_rows','ram_candidates','false_probes','point_probes','trie_adds','trie_removes','exact_invalidations','rehash_probes'):
        print(name,totals[name])
    print('all-collision differential checks passed')


if __name__=='__main__':
    main()

