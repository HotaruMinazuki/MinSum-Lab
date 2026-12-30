"""Optional global approximate index over per-file live row headers.

Only the bucket heads and a shared linear fingerprint are global. A row's
doubly linked node is in its own file sidecar. All equality decisions
inspect the actual row key. This is stronger than per-file-only metadata.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil
from filtered import Filtered, Input, Run


@dataclass(eq=False,slots=True)
class Node:
    run: Run
    offset: int
    bucket: int = -1
    prev: Node | None = None
    next: Node | None = None


class Directory:
    def __init__(self,epsilon,key_bits,rng,cost):
        self.epsilon,self.key_bits = epsilon,key_bits
        self.rng,self.cost = rng,cost
        self.count = self.capacity = 0
        self.masks = self.heads = self.tables = ()
        self.nibbles = (key_bits+3)//4

    def linear(self,key):
        code = 0
        for mask in self.masks:
            code = code*2+((key & mask).bit_count() & 1)
        return code

    def code(self,key):
        if not self.tables:
            self.cost['hash_rows'] += len(self.masks)
            return self.linear(key)
        self.cost['digit_lookups'] += self.nibbles
        result = 0
        for table in self.tables:
            result ^= table[key & 15]
            key >>= 4
        return result

    def link(self,node):
        key = node.run.rows[node.offset].value.key
        bucket = self.code(key)
        node.bucket,node.prev,node.next = bucket,None,self.heads[bucket]
        if node.next is not None:
            node.next.prev = node
        self.heads[bucket] = node

    def ensure(self,count):
        # The caller has already removed all exact overwrites. count is
        # precisely the forthcoming distinct-key population, not raw input.
        if count <= self.capacity:
            return
        prior = self.heads
        self.capacity = 1 << (count-1).bit_length()
        b = (ceil(Q(self.capacity)/self.epsilon)-1).bit_length()
        self.masks = tuple(self.rng.getrandbits(self.key_bits) for _ in range(b))
        self.cost['seed_words'] += b
        if b > self.nibbles:
            # A linear map is the XOR of its values on disjoint digits.
            # The table computes the same private mask map as linear().
            self.tables = tuple(
                tuple(self.linear(digit << shift) for digit in range(16))
                for shift in range(0,self.key_bits,4))
            self.cost['table_mask_tests'] += 16*self.nibbles*b
        self.heads = [None]*(1<<b)
        self.cost['directory_resizes'] += 1
        self.cost['bucket_allocations'] += len(self.heads)
        self.cost['bucket_rows_scanned'] += len(prior)
        for head in prior:
            while head is not None:
                node,head = head,head.next
                self.cost['rehash_probes'] += 1
                self.link(node)

    def install(self,run):
        run.nodes = [Node(run,i) for i in range(len(run.rows))]
        for node in run.nodes:
            self.link(node)
            self.count += 1
            self.cost['route_installs'] += 1
        assert self.count <= self.capacity

    def detach(self,node):
        assert node.bucket >= 0
        if node.prev is not None:
            node.prev.next = node.next
        else:
            assert self.heads[node.bucket] is node
            self.heads[node.bucket] = node.next
        if node.next is not None:
            node.next.prev = node.prev
        node.prev = node.next = None
        node.bucket = -1

    def uninstall(self,run,i):
        node = run.nodes[i]
        assert node is not None
        self.detach(node)
        run.nodes[i] = None
        self.count -= 1
        self.cost['route_uninstalls'] += 1

    def invalidate(self,key,t):
        self.cost['ram_filter_queries'] += 1
        if not self.count:
            return False
        node = self.heads[self.code(key)]
        while node is not None:
            r,i = node.run,node.offset
            if r.matches(i,key):
                self.uninstall(r,i)
                r.clear(i,t)
                return True
            node = node.next
        return False


class Routed(Filtered):
    def __init__(self,epsilon=Q(1,4),key_bits=32,seed=None,remember=False):
        super().__init__(epsilon,key_bits,seed,remember)
        self.router = Directory(self.epsilon,self.key_bits,self.rng,self.cost)

