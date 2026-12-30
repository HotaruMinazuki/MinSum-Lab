"""Optional partial exact index of first-collision rows.
A compressed binary trie avoids full-chain walks on known collisions.
All keys and nodes belong to the simulated immutable LSM file layout.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
from routed import Directory, Filtered, Node, Input


@dataclass(slots=True)
class Leaf:
    key: int
    entry: Node


@dataclass(slots=True)
class Branch:
    bit: int
    child: list[Leaf | Branch]


class Index:
    def __init__(self,cost):
        self.root = None
        self.cost = cost

    def step(self,branch,key):
        self.cost['trie_branches'] += 1
        return (key >> branch.bit) & 1

    def search(self,key):
        n = self.root
        while isinstance(n,Branch):
            n = n.child[self.step(n,key)]
        return n

    def locate(self,key):
        self.cost['trie_queries'] += 1
        leaf = self.search(key)
        return leaf.entry if leaf is not None and leaf.key == key else None

    def install(self,key,entry):
        self.cost['trie_adds'] += 1
        old = self.search(key)
        new = Leaf(key,entry)
        if old is None:
            self.root = new
            return
        assert old.key != key
        bit = (old.key ^ key).bit_length()-1
        parent,n = None,self.root
        while isinstance(n,Branch) and n.bit > bit:
            parent = n
            side = self.step(n,key)
            n = n.child[side]
        assert not isinstance(n,Branch) or n.bit < bit
        pair = [n,new] if key>>bit & 1 else [new,n]
        branch = Branch(bit,pair)
        if parent is None:
            self.root = branch
        else:
            parent.child[side] = branch

    def remove(self,key,entry):
        self.cost['trie_removes'] += 1
        ancestor,parent,n = None,None,self.root
        side = up = None
        while isinstance(n,Branch):
            ancestor,parent = parent,n
            up,side = side,self.step(n,key)
            n = n.child[side]
        assert n.key==key and n.entry is entry
        if parent is None:
            self.root = None
        elif ancestor is None:
            self.root = parent.child[1-side]
        else:
            ancestor.child[up] = parent.child[1-side]


class PromotingDirectory(Directory):
    def __init__(self,*args):
        super().__init__(*args)
        self.trie = Index(self.cost)

    def detach(self,node):
        if node.bucket >= 0:
            super().detach(node)
        else:
            self.trie.remove(node.run.memo[node.offset],node)

    def invalidate(self,key,t):
        self.cost['ram_filter_queries'] += 1
        if not self.count:
            return False
        warm = self.trie.locate(key)
        if warm is not None:
            r,i = warm.run,warm.offset
            assert r.memo[i] == key
            found = r.matches(i,key)
            assert found
            self.uninstall(r,i)
            r.clear(i,t)
            return True
        node = self.heads[self.code(key)]
        while node is not None:
            nxt = node.next
            r,i = node.run,node.offset
            assert i not in r.memo
            if r.matches(i,key):
                self.uninstall(r,i)
                r.clear(i,t)
                return True
            # The failed read already gave us this row's complete key.
            super().detach(node)
            self.trie.install(r.memo[i],node)
            node = nxt
        return False


class Promoted(Filtered):
    def __init__(self,epsilon=Q(1,4),key_bits=32,seed=None,remember=True):
        if not remember:
            raise ValueError('Promoted requires the exact header on each collision.')
        super().__init__(epsilon,key_bits,seed,True)
        self.router = PromotingDirectory(self.epsilon,self.key_bits,self.rng,self.cost)

