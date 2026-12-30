package kv

// The map and AVL point to the same immutable-key nodes. Overwrites replace
// just the payload. A deletion remains as a versioned tombstone until flush.
// While a cursor runs, either the state read lock or writer mutex pins the tree.
type memNode struct {
	row         record
	left, right *memNode
	height      int
	// Only the writer accesses pos. Scanners use row and the tree links.
	pos rowPosition
}

func height(n *memNode) int {
	if n == nil {
		return 0
	}
	return n.height
}
func (n *memNode) fix() { n.height = 1 + max(height(n.left), height(n.right)) }
func (n *memNode) leftRotate() *memNode {
	b := n.right
	n.right = b.left
	b.left = n
	n.fix()
	b.fix()
	return b
}
func (n *memNode) rightRotate() *memNode {
	b := n.left
	n.left = b.right
	b.right = n
	n.fix()
	b.fix()
	return b
}
func insertNode(n, x *memNode) *memNode {
	if n == nil {
		return x
	}
	if x.row.key < n.row.key {
		n.left = insertNode(n.left, x)
	} else {
		n.right = insertNode(n.right, x)
	}
	n.fix()
	balance := height(n.left) - height(n.right)
	if balance > 1 {
		if x.row.key > n.left.row.key {
			n.left = n.left.leftRotate()
		}
		return n.rightRotate()
	}
	if balance < -1 {
		if x.row.key < n.right.row.key {
			n.right = n.right.rightRotate()
		}
		return n.leftRotate()
	}
	return n
}
func (d *DB) apply(r record) {
	if old, ok := d.mem[r.key]; ok {
		d.memBytes -= old.row.charge()
		r.key = old.row.key
		old.row = r
	} else {
		node := &memNode{row: r, height: 1}
		d.mem[r.key] = node
		d.root = insertNode(d.root, node)
	}
	d.memBytes += r.charge()
	d.seq = r.seq
}

type memCursor struct {
	stack []*memNode
	end   []byte
}

func seek(root *memNode, from, until []byte) memCursor {
	it := memCursor{stack: make([]*memNode, 0, height(root)), end: until}
	for n := root; n != nil; {
		if n.row.key < string(from) {
			n = n.right
		} else {
			it.stack = append(it.stack, n)
			n = n.left
		}
	}
	return it
}
func (it *memCursor) next() (record, bool) {
	if len(it.stack) == 0 {
		return record{}, false
	}
	i := len(it.stack) - 1
	n := it.stack[i]
	if it.end != nil && n.row.key >= string(it.end) {
		it.stack = nil
		return record{}, false
	}
	it.stack = it.stack[:i]
	for t := n.right; t != nil; t = t.left {
		it.stack = append(it.stack, t)
	}
	return n.row, true
}
