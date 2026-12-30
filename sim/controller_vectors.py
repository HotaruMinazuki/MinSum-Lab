"""Common fixed-price inputs shared by Python and Go. Generate digest test data."""
from hashlib import sha256
import json
from pathlib import Path
from .deadline import Deadline
from .model import members


def cases():
    yield [5,3,2,5,0,0,0,0,0]
    yield [7,2,4,1,27,15,9,1,1,1,1,1]+[0]*110
    yield [1,0,0,0,0,300,1,5,1,73,28,12,7,6,5,4,3,2,1]+[0]*150
    for n in (1,2,3,7,23,29,57):
        yield [n]*96+[0]*200
    # Non-cryptographic 32-bit LCG is for language-independent test cases.
    state=3495587
    for i in range(640):
        xs=[]
        for _ in range(128):
            state=(1664525*state+1013904223)&0xffffffff
            level=(state>>23)%9
            xs.append((state>>11)%(2**level)+1 if state%8>1 else 0)
        yield xs


def main():
    count=steps=folds=0
    combined=sha256()
    for weights in cases():
        count+=1
        d=Deadline()
        price={}
        fresh=0
        for t,a in enumerate(weights,1):
            steps+=1
            batch=0
            if a:
                fresh+=1
                batch=1<<(fresh-1)
                price[batch]=a
            def weight(mask):
                return sum(price[bit] for bit in members(mask))
            d.advance(t,batch,weight)
            row="".join(",".join(str(b.bit_length()) for b in members(g))+";" for g in sorted(d.files,key=lambda z:z&-z))
            combined.update((row+"\n").encode("ascii"))
        folds+=d.stats.inherited
    out=Path(__file__).resolve().parents[1]/"engine"/"testdata"/"controller.json"
    out.parent.mkdir(exist_ok=True)
    data=dict(generator="sim.controller_vectors",cases=count,steps=steps,inheritances=folds,digest=combined.hexdigest())
    out.write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    print(data)


if __name__=="__main__":
    main()
