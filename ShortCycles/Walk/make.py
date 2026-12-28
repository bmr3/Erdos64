from fractions import Fraction as Q
from math import ceil
from sys import argv
from pathlib import Path

D = 1 << 192
power=Q(1)
with open("columns.dat","w") as out:
    for i,line in enumerate(Path(argv[1]).read_text().splitlines()[:2048],1):
        power *= Q(1000001,1000000)
        j,c,r,_,_ = line.split()
        if int(j)!=i:raise ValueError
        print(ceil(D*power*Q(c)),file=out)
