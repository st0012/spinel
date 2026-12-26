# spinel: reject-unsupported: a parameter default that reads a local an earlier default writes
# The same for keyword defaults: b's default reads the y that a's wrote.
def kw(a: (y = 1), b: y) = [a, b]
p kw
