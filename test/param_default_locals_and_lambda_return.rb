# Parameter defaults that stay compiled next to the two refused shapes
# (a `return` in a default, a read of a local an earlier default writes).
def lam(v = -> { return 4 }.call) = v
p lam
def lam2(v = lambda { return 5 }.call) = v
p lam2
def same(a = (y = 10; y + 1)) = a
p same
def param_read(a, b = a * 2) = [a, b]
p param_read(3)
def ordered((x, y), seed: (x = 3), before: x) = [seed, before, x, y]
p ordered([7, 8])
def blk_local(a = [1, 2].map { |e| z = e; z * 2 }, b = 3) = [a, b]
p blk_local
