# A top-level `def proc` that answers nil: `m(&proc { })` passes no block.
def proc(&b) = nil
p [].each(&proc { |x| x })
p({a: 1}.each(&proc { |k, v| v }).class)
p 2.times(&proc { }).class
def walk = [1, 2].map(&proc { |v| v * 10 }).class
p walk
