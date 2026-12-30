# A top-level `def proc` that answers nil: `m(&proc { })` passes no block.
def proc(&b) = nil
p [].each(&proc { |x| x })
p({a: 1}.each(&proc { |k, v| v }).class)
p 2.times(&proc { }).class
