# A call to minmax loads Spinel's own Enumerable code. That does not change
# what a step sequence responds to.
s = 1.step(10, 3)
p s.respond_to?(:step)
p 1.step(10, 3).each { }.respond_to?(:step)
p (1..4).step(2).each { }.respond_to?(:begin)
p [3, 1].minmax
