# A class value's `[]` that runs before a later `class << Array;
# alias_method :[], :new; end` is still the builtin Array.[] (and Hash.[]
# stays the builtin). After the alias runs, the call runs the alias.
def pick(i) = [Array, Hash, 3][i]
k = pick(0)
h = pick(1)

p k[5]
p k[1, 2]
p k[]
p h[1, 2]
2.times do |j|
  p k[j]
end
if ARGV.empty?
  p k[7]
end

class << Array
  alias_method :[], :new
end

p k[2]
p k[2, 7]
p(k[2] { |x| x * 2 })
p pick(0)[3]
