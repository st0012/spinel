# The same for Hash: a class value's `[]` ahead of a later
# `class << Hash; alias_method :[], :new; end` is the builtin Hash.[].
def pick(i) = [Array, Hash, 3][i]
h = pick(1)
p h[1, 2]
p h[[[3, 4]]]
class << Hash
  alias_method :[], :new
end
p h[3].default
p k = pick(0)[2]
