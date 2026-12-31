# A class whose superclass is a program's own class named Set, in a module
# around it, is not a subclass of the standard Set: it gets no
# Set::SubclassCompatible, and a module named SubclassCompatible beside it
# is not taken for Set's.
module M
  class Set
    def initialize(x) = @x = x
  end
  class B < Set
  end
end
p M::B.new(1).inspect.start_with?("#<M::B")

module N
  module SubclassCompatible
    def inspect = "compat-of-N"
  end
  class Set
    def inspect = "N::Set"
  end
  class B < Set
  end
end
p N::B.new
p N::B.ancestors.take(3)

# a subclass of the standard Set in a module with its own
# SubclassCompatible gets Set's
require "set"
module P
  module SubclassCompatible
    def inspect = "compat-of-P"
  end
  class S < Set
  end
  class T < ::Set
  end
end
p P::S.new([1]), P::T.new([2])
p P::S.ancestors.include?(P::SubclassCompatible), P::S.ancestors.size > Set.ancestors.size
p Set[1]
