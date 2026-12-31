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

# a subclass of the standard Set in a class with a superclass, and one of
# a module's own Set that is a Set subclass itself, keep Set's module
class Foo; end
class Bar < Foo
  class B < Set; end
end
p Bar::B.new([1]), Bar::B.ancestors.take(3)
module Mx; class Set < ::Set; end; end
module Mx; class D < Set; end; end
p Mx::D.new([3])

# a module's Set made a Set subclass and reopened later, a subclass that
# includes a program module named SubclassCompatible (by a path or nested
# in it), keep Set's module
module My; class Set < ::Set; end; end
module My; class Set; def hi = 1; end; end
module My; class D < Set; end; end
p My::D.new([4])
module Xm
  module SubclassCompatible; def extra = 7; end
end
class XS < Set
  include Xm::SubclassCompatible
end
p XS.new([5]), XS.new([5]).extra
class NS < Set
  module SubclassCompatible; def hi = "hi"; end
  include SubclassCompatible
end
p NS.new([6]), NS.new([6]).hi
