class Foo; def who = "top"; end
module Inc; class Foo; def who = "inc"; end; end
module Cst; Foo = 5; end
module Plain; end
def g(v) = (v::Foo rescue $!.class)
class K; end
class BO < BasicObject; end
class Object; include Inc; end
class KC; include Cst; end
module MC; include Cst; end
[K, Object, Inc, Cst, KC, MC, Plain, BO, Comparable].each { |k| p [k, g(k)] }
p defined?(K.itself::Foo), defined?(KC.itself::Foo), defined?(Plain.itself::Foo)
