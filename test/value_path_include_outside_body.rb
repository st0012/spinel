class Base; class Foo; def who = "base"; end; end
module Inc; class Foo; def who = "inc"; end; end
module Inc2; class Foo; def who = "inc2"; end; end
module Plain; end
def f(v) = v::Foo.new.who
def g(v) = (v::Foo rescue $!.class)
class K < Base; end
K.include(Inc)
class C2 < Base; if ARGV.empty? then include Inc end; end
K3 = Class.new(Base) { include Inc }
class P < Base; prepend Inc; end
class Own < Base; include Inc; class Foo; def who = "own"; end; end
class Two < Base; include Inc; include Inc2; end
class Sub < K; end
module M2; include Inc2; end
class Late < Base; end
p g(Late)
Late.include(Inc2)
class OP < Base; prepend Inc2; class Foo; def who = "op"; end; end
Base.include(Inc2)
[K, C2, K3, P, Own, Two, Sub, M2, Base, Inc, Inc2, Late, OP].each { |k| puts "#{k}: #{f(k)}" }
p g(Plain), g(Object), g(3), defined?(Plain::Foo)
x = K; p defined?(x::Foo), (defined?(Plain.itself::Foo))
