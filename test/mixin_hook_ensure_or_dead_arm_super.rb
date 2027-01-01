# A mixin hook whose super runs in an ensure clause after a return, or whose
# only other super sits in an arm that never runs (`if false`), mixes the
# module in and does nothing else.
$log = []
def lg(x)
  $log << x
  x
end

module EnsureSuper
  def self.append_features(base)
    begin
      return
    ensure
      super
    end
  end
  def a = :a
end

module DeadArmSuper
  def self.append_features(base)
    super(lg(base)) if false
    super
  end
  def b = :b
end

module DeadUnless
  def self.prepend_features(base)
    unless true
      super(lg(base))
    end
    super
  end
  def c = :c
end

module LiveArm
  def self.append_features(base)
    if true
      super
    else
      lg(:no)
    end
  end
  def d = :d
end

module OnlyDeadSuper
  def self.append_features(base)
    super if false
  end
  def e = :e
end

module EnsureAfterNil
  def self.included(base)
    begin
      nil
    ensure
      super
    end
  end
  def f = :f
end

class A
  include EnsureSuper
  include DeadArmSuper
  prepend DeadUnless
  include LiveArm
  include OnlyDeadSuper
  include EnsureAfterNil
end

o = A.new
p o.a, o.b, o.c, o.d, o.f
p o.respond_to?(:e)
p A.ancestors.take(6)
p $log

B = Class.new { include DeadArmSuper }
p B.new.b
