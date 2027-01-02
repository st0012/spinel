# A class that names no superclass is a subclass of Object. Its class-side
# lookup goes through Object's singleton class, so a module that Object
# extends answers a class method of it, ahead of Object's instance methods.
module Greet
  def greet = "greet #{name}"
  def pair(x) = "pair #{x}"
end

class Plain; end
p((Plain.greet rescue $!.class))

class Object; extend Greet; end
p Plain.greet
p Plain.pair(2)
p Plain.respond_to?(:greet)
p((Plain.new.greet rescue $!.class))

# a subclass, and a class that defines its own method and calls super
class Sub < Plain; end
p Sub.greet
class Own; def self.greet = "own " + super; end
p Own.greet

# Object's own instance method of the same name comes after the module
class Object; def tag = "inst"; end
module Tagger; def tag = "ext"; end
class Object; extend Tagger; end
p Plain.tag, Sub.tag, Object.tag, Plain.new.tag
[Plain, Plain.new, Sub].each { |v| p v.tag }

# class values held in a block parameter, a hash key and a method parameter
[Plain, Sub, Object].each { |k| p k.greet }
{Plain => 1}.each_key { |k| p k.greet }
def greet_of(k) = k.greet
p greet_of(Sub)

# a module under an if that runs, and one under an if that does not
module On; def on = "on"; end
module Off; def off = "off"; end
class Object
  extend On if ENV.fetch("SPINEL_TEST_UNSET_VAR", "on") == "on"
  extend Off if ENV.fetch("SPINEL_TEST_UNSET_VAR", "on") == "off"
end
p Plain.on
p((Plain.off rescue $!.class))

# a module that BasicObject extends
module Base; def base = "base"; end
class BasicObject; extend ::Base; end
class Later; end
p Later.base
