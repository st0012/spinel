require "json"
p JSON.parse("[1, 2]")
p JSON.parse('{"a": 1}', symbolize_names: true)
module Wrap
  def parse(s, *a) = "wrapped:" + super.inspect
end
JSON.singleton_class.prepend(Wrap)
p JSON.parse("[1]")
module Ext
  def parse(s, *a) = "ext:" + super.inspect
end
JSON.extend(Ext)
p JSON.parse("[2]")
JSON.define_singleton_method(:parse) { |s, *a| "dsm:#{s}" }
p JSON.parse("[3]")
JSON.instance_eval { def parse(s, *a) = "ie:#{s}" }
p JSON.parse("[4]")
