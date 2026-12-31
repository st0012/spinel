require "json"
class JSON::Parser
  def parse = :reopened
end
module W
  def parse(*) = super
end
JSON.singleton_class.prepend(W)
p JSON.parse("[1]", {})
p JSON.parse('{"a": [1]}', symbolize_names: true)
p (JSON.parse('[[[1]]]', max_nesting: 2) rescue $!.class)
module JSON
  module_function :parse
end
p JSON.parse("[1, 2]")
class Box; include JSON; def run = parse('{"b": 2}', symbolize_names: true); end
p Box.new.run
