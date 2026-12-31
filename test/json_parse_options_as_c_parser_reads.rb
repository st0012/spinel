# JSON.parse reads its options as json does: object_class, array_class and
# on_load (with those) through Hash#[], so a default proc can give them;
# every other option only from the entries the Hash holds. No method of
# JSON::Parser runs, so reopening it does not change JSON.parse.
require "json"

class JSON::Parser
  def initialize(*a)
    raise "Parser#initialize ran"
  end

  def parse
    :parser_parse_ran
  end
end

class Point
  def initialize
    @h = {}
  end

  def []=(k, v)
    @h[k] = v
  end

  def inspect = "Point#{@h.inspect}"
end

def show(label, src, opts)
  r = JSON.parse(src, opts)
  puts "#{label}: #{r.inspect}"
rescue => e
  puts "#{label}: #{e.class}: #{e.message}"
end

def opts_for(n) = n == 1 ? {symbolize_names: true, max_nesting: 4} : {allow_nan: true}

show "symbolize", '{"a":[1]}', opts_for(1)
show "nan", "[NaN]", opts_for(2)
show "default proc symbolize", '{"a":1}', Hash.new { |h, k| k == :symbolize_names }
show "default proc object_class", '{"a":1}', Hash.new { |h, k| k == :object_class ? Point : nil }
show "default proc on_load", "[1]", Hash.new { |h, k| k == :on_load ? ->(x) { :changed } : nil }
show "String key", '{"a":1}', {"symbolize_names" => true}
show "max_nesting", "[[[1]]]", {max_nesting: 2}
show "max_nesting nil", "[[[1]]]", {max_nesting: nil}
show "duplicate key", '{"a":1,"a":2}', {allow_duplicate_key: false}
show "object_class", '{"a":1}', {object_class: Point}
show "on_load", '[1,{"a":2}]', {on_load: ->(x) { x.is_a?(Integer) ? x * 10 : x }}
show "additions with symbolize", '{"a":1}', {create_additions: true, symbolize_names: true}
show "Array options", "[1]", [[:max_nesting, 1]]

class Fake
  def [](k) = nil
end
show "not a Hash", "[1]", Fake.new

class ClassOpts
  def self.[](k) = nil
end
show "a Class as options", "[1]", ClassOpts

class OnlyRead
  def [](k) = k == :object_class ? Point : nil
end
show "object_class from a non-Hash", "[1]", OnlyRead.new

show "decimal_class not a class", "[1.5]", {decimal_class: 5}
