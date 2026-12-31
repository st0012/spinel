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

class Depth
  def to_int = 2
end
show "max_nesting answers to_int", "[[[1]]]", {max_nesting: Depth.new, object_class: Hash}

class Bare < BasicObject; end
show "decimal_class a BasicObject", "[1]", {decimal_class: Bare.new}

class Marker
  def self.json_create(h) = "made"
end
class MethodOpts < Hash
  def method(n) = ->(*a) { true }
end
mo = MethodOpts.new
mo[:symbolize_names] = true
show "own method of a Hash subclass", '{"json_class":"Marker"}', mo

class Sink
  def initialize(h) = @h = h
  def []=(k, v)
    @h[k] = v
  end
  def call(k, v)
    @h[k] = v
  end
end
Sink.new({}).call(:a, 1)
show "own []= and call beside", '{"a":1}', {object_class: Hash}

class Quiet
  def [](k) = nil
  def ==(o) = (puts "own == ran"; false)
  def respond_to?(m, p = false) = (puts "own respond_to? ran"; super)
end
q = Quiet.new
begin
  JSON.parse("[1]", q)
rescue NoMethodError => e
  p e.receiver.equal?(q), e.name
end

class FetchOpts
  def [](k) = nil
  def fetch(k, d) = (puts "own fetch #{k} #{d}"; d)
end
show "own fetch of a non-Hash", "[1]", FetchOpts.new
