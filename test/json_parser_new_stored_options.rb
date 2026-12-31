# JSON::Parser.new reads the options json's C parser takes from the
# entries the Hash holds: a default proc gives none of them.
require "json"

dp = Hash.new { |h, k| k == :symbolize_names }
p JSON::Parser.new('{"a":1}', dp).parse
p JSON::Parser.new('{"a":1}', {symbolize_names: true}).parse
p JSON::Parser.new("[NaN]", Hash.new(true)).parse rescue p $!.class
p JSON.parse!("[NaN]")
begin
  JSON::Parser.new("[1]", [1])
rescue TypeError => e
  p e.message
end
