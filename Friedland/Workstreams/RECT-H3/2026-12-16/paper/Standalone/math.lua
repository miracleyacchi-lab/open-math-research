function Math(el)
  local t=el.text
  t=t:gsub("{\\rm%s+([^{}]+)}", "\\mathrm{%1}")
  t=t:gsub("{\\bf%s+([^{}]+)}", "\\mathbf{%1}")
  t=t:gsub("\\hbox%s*{", "\\text{")
  t=t:gsub("\\tbinom", "\\binom")
  t=t:gsub("\\rm%s+([A-Za-z]+)", "\\mathrm{%1}")
  t=t:gsub("\\bf%s+([A-Za-z0-9]+)", "\\mathbf{%1}")
  t=t:gsub("{([^{}]-)\\over%s*([^{}]-)}", "\\frac{%1}{%2}")
  t=t:gsub("\\hline", "")
  t=t:gsub("\\begin{array}{([lcr|]+)}", function(a) return "\\begin{array}{"..a:gsub("|","").."}" end)
  el.text=t
  return el
end
