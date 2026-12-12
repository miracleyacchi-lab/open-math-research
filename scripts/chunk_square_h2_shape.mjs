// Opt-in source-only transformation for one retained shapeData declaration.
// Preserve every array entry and all text outside that declaration.
import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';

function chunkShape(source, block) {
  if (!Number.isSafeInteger(block) || block < 0) throw Error('invalid block');
  const header = new RegExp('^(?:set_option maxRecDepth 10000 in\\n)?def shapeData' + block +
    ' : ReducedData :=\\s*⟨⟨([\\s\\S]*?)⟩,\\s*([\\s\\S]*?)⟩(?=\\ndef reduced' + block + ' :)', 'gm');
  const matches = [...source.matchAll(header)];
  if (matches.length !== 1) throw Error('expected one unchunked shapeData declaration');
  const match = matches[0];
  const literal = '#\\[([^\\]]*)\\]';
  const fields = text => [...text.matchAll(new RegExp(literal, 'g'))].map(x => x[1].trim() ? x[1].split(',').map(v => v.trim()) : []);
  const inner = fields(match[1]), outer = fields(match[2]);
  const form = text => text.replace(new RegExp(literal, 'g'), 'A').replace(/\s/g, '');
  if (form(match[1]) !== 'A,A,A,A,A,A' || form(match[2]) !== 'A,A' ||
      inner.length !== 6 || outer.length !== 2 || inner[2].length || inner[3].length)
    throw Error('unexpected shapeData structure');
  const specs = [['Rx','ℤ',inner[0]], ['Sx','ℤ',inner[1]], ['Columns','ℕ',inner[4]],
    ['Pivots','ℕ',inner[5]], ['Own','ℕ',outer[0]], ['Coords','ℕ',outer[1]]];
  function balanced(names) {
    if (names.length === 1) return names[0];
    const mid = Math.floor(names.length / 2);
    return '(' + balanced(names.slice(0,mid)) + ' ++ ' + balanced(names.slice(mid)) + ')';
  }
  let out = '/-! Bound the compiler\'s recursion by separating the exact original shape\n' +
    'arrays into small definitions. Balanced append preserves their order. -/\n';
  for (const [field,type,values] of specs) {
    if (!values.length || values.some(v => !(type === 'ℕ' ? /^\d+$/ : /^-?\d+$/).test(v)))
      throw Error('unexpected numeric array: ' + field);
    const name = 'shape' + field + block, names = [];
    for (let i=0; i<values.length; i+=96) {
      const chunk = name + 'Chunk' + names.length;
      names.push(chunk);
      out += `private def ${chunk} : Array ${type} := #[${values.slice(i,i+96).join(',')}]\n\n`;
    }
    out += `set_option maxRecDepth 100000 in\nprivate def ${name} : Array ${type} :=\n  ${balanced(names)}\n\n`;
  }
  out += `set_option maxRecDepth 100000 in\ndef shapeData${block} : ReducedData :=\n` +
    `  ⟨⟨shapeRx${block},shapeSx${block},#[],#[],shapeColumns${block},shapePivots${block}⟩,\n` +
    `    shapeOwn${block},shapeCoords${block}⟩`;
  return source.slice(0,match.index) + out + source.slice(match.index + match[0].length);
}

export {chunkShape};
if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  const [src, dest, block, ...rest] = process.argv.slice(2);
  if (!src || !dest || !/^\d+$/.test(block ?? '') || rest.length)
    throw Error('usage: node scripts/chunk_square_h2_shape.mjs SOURCE NEW_OUTPUT BLOCK');
  fs.writeFileSync(dest, chunkShape(fs.readFileSync(src,'utf8'), Number(block)), {flag:'wx'});
}
