// Only unused residual row selections are replaced. The existing fixed-row
// checker permits repeated original rows; neither factors nor checks change.
export function pruneUnusedResidualRows(src) {
  const local = src.match(/private def localOrders[\s\S]*?(?=private def crossOrders)/);
  const stack = src.match(/private def stackOrder : Array ℕ := #\[([0-9,\s]+)\]/);
  if (!local || !stack) throw Error('missing retained selections');
  const read = s => s.match(/\d+/g).map(Number);
  const selected = read(stack[1]);
  if (selected.length !== 144 || new Set(selected).size !== 144 || selected.some(i => i >= 234)) throw Error('stack shape');
  let block = 0;
  const counts = [];
  const updated = local[0].replace(/#\[([0-9,\s]+)\]/g, (all, raw) => {
    const order = read(raw), b = block++;
    if (b >= 4 || order.length !== 213 || new Set(order).size !== 213 || order.some(i => i >= 213)) throw Error('local shape');
    const keep = new Set(selected.filter(i => 102 + 33*b <= i && i < 102 + 33*(b+1)).map(i => 180+i-102-33*b));
    counts.push(keep.size);
    let i = 0;
    return '#[' + raw.replace(/\d+/g, v => {
      const pos = i++;
      return pos < 180 || keep.has(pos) ? v : String(order[0]);
    }) + ']';
  });
  if (block !== 4 || counts.join(',') !== '15,15,15,9') throw Error('unexpected retained residual counts');
  console.log('RETAINED_RESIDUAL_ROWS', counts.join(','), 'PADDED_ROWS', 78);
  return src.slice(0, local.index) + updated + src.slice(local.index+local[0].length);
}
