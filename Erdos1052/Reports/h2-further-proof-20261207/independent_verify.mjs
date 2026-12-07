#!/usr/bin/env node
// Independent Node/BigInt verification of the frozen ordinary-supply certificates.
// This file was implemented from certificates.json, without reading verify.py.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const inputPath = process.argv[2] ?? path.join(here, 'certificates.json');
const outputPath = process.argv[3] ?? path.join(here, 'node_verification.json');
const expectedSHA256 = '110fe979efd08ff9b8a8bfa8668ee81887b7cfa0e853b2bd03971873bd06901c';
const inputBytes = fs.readFileSync(inputPath);
const sha256 = bytes => crypto.createHash('sha256').update(bytes).digest('hex');

function requireTrue(condition, message) {
  if (!condition) throw new Error(message);
}
requireTrue(sha256(inputBytes) === expectedSHA256, 'Frozen input SHA-256 mismatch');
const data = JSON.parse(inputBytes.toString('utf8'));
requireTrue(data.schema === 'erdos1052-forced-ordinary-collision-v1', 'Unknown schema');
requireTrue(Array.isArray(data.cases), 'Cases must be an array');
requireTrue(data.prime_certificates && typeof data.prime_certificates === 'object'
  && !Array.isArray(data.prime_certificates), 'Prime certificates must be an object');

function naturalNumber(value, context) {
  requireTrue(Number.isSafeInteger(value) && value >= 0, `${context}: invalid natural number`);
  return value;
}
function integer(value, context) {
  if (typeof value === 'number') {
    naturalNumber(value, context);
    return BigInt(value);
  }
  requireTrue(typeof value === 'string' && /^(0|[1-9][0-9]*)$/.test(value),
    `${context}: invalid decimal integer`);
  return BigInt(value);
}
function exactKeys(object, keys, context) {
  requireTrue(object && typeof object === 'object' && !Array.isArray(object),
    `${context}: object required`);
  const actual = Object.keys(object).sort();
  const wanted = [...keys].sort();
  requireTrue(JSON.stringify(actual) === JSON.stringify(wanted),
    `${context}: unexpected fields ${JSON.stringify(actual)}`);
}
function gcd(a, b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}
function powerMod(base, exponent, modulus) {
  requireTrue(exponent >= 0n && modulus > 1n, 'Invalid modular-power parameters');
  base = ((base % modulus) + modulus) % modulus;
  let answer = 1n;
  while (exponent !== 0n) {
    if ((exponent & 1n) !== 0n) answer = answer * base % modulus;
    exponent >>= 1n;
    if (exponent !== 0n) base = base * base % modulus;
  }
  return answer;
}

const proofState = new Map();
const methods = { trial: 0, proth: 0, pocklington: 0 };
const pocklingtonDependencies = new Map();
let pocklingtonRows = 0;
let largestTrial = 0n;

function provePrime(label) {
  requireTrue(typeof label === 'string', 'Prime labels must be decimal strings');
  const n = integer(label, 'Prime label');
  requireTrue(n >= 2n, `Prime label ${label} is below two`);
  if (proofState.get(label) === 'proved') return n;
  requireTrue(proofState.get(label) !== 'active', `Circular prime proof at ${label}`);
  const cert = data.prime_certificates[label];
  requireTrue(cert !== undefined, `Missing prime proof for ${label}`);
  proofState.set(label, 'active');
  const dependencies = [];

  if (cert.method === 'trial') {
    exactKeys(cert, ['method'], `Trial proof ${label}`);
    if (n !== 2n) {
      requireTrue(n % 2n === 1n, `Even composite in trial proof ${label}`);
      for (let d = 3n; d * d <= n; d += 2n) {
        requireTrue(n % d !== 0n, `Trial divisor ${d} of ${label}`);
      }
    }
    if (n > largestTrial) largestTrial = n;
    methods.trial++;
  } else if (cert.method === 'proth') {
    exactKeys(cert, ['method', 'k', 'v', 'witness'], `Proth proof ${label}`);
    const k = integer(cert.k, `Proth k for ${label}`);
    const v = naturalNumber(cert.v, `Proth v for ${label}`);
    requireTrue(v >= 1, `Zero Proth exponent for ${label}`);
    const F = 1n << BigInt(v);
    const witness = integer(cert.witness, `Proth witness for ${label}`);
    requireTrue(k > 0n && (k & 1n) === 1n && k < F,
      `Proth size/parity hypotheses fail for ${label}`);
    requireTrue(n === k * F + 1n && F * F > n, `Proth form fails for ${label}`);
    requireTrue(powerMod(witness, (n - 1n) / 2n, n) === n - 1n,
      `Proth modular witness fails for ${label}`);
    // The congruence forces the full 2^v into the order modulo every prime
    // divisor of n. All such divisors exceed sqrt(n), proving primality.
    methods.proth++;
  } else if (cert.method === 'pocklington') {
    exactKeys(cert, ['method', 'rows'], `Pocklington proof ${label}`);
    requireTrue(n > 2n && n % 2n === 1n, `Invalid Pocklington candidate ${label}`);
    requireTrue(Array.isArray(cert.rows) && cert.rows.length > 0,
      `Empty Pocklington proof ${label}`);
    let F = 1n;
    const distinctFactors = new Set();
    for (const row of cert.rows) {
      requireTrue(Array.isArray(row) && row.length === 3,
        `Invalid Pocklington row for ${label}`);
      const [qLabel, eValue, aValue] = row;
      requireTrue(typeof qLabel === 'string' && !distinctFactors.has(qLabel),
        `Repeated/invalid Pocklington factor for ${label}`);
      distinctFactors.add(qLabel);
      const q = provePrime(qLabel);
      const e = naturalNumber(eValue, `Pocklington exponent for ${label}`);
      requireTrue(e >= 1, `Zero Pocklington exponent for ${label}`);
      const witness = integer(aValue, `Pocklington witness for ${label}`);
      requireTrue((n - 1n) % q === 0n, `Pocklington factor does not divide n-1: ${label}`);
      requireTrue(powerMod(witness, n - 1n, n) === 1n,
        `Pocklington Fermat condition fails for ${label}`);
      requireTrue(gcd(powerMod(witness, (n - 1n) / q, n) - 1n, n) === 1n,
        `Pocklington gcd condition fails for ${label}`);
      F *= q ** BigInt(e);
      dependencies.push(qLabel);
      pocklingtonRows++;
    }
    requireTrue((n - 1n) % F === 0n, `Known factor product does not divide n-1: ${label}`);
    requireTrue(F * F > n, `Known factor product is not above sqrt(n): ${label}`);
    // For every prime ell dividing n, the order witnesses imply F | ell-1.
    // Hence no prime divisor ell <= sqrt(n) can exist.
    methods.pocklington++;
  } else {
    throw new Error(`Unknown prime-proof method for ${label}: ${cert.method}`);
  }
  pocklingtonDependencies.set(label, dependencies);
  proofState.set(label, 'proved');
  return n;
}

function ordinaryPrime(label, context) {
  const p = provePrime(label);
  requireTrue(p !== 2n && p !== 5n, `${context}: distinguished prime used as ordinary`);
  return p;
}

const directlyUsedPrimeLabels = new Set();
const levels = [];
const seenLevels = new Set();
const terminals = { square: 0, collision: 0 };
let rootCount = 0;
let edgeCount = 0;
const perCase = [];

for (const entry of data.cases) {
  exactKeys(entry, ['r', 'roots', 'edges', 'terminal'], 'Case');
  const r = naturalNumber(entry.r, 'Fermat level');
  requireTrue(!seenLevels.has(r), `Repeated excluded level ${r}`);
  seenLevels.add(r);
  levels.push(r);
  requireTrue(Array.isArray(entry.roots) && entry.roots.length > 0, `No roots at level ${r}`);
  requireTrue(Array.isArray(entry.edges), `Invalid edges at level ${r}`);
  const forced = new Set();
  const roots = new Set();

  for (const root of entry.roots) {
    exactKeys(root, ['p', 'k', 'v'], `Root at level ${r}`);
    const p = ordinaryPrime(root.p, `Root at level ${r}`);
    requireTrue(!roots.has(root.p), `Duplicate root at level ${r}`);
    roots.add(root.p);
    const k = integer(root.k, `Root coefficient at level ${r}`);
    const v = naturalNumber(root.v, `Root exponent at level ${r}`);
    requireTrue(k > 0n && (k & 1n) === 1n && v >= 1,
      `Invalid root factor representation at level ${r}`);
    requireTrue(p === k * (1n << BigInt(v)) + 1n, `Wrong root value at level ${r}`);
    // The exponent 2^r is represented in BigInt and exponentiated modularly;
    // the Fermat integer 2^(2^r)+1 itself is never materialized.
    requireTrue(powerMod(2n, 1n << BigInt(r), p) === p - 1n,
      `Root does not divide the Fermat number at level ${r}`);
    forced.add(root.p);
    directlyUsedPrimeLabels.add(root.p);
    rootCount++;
  }

  for (const edge of entry.edges) {
    requireTrue(Array.isArray(edge) && edge.length === 2, `Invalid edge at level ${r}`);
    const [parentLabel, childLabel] = edge;
    requireTrue(forced.has(parentLabel), `Unforced parent ${parentLabel} at level ${r}`);
    const parent = ordinaryPrime(parentLabel, `Edge parent at level ${r}`);
    const child = ordinaryPrime(childLabel, `Edge child at level ${r}`);
    requireTrue(child < parent && (parent + 1n) % child === 0n,
      `Invalid successor divisibility at level ${r}`);
    forced.add(childLabel);
    directlyUsedPrimeLabels.add(parentLabel);
    directlyUsedPrimeLabels.add(childLabel);
    edgeCount++;
  }

  const term = entry.terminal;
  requireTrue(term && typeof term === 'object', `Missing terminal at level ${r}`);
  requireTrue(forced.has(term.parent), `Terminal parent is not forced at level ${r}`);
  const parent = ordinaryPrime(term.parent, `Terminal parent at level ${r}`);
  const q = ordinaryPrime(term.q, `Terminal repeated prime at level ${r}`);
  directlyUsedPrimeLabels.add(term.parent);
  directlyUsedPrimeLabels.add(term.q);

  if (term.type === 'square') {
    exactKeys(term, ['type', 'parent', 'q'], `Square terminal at level ${r}`);
    requireTrue((parent + 1n) % (q * q) === 0n,
      `Missing square divisibility at level ${r}`);
    terminals.square++;
  } else if (term.type === 'collision') {
    exactKeys(term, ['type', 'parent', 'q', 'previous'], `Collision terminal at level ${r}`);
    requireTrue(Array.isArray(term.previous) && term.previous.length === 2
      && term.previous[0] === 'row', `Unsupported previous supplier at level ${r}`);
    const previousLabel = term.previous[1];
    requireTrue(forced.has(previousLabel), `Previous supplier is not forced at level ${r}`);
    const previous = ordinaryPrime(previousLabel, `Previous supplier at level ${r}`);
    requireTrue(previous !== parent, `A row was counted twice at level ${r}`);
    requireTrue((parent + 1n) % q === 0n && (previous + 1n) % q === 0n,
      `Two-row collision divisibility fails at level ${r}`);
    directlyUsedPrimeLabels.add(previousLabel);
    terminals.collision++;
  } else {
    throw new Error(`Unknown terminal type at level ${r}`);
  }
  perCase.push({ level: r, roots: roots.size, edges: entry.edges.length,
    terminal: term.type, repeated_ordinary_prime: term.q,
    forced_prime_labels: forced.size, valid: true });
}

requireTrue(levels.every((x, i) => i === 0 || levels[i - 1] < x), 'Levels not strictly increasing');

// Verify every supplied certificate, then check that none is an unused extra.
for (const p of Object.keys(data.prime_certificates)) provePrime(p);
const needed = new Set();
function includeDependencies(p) {
  if (needed.has(p)) return;
  needed.add(p);
  for (const q of pocklingtonDependencies.get(p) ?? []) includeDependencies(q);
}
for (const p of directlyUsedPrimeLabels) includeDependencies(p);
const unused = Object.keys(data.prime_certificates).filter(p => !needed.has(p));
requireTrue(unused.length === 0, `Unused prime certificates: ${unused.join(',')}`);

const result = {
  status: 'passed',
  verifier: 'Independent Node.js BigInt implementation; did not read or import verify.py',
  input_sha256: sha256(inputBytes),
  verifier_sha256: sha256(fs.readFileSync(fileURLToPath(import.meta.url))),
  checked_cases: data.cases.length,
  excluded_dyadic_levels: levels,
  checked_prime_certificates: proofState.size,
  prime_methods: methods,
  pocklington_rows: pocklingtonRows,
  largest_trial_prime: largestTrial.toString(),
  verified_fermat_roots: rootCount,
  verified_ordinary_edges: edgeCount,
  terminal_obstructions: terminals,
  direct_prime_labels: directlyUsedPrimeLabels.size,
  prime_dependency_closure: needed.size,
  unused_prime_certificates: unused,
  claim_scope: 'Each listed v2(a) is impossible for every positive exact E, independently of e; no upper bound on a and no proof of H2.',
  formal_verification: false,
  cases: perCase
};
fs.writeFileSync(outputPath, JSON.stringify(result, null, 2) + '\n');
console.log(JSON.stringify({ status: result.status, checked_cases: result.checked_cases,
  checked_prime_certificates: result.checked_prime_certificates, prime_methods: methods,
  verified_fermat_roots: rootCount, verified_ordinary_edges: edgeCount,
  terminal_obstructions: terminals, unused_prime_certificates: unused,
  input_sha256: result.input_sha256, output: outputPath }, null, 2));
