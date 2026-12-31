import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { closeSync, openSync, readdirSync, readFileSync, unlinkSync } from 'node:fs';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { inflateSync } from 'node:zlib';

process.chdir(fileURLToPath(new URL('..', import.meta.url)));
const version = '2.0.0';
const editions = ['main', 'tlms-submission'];
const source = name => readFileSync('paper/' + name + '.tex');
for (const path of readdirSync('.', { recursive: true })) {
  if (/\.(tex|md|cff)$/i.test(path) || ['LICENSE', '.zenodo.json'].includes(path)) {
    assert(!readFileSync(path).some(b => b > 127), path + ' contains non-ASCII bytes');
  }
}
assert.deepEqual(source(editions[0]), source(editions[1]), 'editions differ');
const tex = source('main').toString('ascii');
for (const key of ['hypertexnames=false', 'pdfauthor={omoriray}', 'pdfsubject={Preprint v' + version + '}',
                   '\\section*{Methodology and AI Assistance Disclosure}']) {
  assert(tex.includes(key), 'missing ' + key);
}
assert.deepEqual(tex.match(/\\author\b[^\r\n]*/g), ['\\author{omoriray}']);
assert(!/\.github[\\/]|scripts[\\/]|verify_certificates|check\.mjs/i.test(tex),
       'internal path in manuscript');
const references = [...tex.matchAll(/\\bibitem\{([^}]+)\}/g)].map(match => match[1]);
const cited = [...tex.matchAll(/\\cite(?:\[[^\]]*\])?\{([^}]+)\}/g)].flatMap(match => match[1].split(','));
assert.deepEqual(references.sort(), [...new Set(cited)].sort(), 'bibliography mismatch');
assert(references.includes('KW') && references.includes('CL') && references.includes('HP'));
console.log('ASCII and edition sync PASS, ' + references.length + ' references');

const metadata = JSON.parse(readFileSync('.zenodo.json', 'utf8'));
const cff = readFileSync('CITATION.cff', 'utf8');
assert.equal(metadata.title, tex.match(/pdftitle=\{([^}]+)\}/)?.[1]);
assert.deepEqual(metadata.creators, [{name: 'omoriray'}]);
assert.equal(metadata.version, version);
assert(readFileSync('README.md', 'ascii').includes('release v' + version + '.'));
assert.deepEqual([...cff.matchAll(/^\s*version: "([^"]+)"/gm)].map(m => m[1]), [version, version]);
assert.equal(metadata.license, 'mit');
assert.equal(metadata.publication_type, 'preprint');
for (const field of ['title: "' + metadata.title + '"',
                     'family-names: "omoriray"', 'license: MIT']) {
  assert(cff.includes(field), 'missing citation field ' + field);
}
assert.match(readFileSync('LICENSE', 'ascii'), /^MIT License\r?\n\r?\nCopyright \(c\) 2026 omoriray/);
console.log('Release metadata consistency PASS');

function run(command, args) {
  const capture = resolve('paper', command + '-' + process.pid + '.tmp');
  const fd = openSync(capture, 'wx');
  let result;
  try {
    result = spawnSync(command, args, {
      stdio: ['ignore', fd, fd], windowsHide: true,
      env: { ...process.env, FONTCONFIG_FILE: resolve('.github/fonts.conf') }
    });
  } finally {
    closeSync(fd);
  }
  const output = readFileSync(capture, 'utf8');
  unlinkSync(capture);
  if (result.error) throw result.error;
  assert.equal(result.status, 0, command + ' failed\n' + output);
  return output;
}

// xdvipdfmx stores page dictionaries in compressed PDF object streams.
function pageCount(path) {
  const bytes = readFileSync(path);
  const pdf = bytes.toString('latin1');
  assert(pdf.startsWith('%PDF-') && pdf.trimEnd().endsWith('%%EOF'), path);
  let dictionaries = pdf;
  const objects = /<<\/Type\s*\/ObjStm\b[^>]*\/FlateDecode\/Length\s+(\d+)>>\r?\nstream\r?\n/g;
  for (const match of pdf.matchAll(objects)) {
    const start = match.index + match[0].length;
    dictionaries += '\n' + inflateSync(bytes.subarray(start, start + Number(match[1])))
      .toString('latin1');
  }
  return [...dictionaries.matchAll(/\/Type\s*\/Page\b/g)].length;
}

const counts = editions.map(name => {
  const path = 'paper/' + name;
  const chatter = run('tectonic', ['--only-cached', '--keep-logs', path + '.tex']);
  const log = readFileSync(path + '.log', 'utf8');
  const diagnostics = (chatter + '\n' + log).split(/\r?\n/).filter(line =>
    /^!|\b(?:warning|error)\s*:|Overfull|Underfull|Missing character:|undefined references|multiply defined/i.test(line));
  assert.deepEqual(diagnostics, [], name + '\n' + diagnostics.join('\n'));
  const count = pageCount(path + '.pdf');
  assert.equal(count, Number(log.match(/Output written on .+\.xdv \((\d+) pages?,/)?.[1]), path);
  assert(count >= 18 && count <= 28, path + ' unexpected page count');
  console.log(name + ' PASS, ' + count + ' pages, clean log');
  return count;
});
assert.equal(counts[0], counts[1], 'page count mismatch');
const checks = run('python', ['scripts/verify_certificates.py']);
assert.match(checks, /^PASS\r?$/m);
const tabulated = [...tex.matchAll(/&\s*(\d+)\s*&\s*(\d+)\\\\/g)];
const measured = [...checks.matchAll(/: (\d+) subsets, (\d+) extremal/g)];
assert.equal(tabulated.length, 10);
assert.equal(measured.length, tabulated.length + 1);
const pairs = rows => rows.map(row => row.slice(1).map(Number));
assert.deepEqual(pairs(measured.slice(0, -1)), pairs(tabulated), 'enumeration table mismatch');
const [totals] = pairs(measured.slice(-1));
assert(tex.includes('$' + totals[0] + '$ nonempty sets and $' + totals[1] + '$ maximizers'));
const prose = tex.replace(/\s+/g, ' ');
const quadric = checks.match(/ternary quadric: (\d+) points, Smith (\([\d, ]+\)), RM (\([\d, ]+\))/);
assert(quadric && prose.includes('$' + quadric[1] + '$ rows'));
for (const list of quadric.slice(2)) assert(prose.includes('$' + list.replaceAll(' ', '') + '$'));
const spaces = [...checks.split('compression:')[0].matchAll(/: (\d+) fixed maxima(?:, (\d+) second values)?/g)];
assert.equal(spaces.length, 6);
const sum = i => spaces.reduce((n, row) => n + Number(row[i] || 0), 0);
assert(prose.includes('$' + sum(1) + '$ maxima indexed'));
assert(prose.includes('$' + sum(2) + '$ second values'));
const branch = checks.match(/closed branch: (\d+) sizes through dimension (\d+)/);
assert(branch && prose.includes('$m=' + branch[2] + '$ gives another $' + branch[1] + '$ comparisons'));
const odd = [...checks.matchAll(/^odd F(\d+)\^(\d+) k=(\d+): value (\d+), (\d+) sets \((\d+) swaps, (\d+) exceptional\)$/gm)];
assert.equal(odd.length, 3);
const cases = odd.map(row => '(' + row.slice(1, 4).join(',') + ')').join(',');
const column = i => '$' + odd.map(row => row[i]).join(',') + '$';
assert(prose.includes('$(p,m,k)=' + cases + '$ the second values are ' + column(4) +
                      ' with respective counts ' + column(5)));
assert(prose.includes('$' + odd[2][6] + '$ replacements and $' + odd[2][7] +
                      '$ unions of parallel lines'));
const mixed = pairs([...checks.matchAll(/Hadamard .*: (\d+) nonempty sets, (\d+) cosets/g)]);
assert.equal(mixed.length, 2);
const pairText = i => '$' + mixed[0][i] + '$ and $' + mixed[1][i] + '$';
assert(prose.includes(pairText(0) + ' nonempty sets') && prose.includes(pairText(1) + ' cosets'));
assert.match(checks, /carry pairing: 11 primes through 31, all 1/);
assert.match(checks, /negative tests: 34\/34 rejected/);
process.stdout.write(checks);
console.log('Manuscript enumeration table PASS');
console.log('Publication checks PASS');
