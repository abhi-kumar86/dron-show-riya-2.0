// Drone show: everything runs locally on one canvas.
(() => {
const $ = id => document.getElementById(id), cv = $('c'), g = cv.getContext('2d');
const {min, max, round, sin, cos, sqrt, abs, PI, hypot, floor} = Math, TAU = PI * 2;
const clamp = (v, a = 0, b = 1) => max(a, min(b, v)), rnd = (a = 1, b) => b === undefined ? Math.random() * a : a + Math.random() * (b - a);
const ease = x => { x = clamp(x); return x * x * x * (x * (x * 6 - 15) + 10); };
const lum = (r, gr, b) => (.299 * r + .587 * gr + .114 * b) / 255;
const pct = (arr, p) => { if (!arr.length) return 0; const s = Float32Array.from(arr).sort(); return s[floor(p * (s.length - 1))]; };
const canvas = (w, h) => { const c = document.createElement('canvas'); c.width = w; c.height = h; return c; };
const store = { get: k => { try { return localStorage.getItem(k); } catch (e) { return null; } }, set: (k, v) => { try { localStorage.setItem(k, v); } catch (e) {} } };
const q = new URLSearchParams(location.search);
const REF = window.REF; // ready-made look taken from the reference picture
let name = q.get('name') ?? store.get('droneName') ?? REF?.name ?? '', cityImg = null;
let W, H, dpr, horizon, skyline, img = null, info = null, drones = [], skinTone = [200, 150, 130], L = null;

/* ---------- reading the photo ---------- */
// Largest connected blobs of a 0/1 mask.
function blobs(m, w, h) {
  const seen = new Uint8Array(w * h), out = [];
  for (let s = 0; s < w * h; s++) {
    if (!m[s] || seen[s]) continue;
    const px = [s]; seen[s] = 1;
    for (let k = 0; k < px.length; k++) {
      const i = px[k], x = i % w;
      for (const j of [x > 0 ? i - 1 : -1, x < w - 1 ? i + 1 : -1, i - w, i + w])
        if (j >= 0 && j < w * h && m[j] && !seen[j]) { seen[j] = 1; px.push(j); }
    }
    out.push(px);
  }
  return out;
}
// Background removal: learn colours at the top and sides, then flood in from the borders.
function segment(d, w, h, oval) {
  const smp = [], n = w * h;
  for (let y = 0; y < h * .62; y++) for (let x = 0; x < w; x++)
    if ((y < 3 && abs(x - w / 2) > w * .22) || x < 3 || x >= w - 3) { const i = (y * w + x) * 4; if (d[i + 3] >= 128) smp.push([d[i], d[i + 1], d[i + 2]]); } // top middle skipped: a head often touches it
  const dist = (p, c) => hypot(p[0] - c[0], p[1] - c[1], p[2] - c[2]);
  const near = (p, cs) => { let b = 0, bd = 1e9; cs.forEach((c, k) => { const v = dist(p, c); if (v < bd) { bd = v; b = k; } }); return [b, bd]; };
  let cs = [], count = [];
  if (smp.length) {
    cs = [0, 1, 2, 3].map(k => smp[floor((k + .5) / 4 * smp.length)].slice());
    for (let it = 0; it < 10; it++) {
      const sum = cs.map(() => [0, 0, 0]); count = [0, 0, 0, 0];
      for (const p of smp) { const k = near(p, cs)[0]; count[k]++; for (let c = 0; c < 3; c++) sum[k][c] += p[c]; }
      cs = cs.map((c, k) => count[k] ? sum[k].map(v => v / count[k]) : c);
    }
    cs = cs.filter((c, k) => count[k] >= smp.length * .1);
  }
  const tol = clamp(pct(smp.map(p => near(p, cs)[1]), .85) * 1.6 + 16, 24, 72);
  const bg = new Uint8Array(n), stack = [];
  const visit = i => {
    if (bg[i]) return;
    const x = i % w, y = floor(i / w), j = i * 4;
    if (d[j + 3] >= 128 && (((x - oval.x) / oval.rx) ** 2 + ((y - oval.y) / oval.ry) ** 2 < 1 || near([d[j], d[j + 1], d[j + 2]], cs)[1] >= tol)) return;
    bg[i] = 1; stack.push(i);
  };
  for (let x = 0; x < w; x++) { visit(x); visit(n - w + x); }
  for (let y = 0; y < h; y++) { visit(y * w); visit(y * w + w - 1); }
  while (stack.length) { const i = stack.pop(), x = i % w; if (x) visit(i - 1); if (x < w - 1) visit(i + 1); if (i >= w) visit(i - w); if (i < n - w) visit(i + w); }
  const fg = bg.map((v, i) => v || d[i * 4 + 3] < 128 ? 0 : 1);
  const mask = new Uint8Array(n), best = blobs(fg, w, h).sort((a, b) => b.length - a.length)[0] || [];
  for (const i of best) mask[i] = 1;
  return { mask, ok: best.length > n * .05 && best.length < n * .92 };
}
// Skin-colour blobs; the best one gives the face oval.
function findFace(d, w, h, mask) {
  const n = w * h, skin = new Uint8Array(n), br = [];
  let chroma = 0, count = 0, top = h, bottom = 0;
  for (let i = 0; i < n; i++) {
    const r = d[i * 4], gr = d[i * 4 + 1], b = d[i * 4 + 2];
    chroma += max(r, gr, b) - min(r, gr, b);
    if (!mask[i]) continue;
    top = min(top, floor(i / w)); bottom = max(bottom, floor(i / w));
    const Y = lum(r, gr, b) * 255, cb = 128 - .1687 * r - .3313 * gr + .5 * b, cr = 128 + .5 * r - .4187 * gr - .0813 * b;
    if (Y > 30 && cr > 136 && cr < 178 && cb > 80 && cb < 132 && r > b) { skin[i] = 1; br.push(Y / 255); }
  }
  if (chroma / n < 16) { // black and white photo
    const up = [], limit = top + (bottom - top) * .7;
    for (let i = 0; i < n; i++) if (mask[i] && i / w < limit) up.push(lum(d[i * 4], d[i * 4 + 1], d[i * 4 + 2]));
    const th = pct(up, .62);
    for (let i = 0; i < n; i++) skin[i] = mask[i] && i / w < limit && lum(d[i * 4], d[i * 4 + 1], d[i * 4 + 2]) > th ? 1 : 0;
  } else {
    const th = pct(br, .9) * .55;
    for (let i = 0; i < n; i++) if (skin[i] && lum(d[i * 4], d[i * 4 + 1], d[i * 4 + 2]) <= th) skin[i] = 0;
  }
  let best = null, score = 0;
  for (const px of blobs(skin, w, h)) {
    if (px.length < max(30, n * .0004)) continue;
    let x0 = w, x1 = 0, y0 = h, y1 = 0, sx = 0, sy = 0;
    for (const i of px) { const x = i % w, y = floor(i / w); x0 = min(x0, x); x1 = max(x1, x); y0 = min(y0, y); y1 = max(y1, y); sx += x; sy += y; }
    const bw = x1 - x0 + 1, bh = y1 - y0 + 1, asp = bh / bw, fill = px.length / (bw * bh);
    const s = sqrt(px.length) * (asp >= .7 && asp <= 3 ? 1 : .35) * (fill > .4 ? 1 : fill > .25 ? .6 : .3)
      * (!x0 || !y0 || x1 === w - 1 || y1 === h - 1 ? .12 : 1) * (px.length > n * .25 ? .1 : 1)
      * max(.2, 1 - hypot(sx / px.length / w - .5, (sy / px.length / h - .42) * .6))
      * max(.2, 1 - (sy / px.length - top) / max(1, bottom - top));
    if (s > score) { score = s; best = { px, y0, bh }; }
  }
  if (!best) return { x: w * .5, y: h * .4, rx: w * .14, ry: h * .22, w: w * .26, h: h * .41 };
  const rows = new Map(), lim = best.y0 + best.bh * .45;
  for (const i of best.px) { const y = floor(i / w), x = i % w; if (y > lim) continue; const r = rows.get(y) || [x, x, 0, 0]; r[0] = min(r[0], x); r[1] = max(r[1], x); r[2] += x; r[3]++; rows.set(y, r); }
  const list = [...rows.values()], fw = pct(list.map(r => r[1] - r[0] + 1), .7), fh = fw * 1.32;
  const cx = list.reduce((a, r) => a + r[2], 0) / list.reduce((a, r) => a + r[3], 0);
  return { x: cx, y: best.y0 - fw * .08 + fh / 2, rx: fw / 2 * 1.06, ry: fh / 2 * 1.06, w: fw, h: fh };
}
const inOval = (f, x, y, k = 1) => ((x - f.x) / (f.rx * k)) ** 2 + ((y - f.y) / (f.ry * k)) ** 2 < 1;
function analyze(im, crop, again) {
  const [sx, sy, sw, sh] = crop || [0, 0, im.naturalWidth, im.naturalHeight];
  const w = 360, h = max(1, round(360 * sh / sw)), c = canvas(w, h).getContext('2d', { willReadFrequently: true });
  c.drawImage(im, sx, sy, sw, sh, 0, 0, w, h);
  const d = c.getImageData(0, 0, w, h).data;
  let seg = segment(d, w, h, { x: w * .5, y: h * .42, rx: w * .13, ry: h * .18 });
  let face = findFace(d, w, h, seg.mask);
  seg = segment(d, w, h, { x: face.x, y: face.y, rx: face.rx * 1.2, ry: face.ry * 1.2 });
  if (seg.ok) face = findFace(d, w, h, seg.mask);
  // only the face left (hair or clothes matched the background) also counts as "can't separate"
  const soft = !seg.ok || seg.mask.reduce((a, v) => a + v, 0) < 3.2 * PI * face.rx * face.ry;
  if (soft) {
    if (!seg.ok) face = findFace(d, w, h, new Uint8Array(w * h).fill(1));
    for (let i = 0; i < w * h; i++) { const x = i % w, y = floor(i / w); seg.mask[i] = inOval(face, x, y, 1.45) || ((x - face.x) / (face.w * 1.7)) ** 2 + ((y - face.y - face.h * 1.55) / face.h) ** 2 < 1 ? 1 : 0; }
  }
  if (!again && face.h < h * .24 && face.w < w * .26) { // small person: crop closer and redo once
    const k = sw / w, x = max(0, sx + (face.x - face.w * 1.8) * k), y = max(0, sy + (face.y - face.h * 1.25) * k);
    return analyze(im, [x, y, min(face.w * 3.6 * k, sx + sw - x), min(face.h * 3.3 * k, sy + sh - y)], true);
  }
  // exposure: stretch, then gamma so the face sits at 0.66
  const mask = seg.mask, all = [], fl = [], lu = new Float32Array(w * h);
  for (let i = 0; i < w * h; i++) { lu[i] = lum(d[i * 4], d[i * 4 + 1], d[i * 4 + 2]); if (mask[i]) all.push(lu[i]); }
  const lo = pct(all, .02), span = max(.05, pct(all, .985) - lo);
  for (let i = 0; i < w * h; i++) if (mask[i] && inOval(face, i % w, floor(i / w))) fl.push(clamp((lu[i] - lo) / span));
  const gam = clamp(Math.log(.66) / Math.log(clamp(pct(fl, .6), .03, .97)), .3, 3);
  for (let i = 0; i < w * h; i++) {
    const nl = Math.pow(clamp((lu[i] - lo) / span), gam), k = nl / max(lu[i], .004);
    for (let j = 0; j < 3; j++) d[i * 4 + j] = min(255, d[i * 4 + j] * k);
    lu[i] = lum(d[i * 4], d[i * 4 + 1], d[i * 4 + 2]);
  }
  const avg = [0, 0, 0]; let m = 0, fL = 0;
  for (let i = 0; i < w * h; i++) if (inOval(face, i % w, floor(i / w), .5)) { m++; fL += lu[i]; for (let j = 0; j < 3; j++) avg[j] += d[i * 4 + j]; }
  for (let j = 0; j < 3; j++) avg[j] /= m || 1;
  fL /= m || 1;
  const skin = new Uint8Array(w * h), bust = new Uint8Array(w * h);
  for (let i = 0; i < w * h; i++) {
    const x = i % w, y = floor(i / w);
    skin[i] = hypot(d[i * 4] - avg[0], d[i * 4 + 1] - avg[1], d[i * 4 + 2] - avg[2]) < 62 && lu[i] > .6 * fL ? 1 : 0;
    bust[i] = mask[i] && y < h * .985 - h * .06 * ((x - face.x) / (w / 2)) ** 2 ? 1 : 0;
  }
  return { soft, w, h, d, lu, mask, bust, skin, face, avg, fL: max(.3, fL) };
}

/* ---------- placing the drones ---------- */
function layout() {
  const I = info, tH = name ? min(H * .095, W * .13) : 0, gap = name ? H * .02 : 0;
  const room = horizon - H * (W > H ? .14 : .11), s = min(W * .9 / I.w, (room - tH - gap) / I.h);
  const pw = I.w * s, ph = I.h * s, spare = room - ph - gap - tH;
  const top = max(H * .025, W > H ? spare - H * .04 : spare * .45);
  return { s, pw, ph, top, left: (W - pw) / 2, tH, gap, cx: W / 2, cy: top + (ph + gap + tH) * .47, R: .4 * min(pw, ph + gap + tH) };
}
// Reference mode: a drone on every point of a hex grid, coloured from the picture itself.
function buildRef() {
  L = layout();
  const {w, h, d} = info, s = L.s, sp = max(4.5, 8.5 * s);
  L.sp = sp;
  for (let row = 0, y = 0; y < h * s; y += sp * .866, row++) for (let x = row % 2 * sp / 2; x < w * s; x += sp) {
    const px = floor(x / s), py = floor(y / s), i = (py * w + px) * 4;
    if (d[i + 3] < 110) continue;
    const c = [d[i], d[i + 1], d[i + 2]], k = 255 / max(...c, 1), lift = 1 + (k - 1) * .75;
    drones.push({ x: L.left + x, y: L.top + y, px, py, col: c.map(v => min(255, v * lift + 18)), a: d[i + 3] / 255, r: max(1, sp * .17) });
  }
  addName(); prepare();
}
function build() {
  drones = [];
  if (!info) return;
  if (info.ref) return buildRef();
  const I = info, {w, h, d, lu, face: F} = I; L = layout();
  const {s, left, top} = L;
  let area = 0;
  for (let i = 0; i < w * h; i++) if (I.bust[i] && (I.skin[i] || inOval(F, i % w, floor(i / w)))) area++;
  const sp = max(5, sqrt(area * s * s / (2400 * .62 * clamp(L.pw / 900, .6, 1)))), rad = max(1, round(sp / s * .4));
  L.sp = sp;
  const hash = new Map();
  const free = (x, y, m) => {
    const a = floor(x / sp), b = floor(y / sp);
    for (let i = a - 1; i <= a + 1; i++) for (let j = b - 1; j <= b + 1; j++)
      for (const p of hash.get(i + ',' + j) || []) if (hypot(p[0] - x, p[1] - y) < m) return false;
    return true;
  };
  const take = (x, y) => { const k = floor(x / sp) + ',' + floor(y / sp); if (!hash.has(k)) hash.set(k, []); hash.get(k).push([x, y]); };
  const patch = (px, py) => {
    let r = 0, gr = 0, b = 0, n = 0, dark = 0, sk = 0, white = 0, dim = 0;
    for (let y = max(0, py - rad); y <= min(h - 1, py + rad); y++) for (let x = max(0, px - rad); x <= min(w - 1, px + rad); x++) {
      const i = y * w + x; if (!I.mask[i]) continue;
      const R = d[i * 4], G = d[i * 4 + 1], B = d[i * 4 + 2];
      r += R; gr += G; b += B; n++; sk += I.skin[i];
      if (lu[i] < I.fL * .38) dark++;
      if (lu[i] < I.fL * .6) dim++;
      if (lu[i] > I.fL * .9 && max(R, G, B) - min(R, G, B) < max(R, G, B) * .25) white++;
    }
    n = n || 1;
    return { r: r / n, g: gr / n, b: b / n, dark: dark / n, sk: sk / n, dim, white, l: lum(r / n, gr / n, b / n) };
  };
  const tint = c => {
    let a = [c.r * 1.35 + 30, c.g * 1.35 + 20, c.b * 1.35 + 25];
    const m = (a[0] + a[1] + a[2]) / 3; a = a.map(v => max(0, m + (v - m) * 1.45));
    const k = 255 / max(...a, 1); return a.map(v => v * k);
  };
  const add = (x, y, col, o = {}) => {
    const px = x / s, py = y / s;
    drones.push({ x: left + x, y: top + y, col, px, py, a: .12 + .88 * (v => v * v * (3 - 2 * v))(clamp((h * .985 - py) / (h * .2))), ...o });
  };
  const eyeBox = (x, y) => abs(x - F.x) < F.w * .4 && y > F.y - F.h / 2 + F.h * .12 && y < F.y;
  const paint = (x, y, p, line) => {
    const px = x / s, py = y / s, isFace = inOval(F, px, py);
    const col = line ? tint(p).map(v => v * .62 + 255 * .3) : tint(p).map(v => v * min(1, .5 + .7 * Math.pow(p.l, .9)));
    add(x, y, col, { face: isFace, sway: line && !isFace && p.l < I.fL * .8, eye: isFace && eyeBox(px, py) && p.dim > 0 && p.white > 0 });
  };
  // 1) silhouette
  for (let y = 2; !I.soft && y < h - 2; y++) for (let x = 2; x < w - 2; x++) {
    const i = y * w + x;
    if (!I.bust[i] || (I.mask[i - 1] && I.mask[i + 1] && I.mask[i - w] && I.mask[i + w]) || !free(x * s, y * s, .92 * sp)) continue;
    let nx = 0, ny = 0;
    for (let dy = -3; dy <= 3; dy++) for (let dx = -3; dx <= 3; dx++) if (I.mask[(y + dy) * w + x + dx]) { nx += dx; ny += dy; }
    const k = 2.2 * rad / (hypot(nx, ny) || 1);
    take(x * s, y * s); paint(x * s, y * s, patch(clamp(round(x + nx * k), 0, w - 1), clamp(round(y + ny * k), 0, h - 1)), !inOval(F, x, y) && !I.skin[i]);
  }
  // 2) skin fill on a hex grid, leaving gaps that draw the features
  const sum = new Float64Array((w + 1) * (h + 1));
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) sum[(y + 1) * (w + 1) + x + 1] = lu[y * w + x] + sum[y * (w + 1) + x + 1] + sum[(y + 1) * (w + 1) + x] - sum[y * (w + 1) + x];
  const local = (x, y) => { const a = max(0, x - 8), b = max(0, y - 8), c = min(w, x + 9), e = min(h, y + 9); return (sum[e * (w + 1) + c] - sum[b * (w + 1) + c] - sum[e * (w + 1) + a] + sum[b * (w + 1) + a]) / ((c - a) * (e - b)); };
  for (let row = 0, y = 0; y < h * s; y += sp * .866, row++) for (let x = row % 2 * sp / 2; x < w * s; x += sp) {
    const px = floor(x / s), py = floor(y / s), i = py * w + px;
    if (!I.bust[i] || !free(x, y, .62 * sp)) continue;
    const p = patch(px, py), isFace = inOval(F, px, py);
    if (!isFace && p.sk <= .5) continue;
    if (isFace) {
      const mx = max(p.r, p.g, p.b), c = mx - min(p.r, p.g, p.b);
      let hue = !c ? 0 : mx === p.r ? 60 * ((p.g - p.b) / c) : mx === p.g ? 60 * ((p.b - p.r) / c + 2) : 60 * ((p.r - p.g) / c + 4);
      hue = (hue + 360) % 360;
      const lips = (hue < 15 || hue > 335) && c / mx > .3 && py > F.y + F.h * .12;
      if (!lips && (p.dark > .3 || p.l < .8 * local(px, py) || p.l < I.fL * .6)) {
        take(x, y); // gap; in the eyes it hides an eyelid drone for blinking
        if (eyeBox(px, py) && py > F.y - F.h * .22 && p.dim) add(x, y, skinTone.slice(), { face: true, lid: true });
        continue;
      }
    }
    take(x, y); paint(x, y, p, false);
  }
  // 3) hair and clothes as lines
  const blur = lu.slice(), cand = [];
  for (let y = 1; y < h - 1; y++) for (let x = 1; x < w - 1; x++) { let v = 0; for (let a = -1; a < 2; a++) for (let b = -1; b < 2; b++) v += lu[(y + a) * w + x + b]; blur[y * w + x] = v / 9; }
  for (let y = 1; y < h - 1; y++) for (let x = 1; x < w - 1; x++) { const i = y * w + x; if (I.bust[i] && !I.skin[i] && !inOval(F, x, y)) cand.push([hypot(blur[i + 1] - blur[i - 1], blur[i + w] - blur[i - w]), x, y]); }
  cand.sort((a, b) => b[0] - a[0]);
  for (const [, x, y] of cand.slice(0, floor(cand.length * .38))) if (free(x * s, y * s, .98 * sp)) { take(x * s, y * s); paint(x * s, y * s, patch(x, y), true); }
  skinTone = tint({ r: I.avg[0], g: I.avg[1], b: I.avg[2] }).map(v => v * .9);
  for (const p of drones) if (p.lid) p.col = skinTone;
  addName();
  prepare();
}
const GLYPHS = {
  A: '0,6 2,0 4,6;.7,4 3.3,4', B: '0,6 0,0 3,0 4,1 4,2 3,3 0,3;3,3 4,4 4,5 3,6 0,6', C: '4,1 3,0 1,0 0,1 0,5 1,6 3,6 4,5', D: '0,0 0,6 2.5,6 4,4.5 4,1.5 2.5,0 0,0',
  E: '4,0 0,0 0,6 4,6;0,3 3,3', F: '4,0 0,0 0,6;0,3 3,3', G: '4,1 3,0 1,0 0,1 0,5 1,6 3,6 4,5 4,3.5 2.5,3.5', H: '0,0 0,6;4,0 4,6;0,3 4,3', I: '1,0 3,0;2,0 2,6;1,6 3,6', J: '4,0 4,5 3,6 1,6 0,5',
  K: '0,0 0,6;4,0 0,3.5;1.3,2.6 4,6', L: '0,0 0,6 4,6', M: '0,6 0,0 2,3 4,0 4,6', N: '0,6 0,0 4,6 4,0', O: '1,0 3,0 4,1 4,5 3,6 1,6 0,5 0,1 1,0', P: '0,6 0,0 3,0 4,1 4,2 3,3 0,3',
  S: '4,1 3,0 1,0 0,1 0,2 1,3 3,3 4,4 4,5 3,6 1,6 0,5', T: '0,0 4,0;2,0 2,6', U: '0,0 0,5 1,6 3,6 4,5 4,0', V: '0,0 2,6 4,0', W: '0,0 1,6 2,3 3,6 4,0', X: '0,0 4,6;4,0 0,6', Y: '0,0 2,3 4,0;2,3 2,6', Z: '0,0 4,0 0,6 4,6',
  1: '1,1 2,0 2,6;1,6 3,6', 2: '0,1 1,0 3,0 4,1 4,2 0,6 4,6', 3: '0,1 1,0 3,0 4,1 4,2 3,3 1.5,3;3,3 4,4 4,5 3,6 1,6 0,5', 4: '3,6 3,0 0,4 4,4', 5: '4,0 0,0 0,3 3,3 4,4 4,5 3,6 0,6',
  6: '4,.5 3,0 1,0 0,1 0,5 1,6 3,6 4,5 4,4 3,3 0,3', 7: '0,0 4,0 1.5,6', 8: '1,3 0,2 0,1 1,0 3,0 4,1 4,2 3,3 1,3 0,4 0,5 1,6 3,6 4,5 4,4 3,3', 9: '4,3 1,3 0,2 0,1 1,0 3,0 4,1 4,5 3,6 1,6',
  '-': '1,3 3,3', '!': '2,0 2,4.2;2,6 2,6', '.': '2,6 2,6', '♥': '2,6 0,3 0,1 1,0 2,1 3,0 4,1 4,3 2,6' };
GLYPHS[0] = GLYPHS.O; GLYPHS.Q = GLYPHS.O + ';2.5,4.5 4,6'; GLYPHS.R = GLYPHS.P + ';2,3 4,6';
function addName() {
  const text = [...name.toUpperCase()].slice(0, 24);
  if (!text.length) return;
  const wide = text.length * 5.6 - 1.6, u = min(L.tH / 6, W * .82 / wide), x0 = (W - wide * u) / 2, y0 = L.top + L.ph + L.gap, pts = [];
  text.forEach((ch, n) => (GLYPHS[ch] || '').split(';').filter(Boolean).forEach(stroke => {
    const v = stroke.split(' ').map(p => p.split(',').map(Number));
    for (let i = 1; i < v.length; i++) {
      const [ax, ay] = v[i - 1], [bx, by] = v[i], len = hypot(bx - ax, by - ay), k = max(1, round(len / .78));
      for (let j = 0; j <= k; j++) {
        const x = x0 + (n * 5.6 + ax + (bx - ax) * j / k) * u, y = y0 + (ay + (by - ay) * j / k) * u;
        if (!pts.some(p => hypot(p[0] - x, p[1] - y) < .7 * .78 * u)) pts.push([x, y]);
      }
    }
  }));
  const warm = REF ? [255, 232, 190] : [255, 196, 140];
  for (const [x, y] of pts) for (const o of REF ? [-.22, .22] : [0]) drones.push({ x: x + o * u, y, col: warm, a: 1, name: true, r: max(1.1, u * .23) });
}
// Launch spots, globe points, staggers and draw order.
function prepare() {
  const N = drones.length, cols = max(1, Math.ceil(N / 10));
  [...drones].sort((a, b) => a.x - b.x).forEach((p, i) => { p.lx = W * .06 + floor(i / 10) / cols * W * .88; p.ly = H * .975 + i % 10 * H * .0016; p.d = rnd(.22); });
  const sphere = Array.from({ length: N }, (_, i) => { const y = N > 1 ? i / (N - 1) * 2 - 1 : 0, r = sqrt(1 - y * y), a = i * 2.399963; return [cos(a) * r, y, sin(a) * r]; });
  const byY = [...drones].sort((a, b) => a.y - b.y), size = Math.ceil(N / max(1, round(sqrt(N) / 1.4)));
  for (let i = 0; i < N; i += size) {
    const a = byY.slice(i, i + size).sort((p, r) => p.x - r.x), b = sphere.slice(i, i + size).sort((p, r) => p[0] - r[0]);
    a.forEach((p, k) => p.gp = b[k]);
  }
  for (const p of drones) {
    const c = p.col.map(v => min(255, round(v / 8) * 8));
    p.fill = `rgb(${c})`; p.core = `rgb(${c.map(v => round(v + (255 - v) * .7))})`;
    p.r = p.r || max(1.4, L.sp * .2);
  }
  drones.sort((a, b) => a.fill < b.fill ? -1 : 1);
}

/* ---------- the 27 s show ---------- */
function pose(p, t, T, blink) {
  const F = info.face, s = L.s;
  // portrait target with breathing, hair sway and blinking
  const ox = L.left + F.x * s, oy = L.top + (F.y + F.h / 2) * s, br = 1 + .007 * sin(TAU * T / 4.8);
  let px = ox + (p.x - ox) * br, py = oy + (p.y - oy) * br - .003 * L.ph * sin(TAU * T / 4.8), pa = p.a;
  if (p.sway) {
    const out = hypot((p.px - F.x) / F.rx, (p.py - F.y) / F.ry) - 1;
    const wt = clamp((p.py - (F.y - F.h * .7)) / (info.h - F.y + F.h * .7)) * ease(out / .6);
    px += wt * (3.4 * sin(1.1 * T - p.y * .011) + sin(2.3 * T + p.y * .03)) + wt * (p.px < F.x ? -1 : 1) * 1.1 * sin(.55 * T - p.y * .0055);
    py += wt * .6 * sin(1.1 * T - p.y * .011 + 1.3);
  }
  if (p.lid) pa *= blink;
  // globe target
  const rot = TAU * (ease((t - 1.5) / 6.5) + ease((t - 19.6) / 6.5)), [X, Y, Z] = p.gp;
  const x = X * cos(rot) + Z * sin(rot), z = Z * cos(rot) - X * sin(rot), k = 1.25 / (1.6 - z * .5);
  const gx = L.cx + x * L.R * k, gy = L.cy + Y * L.R * k, ga = p.lid ? 0 : .35 + .65 * (z + 1) / 2;
  const mix = (a, b, v) => a + (b - a) * v, u = (a, b) => ease(((t - a) / (b - a) - p.d) / (1 - p.d)), on = p.lid ? 0 : .5;
  if (t < 1.2) return [p.lx, p.ly, on * ease((t - p.d * 2.5) / .5)];
  if (t < 4) { const v = u(1.2, 4); return [mix(p.lx, gx, v), mix(p.ly, gy, v), mix(on, ga, v)]; }
  if (t < 4.8) return [gx, gy, ga];
  if (t < 8.3) { const v = u(4.8, 8.3); return [mix(gx, px, v), mix(gy, py, v), mix(ga, pa, v)]; }
  if (t < 19.3) return [px, py, pa];
  if (t < 22.8) { const v = u(19.3, 22.8); return [mix(px, gx, v), mix(py, gy, v), mix(pa, ga, v)]; }
  const v = u(22.8, 26.2); return [mix(gx, p.lx, v), mix(gy, p.ly, v), mix(ga, on, v) * (1 - ease(t - 26))];
}
// The soft picture layer that appears once the drones have arrived (same breathing as the drones).
function drawRef(t, T) {
  const a = ease((t - 7.4) / 1.6) * (1 - ease((t - 18.8) / 1.2));
  if (!info.ref || a <= 0) return;
  const F = info.face, ox = L.left + F.x * L.s, oy = L.top + (F.y + F.h / 2) * L.s, br = 1 + .007 * sin(TAU * T / 4.8);
  g.globalAlpha = .9 * a;
  g.drawImage(info.img, ox + (L.left - ox) * br, oy + (L.top - oy) * br - .003 * L.ph * sin(TAU * T / 4.8), L.pw * br, L.ph * br);
  g.globalAlpha = 1;
}
function drawDrones(t, T, still) {
  if (!drones.length) return;
  drawRef(t, T);
  const m = T % 15.5; let blink = 0;
  if (!still) for (const at of [1.2, 5.1, 5.45, 9.6, 13.4]) if (m >= at && m < at + .26) blink = Math.pow(sin(PI * (m - at) / .26), .7);
  const pos = drones.map(p => pose(p, t, T, blink));
  if (info.ref) {
    g.globalCompositeOperation = 'lighter';
    drones.forEach((p, i) => { const [x, y, a] = pos[i]; if (a <= .01) return; g.globalAlpha = a * .13; g.fillStyle = p.fill; g.beginPath(); g.arc(x, y, p.r * 2.6, 0, TAU); g.fill(); });
    g.globalCompositeOperation = 'source-over'; g.globalAlpha = 1;
  }
  for (let pass = 0; pass < 2; pass++) {
    let style = '', alpha = -1; g.beginPath();
    drones.forEach((p, i) => {
      const [x, y, a] = pos[i]; if (a <= .01) return;
      let c = pass ? p.core : p.fill;
      if (p.eye && blink > 0 && t > 8.3 && t < 19.3) c = `rgb(${p.col.map((v, j) => { v += (skinTone[j] - v) * blink; return round(pass ? v + (255 - v) * .7 : v); })})`;
      const qa = round(a * 24) / 24;
      if (c !== style || qa !== alpha) { g.fill(); g.beginPath(); g.fillStyle = style = c; g.globalAlpha = alpha = qa; }
      const r = pass ? p.r * .58 : p.r; g.moveTo(x + r, y); g.arc(x, y, r, 0, TAU);
    });
    g.fill(); g.globalAlpha = 1;
  }
}

/* ---------- fireworks ---------- */
let rockets = [], sparks = [], flashes = [], nextLaunch = 1;
function target() {
  const pad = min(W, H) * .1; let x, y;
  for (let i = 0; i < 30; i++) { x = W * rnd(.04, .96); y = horizon * rnd(.08, .8); if (!info || x < L.left - pad || x > L.left + L.pw + pad || y < L.top - pad || y > L.top + L.ph + pad) break; }
  return [x, y];
}
function burst(x, y, silent) {
  const n = round(rnd(110, 190)), v = min(W, H) * rnd(.2, .32), ring = rnd() < .3, willow = rnd() < .18;
  const hues = [[0, 30], [45, 55], [120, 160], [190, 210], [280, 320], [330, 350]][floor(rnd(6))];
  for (let i = 0; i < n; i++) {
    const a = rnd(TAU), s = ring ? v : v * sqrt(rnd(.04, 1));
    sparks.push({ x, y, vx: cos(a) * s, vy: sin(a) * s, age: 0, life: willow ? rnd(2.6, 3.6) : rnd(1.3, 2.2), drag: willow ? 1.6 : 1.1, c: willow ? '255,200,120' : null, hsl: `hsl(${rnd(...hues)},100%,64%)` });
  }
  flashes.push({ x, y, age: 0 });
  if (!silent) boom(x, willow);
}
function stepFx(dt) {
  rockets = rockets.filter(r => { r.age += dt; if (r.age < r.dur) return true; burst(r.tx, r.ty); return false; });
  for (const p of sparks) { p.age += dt; const k = Math.exp(-p.drag * dt); p.vx *= k; p.vy = p.vy * k + H * .09 * dt; p.x += p.vx * dt; p.y += p.vy * dt; }
  sparks = sparks.filter(p => p.age < p.life); flashes = flashes.filter(f => (f.age += dt) < .6);
}
function drawFx() {
  g.save();
  if (info && L) { const F = info.face; g.beginPath(); g.rect(0, 0, W, H); g.ellipse(L.left + F.x * L.s, L.top + F.y * L.s, F.rx * L.s * 1.15, F.ry * L.s * 1.15, 0, 0, TAU); g.clip('evenodd'); }
  g.globalCompositeOperation = 'lighter'; g.lineCap = 'round';
  for (const f of flashes) { const R = .32 * min(W, H), gr = g.createRadialGradient(f.x, f.y, 0, f.x, f.y, R); gr.addColorStop(0, `rgba(255,220,190,${.22 * (1 - f.age / .6)})`); gr.addColorStop(1, 'rgba(255,220,190,0)'); g.fillStyle = gr; g.fillRect(f.x - R, f.y - R, R * 2, R * 2); }
  const line = (a, b, c, d) => { g.beginPath(); g.moveTo(a, b); g.lineTo(c, d); g.stroke(); };
  g.lineWidth = 1.8;
  for (const r of rockets) {
    const at = k => { const e = 1 - (1 - clamp(k / r.dur)) ** 2; return [r.x + (r.tx - r.x) * e, horizon + (r.ty - horizon) * e]; };
    g.strokeStyle = 'rgba(255,220,180,0.8)'; line(...at(r.age - .07), ...at(r.age));
  }
  for (const p of sparks) {
    const k = p.age / p.life;
    g.globalAlpha = (1 - k) ** 1.5 * (k > .6 ? .6 + .4 * sin(40 * p.age) : 1);
    g.strokeStyle = p.c ? `rgb(${p.c})` : p.hsl; line(p.x - p.vx * .07, p.y - p.vy * .07, p.x, p.y);
  }
  g.restore();
}

/* ---------- firecracker sound (synthesised) ---------- */
let ac = null, master, noise, soundOn = store.get('droneSound') === '1';
function audio() {
  if (!ac) {
    const A = window.AudioContext || window.webkitAudioContext; if (!A) return;
    ac = new A(); master = ac.createGain(); master.gain.value = .7;
    const c = ac.createDynamicsCompressor(); c.threshold.value = -16; c.ratio.value = 6; master.connect(c).connect(ac.destination);
    noise = ac.createBuffer(1, ac.sampleRate * 2, ac.sampleRate);
    const d = noise.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = rnd(-1, 1);
  }
  ac.resume();
}
// One voice: a sine or filtered noise, with a frequency slide and a fading gain.
function voice(x, when, dur, gain, type, f0, f1) {
  const gn = ac.createGain(), pan = ac.createStereoPanner ? ac.createStereoPanner() : ac.createGain();
  if (pan.pan) pan.pan.value = clamp(x / W * 2 - 1, -1, 1);
  gn.gain.setValueAtTime(.0001, when); gn.gain.exponentialRampToValueAtTime(gain, when + .005); gn.gain.exponentialRampToValueAtTime(.0001, when + dur);
  let src, freq;
  if (type === 'sine') { src = ac.createOscillator(); freq = src.frequency; src.connect(gn); }
  else { src = ac.createBufferSource(); src.buffer = noise; src.loop = true; const f = ac.createBiquadFilter(); f.type = type; freq = f.frequency; src.connect(f).connect(gn); }
  freq.setValueAtTime(f0, when); freq.exponentialRampToValueAtTime(f1, when + dur);
  gn.connect(pan).connect(master); src.start(when, type === 'sine' ? 0 : rnd(1.5)); src.stop(when + dur + .05);
}
const live = () => soundOn && ac && ac.state === 'running';
function whistle(x, dur) {
  if (!live() || rnd() > .55) return;
  voice(x, ac.currentTime, dur, .035, 'sine', rnd(700, 1000), rnd(1800, 2700)); voice(x, ac.currentTime, dur, .05, 'bandpass', 2500, 5000);
}
function boom(x, willow) {
  if (!live()) return;
  const far = rnd(), t = ac.currentTime + .04 + far * .18, v = 1 - far * .5;
  voice(x, t, .45, .6 * v, 'sine', 95, 38); voice(x, t, rnd(1.2, 2), .35 * v, 'lowpass', 1200, 160); voice(x, t, .12, .3 * v, 'highpass', 2500, 2500);
  if (willow || rnd() < .35) for (let n = rnd(26, 56), i = 0; i < n; i++) voice(x, t + (willow ? 1.4 : .8) + rnd(1.1), rnd(.012, .032), rnd(.04, .12) * v, 'highpass', 3000, 3000);
}

/* ---------- scene and main loop ---------- */
function makeSkyline() {
  skyline = canvas(W * dpr, H * dpr); const s = skyline.getContext('2d'); s.scale(dpr, dpr);
  const glow = s.createLinearGradient(0, H * .8, 0, horizon); glow.addColorStop(0, 'rgba(70,35,90,0)'); glow.addColorStop(1, 'rgba(90,45,80,0.45)');
  s.fillStyle = glow; s.fillRect(0, H * .8, W, horizon - H * .8);
  for (let x = 0; x < W;) {
    const bw = (18 + rnd(55)) * clamp(W / 1100, .45, 1), bh = H * (.03 + rnd() * rnd() * (W > H ? .1 : .07)), y = horizon - bh;
    s.fillStyle = '#030306'; s.fillRect(x, y, bw + .5, bh);
    if (rnd() < .12) s.fillRect(x + bw / 2 - 1, y - H * .025, 2, H * .025);
    for (let wy = y + 3; wy < horizon - 3; wy += 7) for (let wx = x + 2; wx < x + bw - 3; wx += 6) if (rnd() < .06) { s.fillStyle = `rgba(255,${round(rnd(190, 240))},120,${rnd(.25, .6)})`; s.fillRect(wx, wy, 2, 2); }
    x += bw;
  }
  s.fillStyle = '#000'; s.fillRect(0, horizon, W, H - horizon);
  if (cityImg) { // real city strip, feathered into the sky
    const ch = max(H * .2, W * cityImg.height / cityImg.width), cw = ch * cityImg.width / cityImg.height;
    const c = canvas(W * dpr, ch * dpr), x = c.getContext('2d'); x.scale(dpr, dpr);
    x.drawImage(cityImg, (W - cw) / 2, 0, cw, ch);
    const fade = x.createLinearGradient(0, 0, 0, ch * .3); fade.addColorStop(0, '#000'); fade.addColorStop(1, 'rgba(0,0,0,0)');
    x.globalCompositeOperation = 'destination-out'; x.fillStyle = fade; x.fillRect(0, 0, W, ch * .3);
    s.clearRect(0, 0, W, H); s.drawImage(c, 0, H - ch, W, ch);
  }
}
function render(t, T, still) {
  g.setTransform(dpr, 0, 0, dpr, 0, 0);
  const sky = g.createLinearGradient(0, 0, 0, horizon); sky.addColorStop(0, REF ? '#060c1c' : '#010207'); sky.addColorStop(1, REF ? '#232c48' : '#0a0b1a');
  g.fillStyle = sky; g.fillRect(0, 0, W, H);
  if (cityImg) g.drawImage(skyline, 0, 0, W, H);
  drawFx(); drawDrones(t, T, still);
  if (!cityImg) g.drawImage(skyline, 0, 0, W, H);
}
let start = performance.now() / 1000, last = start;
const clock = () => (performance.now() / 1000 - start) % 27;
function frame() {
  const T = performance.now() / 1000, dt = min(.05, T - last), t = clock(); last = T;
  if ((nextLaunch -= dt) <= 0) {
    const busy = t > 6 && t < 20;
    for (let i = busy && rnd() < .25 ? 2 : 1; i--;) { const [tx, ty] = target(), r = { x: tx + rnd(-.05, .05) * W, tx, ty, age: 0, dur: rnd(.9, 1.5) }; rockets.push(r); whistle(tx, r.dur); }
    nextLaunch = busy ? rnd(.3, .8) : rnd(.9, 2.2);
  }
  stepFx(dt); render(t, T); requestAnimationFrame(frame);
}
function resize() {
  W = innerWidth; H = innerHeight; dpr = min(2, devicePixelRatio || 1); horizon = H * .965;
  cv.width = W * dpr; cv.height = H * dpr; rockets = []; sparks = []; flashes = [];
  makeSkyline(); build();
}

/* ---------- controls ---------- */
function loadRef() {
  const im = new Image(), city = new Image();
  city.onload = () => { cityImg = city; makeSkyline(); };
  im.onload = () => {
    const w = im.width, h = im.height, c = canvas(w, h).getContext('2d'); c.drawImage(im, 0, 0);
    // face box measured on the reference picture
    info = { ref: true, img: im, w, h, d: c.getImageData(0, 0, w, h).data, face: { x: 285, y: 235, w: 210, h: 300, rx: 112, ry: 155 } };
    build(); start = performance.now() / 1000;
  };
  city.src = REF.city; im.src = REF.portrait;
}
function load(src, fallback) {
  const im = new Image(); if (!src.startsWith('data:')) im.crossOrigin = 'anonymous';
  const fail = () => { if (fallback) load(fallback); else if (!info) $('welcome').hidden = false; };
  im.onload = () => { try { info = analyze(im); img = im; } catch (e) { return fail(); } $('welcome').hidden = true; build(); start = performance.now() / 1000; };
  im.onerror = fail; im.src = src;
}
function readFile(f) { if (!f || !f.type.startsWith('image/')) return; const r = new FileReader(); r.onload = () => load(r.result); r.readAsDataURL(f); }
function setName(n) { name = n.trim().slice(0, 24); store.set('droneName', name); build(); }
function save() {
  if (!info) return;
  const keep = [rockets, sparks, flashes], on = soundOn; rockets = []; sparks = []; flashes = []; soundOn = false;
  for (let i = 0; i < 6; i++) { const a = i / 6 * TAU + .5; burst(clamp(W / 2 + cos(a) * (L.pw / 2 + W * .1), W * .08, W * .92), clamp(L.top + L.ph / 2 + sin(a) * L.ph * .5, H * .1, horizon * .8), true); }
  for (let i = 0; i < 11; i++) stepFx(.05);
  render(14, 14, true);
  const a = document.createElement('a'); a.href = cv.toDataURL('image/png'); a.download = `${name || 'my'}-drone-show.png`; a.click();
  [rockets, sparks, flashes] = keep; soundOn = on; render(clock(), performance.now() / 1000);
}
function icon() {
  $('sound').querySelector('path').setAttribute('d', soundOn ? 'M3 9v6h4l5 5V4L7 9H3zm13.5 3c0-1.77-1.02-3.29-2.5-4.03v8.05c1.48-.73 2.5-2.25 2.5-4.02zM14 3.23v2.06c2.89.86 5 3.54 5 6.71s-2.11 5.85-5 6.71v2.06c4.01-.91 7-4.49 7-8.77s-2.99-7.86-7-8.77z' : mutedPath);
}
const mutedPath = $('sound').querySelector('path').getAttribute('d');
const act = {
  photo: () => $('file').click(),
  name: () => { const n = prompt('Name to write in drones (empty for none)', name); if (n !== null) setName(n); },
  replay: () => start = performance.now() / 1000,
  save,
  sound: () => { soundOn = !soundOn; store.set('droneSound', soundOn ? '1' : '0'); if (soundOn) audio(); icon(); }
};
for (const k in act) $(k).onclick = act[k];
$('choose').onclick = () => { setName($('who').value); act.photo(); };
$('who').value = name;
$('file').onchange = e => { readFile(e.target.files[0]); e.target.value = ''; };
addEventListener('dragover', e => e.preventDefault());
addEventListener('drop', e => { e.preventDefault(); if (!info) setName($('who').value); readFile(e.dataTransfer.files[0]); });
addEventListener('keydown', e => {
  if (e.target.tagName === 'INPUT' || e.ctrlKey || e.metaKey || e.altKey || e.repeat) return;
  const k = { u: 'photo', n: 'name', r: 'replay', s: 'save', m: 'sound' }[e.key.toLowerCase()];
  if (soundOn && k !== 'sound') audio();
  if (k) act[k](); wake();
});
addEventListener('click', e => { if (soundOn && !e.target.closest('#sound')) audio(); });
cv.addEventListener('click', () => { if (info) start = performance.now() / 1000 - 4.8; });
let idle;
function wake() { $('bar').classList.remove('off'); clearTimeout(idle); idle = setTimeout(() => $('bar').classList.add('off'), 2800); }
['mousemove', 'pointerdown', 'touchstart'].forEach(ev => addEventListener(ev, wake, { passive: true }));
let rt; addEventListener('resize', () => { clearTimeout(rt); rt = setTimeout(resize, 200); });
icon(); wake(); resize(); requestAnimationFrame(frame);
const own = window.PHOTO_SRC, asked = q.get('photo');
if (asked) load(asked, own); else if (REF) loadRef(); else if (own) load(own); else $('welcome').hidden = false;
window.droneShow = { seek: t => start = performance.now() / 1000 - t, count: () => drones.length };
})();
