/* =========================================================
   Sala de mando en 3D (24-12-2026). Edificio propio por plantas: casa, un piso por proyecto,
   dormitorios y azotea, con ascensor y personajes que se mueven y hacen cosas.
   WebGL2 sin dependencias. No inventa datos: la app le pasa el estado con `datos()`.
     Sala3D.soportado()
     Sala3D.montar(contenedor, {datos, piso, onPiso, onMinion, onZona, onProyecto})
     Sala3D.plantas()  ·  Sala3D.piso()  ·  Sala3D.irPiso(i | -1 edificio)  ·  Sala3D.enfocar(id | null)  ·  Sala3D.ajustar()
   ========================================================= */
(function(){
'use strict';
const W = 16, D = 10, FH = 3.4, PASILLO = .7;
const ASC = {x:-6.9, z:-3.9};

/* ---------- Matemáticas ---------- */
const M = {
  id:() => new Float32Array([1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1]),
  mul(a, b){ const o = new Float32Array(16); for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) o[c*4+r] = a[r]*b[c*4] + a[4+r]*b[c*4+1] + a[8+r]*b[c*4+2] + a[12+r]*b[c*4+3]; return o; },
  t(x, y, z){ const m = M.id(); m[12] = x; m[13] = y; m[14] = z; return m; },
  ry(a){ const c = Math.cos(a), s = Math.sin(a), m = M.id(); m[0] = c; m[2] = -s; m[8] = s; m[10] = c; return m; },
  rx(a){ const c = Math.cos(a), s = Math.sin(a), m = M.id(); m[5] = c; m[6] = s; m[9] = -s; m[10] = c; return m; },
  rz(a){ const c = Math.cos(a), s = Math.sin(a), m = M.id(); m[0] = c; m[1] = s; m[4] = -s; m[5] = c; return m; },
  s(x, y, z){ const m = M.id(); m[0] = x; m[5] = y; m[10] = z; return m; },
  persp(fov, asp, n, f){ const t = 1 / Math.tan(fov / 2), m = new Float32Array(16); m[0] = t / asp; m[5] = t; m[10] = (f + n) / (n - f); m[11] = -1; m[14] = 2 * f * n / (n - f); return m; },
  orto(r, t, n, f){ const m = M.id(); m[0] = 1 / r; m[5] = 1 / t; m[10] = -2 / (f - n); m[14] = -(f + n) / (f - n); return m; },
  mira(e, c){ const z = norm([e[0]-c[0], e[1]-c[1], e[2]-c[2]]), x = norm(cruz([0,1,0], z)), y = cruz(z, x);
    return new Float32Array([x[0],y[0],z[0],0, x[1],y[1],z[1],0, x[2],y[2],z[2],0, -punto(x,e),-punto(y,e),-punto(z,e),1]); },
};
const norm = v => { const l = Math.hypot(v[0], v[1], v[2]) || 1; return [v[0]/l, v[1]/l, v[2]/l]; };
const cruz = (a, b) => [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]];
const punto = (a, b) => a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
const rgb = h => { const n = parseInt(String(h || '#888888').replace('#', '').padEnd(6, '0').slice(0, 6), 16); return [(n >> 16 & 255) / 255, (n >> 8 & 255) / 255, (n & 255) / 255]; };
const mezcla = (a, b, k) => { const x = rgb(a), y = rgb(b); return '#' + x.map((v, i) => Math.round((v + (y[i] - v) * k) * 255).toString(16).padStart(2, '0')).join(''); };

/* ---------- Geometría ---------- */
class Malla {
  constructor(){ this.v = []; }
  tri(a, b, c, na, nb, nc, col, e){ for (const [p, n] of [[a, na], [b, nb], [c, nc]]) this.v.push(p[0], p[1], p[2], n[0], n[1], n[2], col[0], col[1], col[2], e); }
  // caja con cantos redondeados: (x, z) centro, y = base
  caja(x, y, z, w, h, d, color, o = {}){
    const col = rgb(color), e = o.e || 0, r = Math.min(o.r == null ? .06 : o.r, w / 2, h / 2, d / 2), hs = [w/2, h/2, d/2], c = [x, y + h/2, z];
    const eje = a => { const s = hs[a]; return r > .001 ? [-s, -s + r*.3, -s + r, s - r, s - r*.3, s] : [-s, s]; };
    for (let a = 0; a < 3; a++) for (const lado of [-1, 1]){
      const u = (a + 1) % 3, w2 = (a + 2) % 3, U = eje(u), V = eje(w2);
      const vert = (pu, pv) => { const p = [0,0,0]; p[a] = lado * hs[a]; p[u] = pu; p[w2] = pv;
        const q = p.map((t, i) => Math.max(-(hs[i] - r), Math.min(hs[i] - r, t)));
        let n = [p[0]-q[0], p[1]-q[1], p[2]-q[2]];
        if (r <= .001 || Math.hypot(...n) < 1e-6){ n = [0,0,0]; n[a] = lado; return [[c[0]+p[0], c[1]+p[1], c[2]+p[2]], n]; }
        n = norm(n); return [[c[0]+q[0]+n[0]*r, c[1]+q[1]+n[1]*r, c[2]+q[2]+n[2]*r], n]; };
      for (let i = 0; i < U.length - 1; i++) for (let j = 0; j < V.length - 1; j++){
        const p00 = vert(U[i], V[j]), p10 = vert(U[i+1], V[j]), p11 = vert(U[i+1], V[j+1]), p01 = vert(U[i], V[j+1]);
        const k = lado > 0 ? [p00, p10, p11, p01] : [p00, p01, p11, p10];
        this.tri(k[0][0], k[1][0], k[2][0], k[0][1], k[1][1], k[2][1], col, e);
        this.tri(k[0][0], k[2][0], k[3][0], k[0][1], k[2][1], k[3][1], col, e);
      }
    }
    return this;
  }
  cil(x, y, z, r, h, color, o = {}){
    const col = rgb(color), e = o.e || 0, n = o.n || 14, rt = o.rt == null ? r : o.rt;
    for (let i = 0; i < n; i++){
      const a = i / n * Math.PI * 2, b = (i + 1) / n * Math.PI * 2, ca = Math.cos(a), sa = Math.sin(a), cb = Math.cos(b), sb = Math.sin(b);
      const p0 = [x+ca*r, y, z+sa*r], p1 = [x+cb*r, y, z+sb*r], p2 = [x+cb*rt, y+h, z+sb*rt], p3 = [x+ca*rt, y+h, z+sa*rt];
      this.tri(p0, p2, p1, [ca,0,sa], [cb,0,sb], [cb,0,sb], col, e); this.tri(p0, p3, p2, [ca,0,sa], [ca,0,sa], [cb,0,sb], col, e);
      this.tri([x, y+h, z], p2, p3, [0,1,0], [0,1,0], [0,1,0], col, e);
    }
    return this;
  }
  bola(x, y, z, r, color, o = {}){
    const col = rgb(color), e = o.e || 0, nu = o.n || 12, nv = Math.max(6, nu >> 1), sy = o.sy || 1;
    const P = (i, j) => { const a = i / nu * Math.PI * 2, b = j / nv * Math.PI - Math.PI / 2, n = [Math.cos(b)*Math.cos(a), Math.sin(b), Math.cos(b)*Math.sin(a)]; return [[x+n[0]*r, y+n[1]*r*sy, z+n[2]*r], n]; };
    for (let i = 0; i < nu; i++) for (let j = 0; j < nv; j++){ const a = P(i,j), b = P(i+1,j), c = P(i+1,j+1), d = P(i,j+1);
      this.tri(a[0], c[0], b[0], a[1], c[1], b[1], col, e); this.tri(a[0], d[0], c[0], a[1], d[1], c[1], col, e); }
    return this;
  }
}

/* ---------- WebGL ---------- */
const VS = `#version 300 es
layout(location=0) in vec3 p; layout(location=1) in vec3 n; layout(location=2) in vec3 c; layout(location=3) in float e;
uniform mat4 vp, m, luz; out vec3 vn, vc, vp3; out float ve; out vec4 vl;
void main(){ vec4 w = m * vec4(p,1.); vp3 = w.xyz; vn = mat3(m) * n; vc = c; ve = e; vl = luz * w; gl_Position = vp * w; }`;
const FS = `#version 300 es
precision highp float; precision highp sampler2DShadow;
in vec3 vn, vc, vp3; in float ve; in vec4 vl; out vec4 o;
uniform sampler2DShadow mapa; uniform vec3 sol, colSol, cielo, suelo, ojo; uniform float base, noche, holo, tiempo; uniform vec3 niebla;
float sombra(){ vec3 q = vl.xyz / vl.w * .5 + .5; if (q.x<0.||q.x>1.||q.y<0.||q.y>1.||q.z>1.) return 1.;
  float s = 0.; vec2 t = 1. / vec2(textureSize(mapa,0));
  for (int x=-2;x<=2;x++) for (int y=-2;y<=2;y++) s += texture(mapa, vec3(q.xy + vec2(x,y)*t*1.1, q.z - .0016));
  return s / 25.; }
void main(){
  vec3 N = normalize(vn), V = normalize(ojo - vp3);
  if (holo > 1.5){ float onda = pow(.5 + .5*sin((vp3.x - vp3.z)*.5 - tiempo*3.2), 8.), a = .5 + .5*onda; o = vec4(vec3(1., .72, .12)*a + onda*.35, a); return; }
  if (holo > .5){ float lin = .7 + .3*step(.45, fract(vp3.y*7. - tiempo*1.2)), fr = pow(1. - abs(dot(N, V)), 1.6), luzH = .65 + .35*max(dot(N, sol), 0.);
    float a = (.55 + .35*fr)*lin; o = vec4(mix(vec3(.02, .5, .95), vec3(.55, 1., 1.), fr*.8 + (ve > 0. ? .4 : 0.))*luzH*a + vec3(0., .12, .18)*lin, a); return; }
  vec3 amb = mix(suelo, cielo, N.y*.5+.5);
  float ao = mix(.68, 1., smoothstep(0., .9, vp3.y - base + max(N.y,0.)*.9));  // oscurece donde algo toca el suelo
  float d = max(dot(N, sol), 0.) * sombra();
  float brillo = pow(max(dot(N, normalize(sol+V)),0.), 38.) * .18 * d;
  vec3 col = vc * (amb*ao + colSol*d) + colSol*brillo;
  col += vc * pow(1. - max(dot(N,V),0.), 3.) * .12;
  col = mix(col, vc * (1.15 + noche*.35), max(ve, 0.));
  if (ve < 0.) { // vidrio y metal: cielo y ciudad reflejados según el ángulo
    vec3 R = reflect(-V, N);
    float alt = clamp(R.y*1.4 + .35, 0., 1.);
    vec3 refl = mix(suelo*.8, mix(niebla, cielo*vec3(.82, .93, 1.12), smoothstep(.45, 1., alt)), smoothstep(.12, .5, alt));
    float perfil = step(.5, fract(sin(floor(atan(R.z, R.x)*9.)*43.7)*91.3)) * (1. - smoothstep(.3, .62, alt + fract(sin(floor(atan(R.z, R.x)*9.)*12.9)*7.1)*.18));
    refl = mix(refl, refl*.62, perfil);
    refl *= 1. - noche*.45;
    float fr = .28 + .72*pow(1. - max(dot(N,V),0.), 3.);
    col = mix(col, refl, clamp(fr * -ve * 1.15, 0., .92));
    col += colSol * pow(max(dot(R, sol),0.), 90.) * .9 * sombra();
  }
  col = mix(vec3(dot(col, vec3(.299,.587,.114))), col, 1.14);
  col = (col*(2.3*col + .03)) / (col*(2.1*col + .55) + .12);
  float lejos = length(vp3.xz), a = 1. - smoothstep(66., 105., lejos);
  col = mix(col, niebla, smoothstep(24., 78., lejos) * .8);
  o = vec4(pow(col, vec3(.95)) * a, a);
}`;
const VSS = `#version 300 es
layout(location=0) in vec3 p; uniform mat4 m, luz; void main(){ gl_Position = luz * m * vec4(p,1.); }`;
const FSS = `#version 300 es
precision mediump float; void main(){}`;

let cv = null, gl = null, prog, progS, U = {}, US = {}, fbo, tex, TAM = 2048;
const compila = (v, f) => { const p = gl.createProgram();
  for (const [t, s] of [[gl.VERTEX_SHADER, v], [gl.FRAGMENT_SHADER, f]]){ const sh = gl.createShader(t); gl.shaderSource(sh, s); gl.compileShader(sh); if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(sh)); gl.attachShader(p, sh); }
  gl.linkProgram(p); if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p)); return p; };
function sube(malla){
  const vao = gl.createVertexArray(), buf = gl.createBuffer(); gl.bindVertexArray(vao); gl.bindBuffer(gl.ARRAY_BUFFER, buf);
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(malla.v), gl.STATIC_DRAW);
  [[0,3,0], [1,3,12], [2,3,24], [3,1,36]].forEach(([i, n, off]) => { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, n, gl.FLOAT, false, 40, off); });
  gl.bindVertexArray(null);
  return {vao, buf, n:malla.v.length / 10};
}
const libera = g => { if (g){ gl.deleteVertexArray(g.vao); gl.deleteBuffer(g.buf); } };
function inicia(){
  if (gl) return true;
  cv = document.createElement('canvas'); cv.className = 's3-cv';
  gl = cv.getContext('webgl2', {antialias:true, alpha:true, powerPreference:'low-power'});
  if (!gl) return false;
  prog = compila(VS, FS); progS = compila(VSS, FSS);
  for (const n of ['vp','m','luz','mapa','sol','colSol','cielo','suelo','ojo','base','noche','holo','tiempo','niebla']) U[n] = gl.getUniformLocation(prog, n);
  for (const n of ['m','luz']) US[n] = gl.getUniformLocation(progS, n);
  tex = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, tex);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.DEPTH_COMPONENT24, TAM, TAM, 0, gl.DEPTH_COMPONENT, gl.UNSIGNED_INT, null);
  for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE], [gl.TEXTURE_COMPARE_MODE, gl.COMPARE_REF_TO_TEXTURE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
  fbo = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, fbo);
  gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, tex, 0);
  gl.bindFramebuffer(gl.FRAMEBUFFER, null);
  gestos();
  cv.addEventListener('webglcontextlost', e => { e.preventDefault(); gl = null; cv.remove(); cv = null; E.firma = ''; E.geo = []; for (const k in MALLAS) delete MALLAS[k]; for (const k in MODELOS) delete MODELOS[k]; for (const k in HALOS) delete HALOS[k]; PEANA = null; COCHES = null; });
  return true;
}

/* ---------- Muebles ---------- */
const MADERA = '#c8955c', MADERA2 = '#9a6b3f', BLANCO = '#eef1f6', GRIS = '#9aa3b2', OSCURO = '#34353a', METAL = '#c3cad8';
const planta = (m, y, x, z, s = 1) => { m.cil(x, y, z, .22*s, .34*s, '#d9775a', {rt:.28*s}); m.bola(x, y+.62*s, z, .34*s, '#3f9d63'); m.bola(x+.2*s, y+.86*s, z-.05, .24*s, '#55b877'); m.bola(x-.18*s, y+.82*s, z+.08, .21*s, '#347f52'); };
const silla = (m, y, x, z, ry, col) => { const s = Math.sin(ry), c = Math.cos(ry);
  m.cil(x, y, z, .06, .42, OSCURO); m.cil(x, y, z, .28, .06, OSCURO); m.caja(x, y+.42, z, .55, .12, .55, col, {r:.05});
  m.caja(x - s*.25, y+.52, z - c*.25, Math.abs(c) > .5 ? .55 : .1, .6, Math.abs(c) > .5 ? .1 : .55, col, {r:.05}); };
const mesa = (m, y, x, z, w, d, col = MADERA, alto = .78) => { m.caja(x, y+alto-.09, z, w, .09, d, col, {r:.03});
  for (const sx of [-1, 1]) for (const sz of [-1, 1]) m.caja(x + sx*(w/2-.12), y, z + sz*(d/2-.12), .09, alto-.09, .09, OSCURO, {r:.02}); };
const puesto = (m, y, x, z, col) => { mesa(m, y, x, z, 1.7, .85, BLANCO);
  m.caja(x, y+.78, z-.2, .12, .12, .1, OSCURO); m.caja(x, y+.88, z-.22, .95, .58, .07, OSCURO, {r:.03}); m.caja(x, y+.93, z-.18, .85, .47, .01, col, {r:0, e:.85});
  m.caja(x, y+.78, z+.16, .62, .04, .24, GRIS, {r:.01}); m.cil(x+.62, y+.78, z+.1, .09, .18, col); silla(m, y, x, z+.82, Math.PI, mezcla(col, '#20263a', .35)); };
const sofa = (m, y, x, z, w, col) => { m.caja(x, y+.12, z, w, .34, .95, col, {r:.14}); m.caja(x, y+.4, z+.36, w, .62, .26, mezcla(col, '#ffffff', .08), {r:.12});
  for (const s of [-1, 1]) m.caja(x + s*(w/2 - .14), y+.3, z, .3, .42, .95, mezcla(col, '#000000', .12), {r:.12});
  for (let i = 0, n = Math.floor(w / .8); i < n; i++) m.caja(x - w/2 + .55 + i*((w-1.1)/Math.max(1, n-1)), y+.46, z-.05, .66, .14, .62, mezcla(col, '#ffffff', .15), {r:.06}); };
const lampara = (m, y, x, z) => { m.cil(x, y, z, .2, .05, OSCURO); m.cil(x, y+.05, z, .03, 1.5, OSCURO); m.cil(x, y+1.5, z, .28, .34, '#ffd9a0', {rt:.18, e:.8}); };
const cuadro = (m, y, x, z, w, h, col) => { m.caja(x, y, z, w+.1, h+.1, .06, OSCURO, {r:.02}); m.caja(x, y+.05, z+.04, w, h, .01, col, {r:0, e:.25}); };

/* Cascarón común de una planta abierta: suelo, pared del fondo con ventanales, pared izquierda y ascensor */
function cascaron(m, y, suelo, pared, noche){
  const cielo = noche ? '#31406e' : '#bfe4ff';
  m.caja(0, y-.3, 0, W+.3, .3, D+.3, '#62636a', {r:.05});
  m.caja(0, y-.02, 0, W, .04, D, suelo, {r:0});
  for (let i = -7; i <= 7; i += 2) m.caja(i, y+.021, 0, .025, .002, D, mezcla(suelo, '#000000', .1), {r:0});
  // pared del fondo: zócalo, pilares, dintel y cristal
  m.caja(0, y, -D/2+.1, W, .95, .2, pared, {r:.02}); m.caja(0, y+2.55, -D/2+.1, W, .45, .2, pared, {r:.02});
  for (const px of [-7.9, -4.6, -1.5, 1.6, 4.7, 7.9]) m.caja(px, y+.95, -D/2+.1, .3, 1.6, .2, pared, {r:.02});
  for (const px of [-6.25, -3.05, .05, 3.15, 6.3]){ m.caja(px, y+.95, -D/2+.04, 2.85, 1.6, .04, cielo, {r:0, e:.75}); m.caja(px, y+.95, -D/2+.09, .05, 1.6, .04, METAL, {r:0}); m.caja(px, y+1.75, -D/2+.09, 2.85, .05, .04, METAL, {r:0}); }
  m.caja(-W/2+.1, y, 0, .2, 3, D, mezcla(pared, '#000000', .08), {r:.02});
  m.caja(0, y+3, -D/2+.1, W+.1, .09, .26, BLANCO, {r:.02}); m.caja(-W/2+.1, y+3, 0, .26, .09, D+.1, BLANCO, {r:.02});
  // ascensor
  m.caja(ASC.x-.85, y, ASC.z-.3, .16, 2.6, 1.5, METAL); m.caja(ASC.x+.85, y, ASC.z-.3, .16, 2.6, 1.5, METAL);
  m.caja(ASC.x, y+2.6, ASC.z-.3, 1.86, .2, 1.5, METAL); m.caja(ASC.x, y+2.82, ASC.z+.4, .7, .14, .06, '#7dffc0', {e:1});
  // canto delantero iluminado
  m.caja(0, y-.12, D/2+.16, W+.2, .06, .02, '#6ea8ff', {r:0, e:.9});
}

/* Cada planta devuelve sus sitios: {tipo:[{x, z, ry, pose, asiento}]} y zonas tocables */
function plantaCasa(m, y, noche){
  cascaron(m, y, '#d9c3a3', '#e7ebf4', noche);
  const S = {cocina:[], comedor:[], cafe:[], sofa:[], gym:[], planta:[], paseo:[]}, Z = [];
  // cocina
  m.caja(-3.6, y, -4.4, 3.8, .9, .8, '#3d6fd1'); m.caja(-3.6, y+.9, -4.4, 3.9, .08, .88, BLANCO, {r:.02});
  for (const x of [-4.9, -3.6, -2.3]){ m.caja(x, y+.12, -3.99, 1.1, .66, .02, '#4f82e4', {r:.03}); m.caja(x, y+.66, -3.96, .4, .05, .03, METAL); }
  m.cil(-4.5, y+.98, -4.4, .24, .24, METAL); m.cil(-4.5, y+1.22, -4.4, .26, .04, OSCURO);
  m.caja(-3.1, y+.98, -4.45, .7, .03, .5, OSCURO); m.bola(-2.3, y+1.06, -4.4, .14, '#ff8a4c'); m.bola(-2.05, y+1.04, -4.3, .12, '#e8473f');
  m.caja(-1.25, y, -4.4, .8, 2.1, .8, METAL, {r:.1}); m.caja(-1.0, y+1.1, -3.98, .05, .7, .04, OSCURO);
  for (let i = 0; i < 3; i++) S.cocina.push({x:-4.6 + i*1.1, z:-3.5, ry:Math.PI, pose:'cocinar'});
  Z.push({z:'cocina', x:-3.4, y:y+2.2, zz:-4, n:'Cocina', x0:-5.6, x1:-.8, z0:-5, z1:-2.6});
  // comedor
  mesa(m, y, 1.8, -2.6, 2.8, 1.2); m.cil(1.8, y+.78, -2.6, .28, .05, BLANCO); m.bola(1.8, y+.92, -2.6, .13, '#e8c14a');
  for (const [dx, dz, ry] of [[-.8,-1,0], [.8,-1,0], [-.8,1,Math.PI], [.8,1,Math.PI]]){ silla(m, y, 1.8+dx, -2.6+dz, ry, '#e8794f'); S.comedor.push({x:1.8+dx, z:-2.6+dz, ry, pose:'comer', asiento:.5}); }
  Z.push({z:'comedor', x:1.8, y:y+1.7, zz:-2.6, n:'Comedor', x0:0, x1:3.6, z0:-4, z1:-1});
  // café
  m.caja(4.9, y, -4.4, 1.6, 1, .8, MADERA2); m.caja(4.6, y+1, -4.45, .5, .55, .45, OSCURO); m.caja(4.6, y+1.35, -4.2, .2, .08, .06, '#ff5b4a', {e:.9}); m.cil(5.25, y+1, -4.35, .09, .16, BLANCO);
  S.cafe.push({x:4.6, z:-3.55, ry:Math.PI, pose:'beber'}, {x:5.5, z:-3.4, ry:Math.PI*1.2, pose:'beber'});
  // gimnasio (derecha)
  m.caja(5.9, y+.02, 1.6, 3.9, .03, 6.2, '#3a4358', {r:0});
  m.caja(4.9, y+.05, 3.4, 1, .22, 2, OSCURO); m.caja(4.9, y+.27, 3.45, .78, .03, 1.75, '#171b27'); for (const s of [-.42, .42]) m.caja(4.9+s, y+.25, 2.5, .08, 1.05, .08, METAL); m.caja(4.9, y+1.25, 2.5, 1, .38, .1, OSCURO); m.caja(4.9, y+1.3, 2.57, .7, .25, .02, '#5ee6ff', {e:.9});
  S.gym.push({x:4.9, z:3.5, ry:Math.PI, pose:'correr', alto:.3});
  for (const s of [-.65, .65]){ m.cil(6.9+s, y, -.6, .05, 1.5, METAL); } m.caja(6.9, y+1.45, -.6, 1.7, .06, .06, METAL, {r:.02}); for (const s of [-.8, .8]) m.caja(6.9+s, y+1.25, -.6, .12, .45, .45, '#e8473f', {r:.1});
  S.gym.push({x:6.9, z:.2, ry:0, pose:'pesas'});
  m.caja(7.3, y, 2.4, .55, .5, 2, MADERA2); for (let i = 0; i < 4; i++){ const z = 1.7 + i*.45; m.bola(7.3, y+.66, z, .15, ['#2F80ED','#2BD47D','#F2C94C','#EB5757'][i]); }
  S.gym.push({x:6.1, z:2.2, ry:0, pose:'sentadilla'});
  Z.push({z:'gym', x:6, y:y+2.1, zz:1.4, n:'Gimnasio', x0:4, x1:8, z0:-1, z1:4.8});
  // sofá y tele (izquierda delante)
  m.caja(-4.2, y+.02, 3.1, 4.2, .03, 3.2, '#7c5cc4', {r:0});
  sofa(m, y, -4.2, 2.3 + 1.9, 3.2, '#e8794f');
  mesa(m, y, -4.2, 2.9, 1.5, .7, MADERA, .45); m.cil(-4.6, y+.45, 2.9, .08, .14, BLANCO);
  m.caja(-4.2, y, 1.55, 2.4, .45, .45, OSCURO); m.caja(-4.2, y+.5, 1.55, 2.1, 1.15, .08, '#10131d'); m.caja(-4.2, y+.56, 1.6, 1.98, 1.03, .01, '#4a7bff', {e:.7});
  for (let i = 0; i < 3; i++) S.sofa.push({x:-5.1 + i*.9, z:4.15, ry:Math.PI, pose:'sofa', asiento:.46});
  Z.push({z:'sofa', x:-4.2, y:y+1.9, zz:3, n:'Sala de estar', x0:-6.4, x1:-2, z0:1.2, z1:4.9});
  // recepción
  m.caja(.6, y, 3.3, 2.6, 1.05, .7, '#3f444d', {r:.2}); m.caja(.6, y+1.05, 3.3, 2.75, .08, .82, BLANCO, {r:.02}); m.caja(.6, y+.45, 3.67, 1.8, .14, .02, '#6ea8ff', {e:1});
  m.caja(.1, y+1.13, 3.25, .5, .34, .05, OSCURO); silla(m, y, .6, 2.5, 0, '#3d6fd1');
  planta(m, y, -7.3, 4.4, 1.3); planta(m, y, 3.1, 4.4); planta(m, y, -.4, -4.3); planta(m, y, 7.4, -4.3, 1.2);
  cuadro(m, y+1.3, -7.75, .5, .02, .9, '#f2a7c3');
  S.planta.push({x:-6.4, z:4.1, ry:-Math.PI/2, pose:'regar'}, {x:6.7, z:-3.7, ry:Math.PI*.7, pose:'regar'});
  S.paseo.push({x:-1.5, z:.7, ry:0, pose:'pie'}, {x:2.8, z:1.4, ry:-.4, pose:'pie'}, {x:-6, z:-.8, ry:1.2, pose:'pie'});
  return {S, Z};
}
function plantaProyecto(m, y, p, noche){
  cascaron(m, y, '#aeb8ca', mezcla(p.color, '#ffffff', .78), noche);
  const S = {puesto:[], reunion:[], cafe:[], planta:[], paseo:[]}, Z = [];
  m.caja(0, y+.02, .8, 11, .02, 6.6, mezcla(p.color, '#3a4358', .72), {r:0});
  for (let i = 0; i < 6; i++){
    const x = -3.6 + (i % 3) * 3.1, z = i < 3 ? -1.9 : 2.1;
    puesto(m, y, x, z, p.color); S.puesto.push({x, z:z+.82, ry:Math.PI, pose:'teclear', asiento:.5});
    m.caja(x-1.1, y, z, .08, 1.05, 1, mezcla(p.color, '#ffffff', .45), {r:.04});
  }
  // pizarra de avance en el fondo: la barra es el porcentaje real
  m.caja(-.05, y+1.0, -4.72, 3.6, 1.55, .08, OSCURO, {r:.06}); m.caja(-.05, y+1.06, -4.66, 3.45, 1.43, .02, BLANCO, {r:0, e:.25});
  const pc = Math.max(0, Math.min(1, p.pct || 0));
  m.caja(-.05, y+1.35, -4.63, 3, .28, .02, '#cfd6e6', {r:0}); if (pc > .005) m.caja(-1.55 + 1.5*pc, y+1.35, -4.6, 3*pc, .28, .02, p.color, {r:0, e:.6});
  for (let i = 0; i < Math.min(8, p.pend || 0); i++) m.caja(-1.4 + (i % 4)*.9, y+1.78 + Math.floor(i/4)*.3, -4.62, .55, .22, .02, ['#ffd76a','#ff9a8a','#9fe0ff','#b8f2a6'][i % 4], {r:.02, e:.4});
  // mesa de reunión y café
  m.cil(6.2, y, -1.2, .1, .74, OSCURO); m.cil(6.2, y+.74, -1.2, .9, .08, MADERA);
  for (let i = 0; i < 3; i++){ const a = i * 2.1 + .5, x = 6.2 + Math.sin(a)*1.3, z = -1.2 + Math.cos(a)*1.3; silla(m, y, x, z, a + Math.PI, p.color); S.reunion.push({x, z, ry:a + Math.PI, pose:'charlar', asiento:.5}); }
  m.caja(6.6, y, 2.9, .9, 1, 1.4, MADERA2); m.caja(6.6, y+1, 2.6, .5, .55, .45, OSCURO); m.caja(6.33, y+1.3, 2.6, .06, .08, .2, '#ff5b4a', {e:.9});
  S.cafe.push({x:5.75, z:2.6, ry:Math.PI/2, pose:'beber'}, {x:5.75, z:3.5, ry:Math.PI/2, pose:'beber'});
  sofa(m, y, -6.2, 3.9, 2.2, mezcla(p.color, '#34353a', .25));
  // estantería con archivadores, fuente de agua, pantallas colgadas y armario de servidores
  m.caja(-7.6, y, -1.2, .45, 2.1, 2.2, MADERA2, {r:.03}); for (let j = 0; j < 3; j++) for (let i = 0; i < 7; i++) m.caja(-7.34, y+.18+j*.66, -2.1+i*.3, .05, .46 - (i*j%3)*.05, .2, [p.color, BLANCO, '#F2C94C', '#56CCF2', '#EB5757'][(i+j*2)%5], {r:0});
  m.caja(2.6, y, -4.4, .5, 1.05, .5, BLANCO, {r:.08}); m.cil(2.6, y+1.05, -4.4, .2, .45, '#8fd4ff', {n:10});
  m.caja(-4.5, y, -4.4, .9, 1.9, .7, OSCURO, {r:.04}); for (let j = 0; j < 8; j++) for (let i = 0; i < 3; i++) m.caja(-4.75+i*.22, y+.25+j*.19, -4.04, .06, .04, .02, (i+j)%3 ? '#2BD47D' : '#56CCF2', {r:0, e:1});
  for (const x of [3.3, 5]) { m.caja(x, y+1.25, -4.68, 1.45, .85, .07, OSCURO, {r:.03}); for (let i = 0; i < 5; i++) m.caja(x-.48+i*.24, y+1.36, -4.63, .15, .2+((i*3+Math.round(x))%5)*.1, .01, p.color, {r:0, e:.9}); }
  planta(m, y, -7.2, 1.6, 1.3); planta(m, y, 7.3, 4.3); planta(m, y, 3.6, -4.3); lampara(m, y, -7.3, 4.4);
  cuadro(m, y+1.3, -7.75, 1, .02, 1, p.color);
  S.planta.push({x:-6.4, z:1.6, ry:-Math.PI/2, pose:'regar'});
  S.paseo.push({x:2.4, z:.3, ry:0, pose:'pie'}, {x:-6, z:4, ry:Math.PI, pose:'sofa', asiento:.46}, {x:5, z:.7, ry:-.5, pose:'pie'});
  Z.push({z:'proyecto', pid:p.id, x:0, y:y+2.85, zz:-4.6, n:p.nombre, x0:-1.9, x1:1.8, z0:-5, z1:-3.4});
  return {S, Z};
}
function plantaDorm(m, y, n, noche){
  cascaron(m, y, '#b98f6b', '#cfd0ee', noche);
  const S = {cama:[], planta:[], paseo:[]}, Z = [], C = ['#2F80ED','#2BD47D','#F2A7C3','#9B51E0','#F2C94C','#56CCF2','#EB5757','#6FCF97'];
  for (let i = 0; i < Math.max(6, Math.min(12, n)); i++){
    const x = -4.4 + (i % 6) * 2.2, z = i < 6 ? -2.9 : 2.4, col = C[i % C.length];
    m.caja(x, y, z, 1.25, .38, 2.2, MADERA2); m.caja(x, y+.36, z, 1.15, .22, 2.08, BLANCO, {r:.09}); m.caja(x, y+.52, z+.38, 1.2, .14, 1.35, col, {r:.07});
    m.caja(x, y+.57, z-.7, .8, .16, .45, '#ffffff', {r:.08}); m.caja(x, y, z-1.2, 1.3, 1.05, .14, MADERA, {r:.05});
    m.caja(x+.82, y, z-.9, .32, .5, .4, MADERA); m.bola(x+.82, y+.64, z-.9, .11, '#ffd9a0', {e:noche ? 1 : .3});
    S.cama.push({x, z:z+.25, ry:0, pose:'dormir', alto:.62});
  }
  planta(m, y, 7.3, 4.3, 1.2); planta(m, y, -6.2, 4.4); lampara(m, y, 7.2, -4.2); cuadro(m, y+1.3, -7.75, .8, .02, 1, '#9B51E0');
  // suelo de madera, alfombra central, guirnaldas, cortinas, rincón de lectura, armario y pósteres
  for (let z = -4.5; z <= 4.6; z += .55) m.caja(0, y+.022, z, W, .002, .02, '#a27a58', {r:0});
  m.caja(1.1, y+.025, -.1, 11.4, .02, 2.5, '#7468c8', {r:0}); m.caja(1.1, y+.047, -.1, 10.8, .004, 1.9, '#8e84dd', {r:0}); for (let i = 0; i < 9; i++) m.caja(-3.3 + i*1.1, y+.053, -.1, .34, .003, .34, i % 2 ? '#F2C94C' : '#F2A7C3', {r:0});
  for (const [gz, alto] of [[-4.55, 2.5], [-.1, 2.85]]){ for (let i = 0; i <= 26; i++){ const gx = -5.2 + i*.48, caida = Math.abs(Math.sin(i*.785))*.16; m.bola(gx, y+alto-caida, gz, .055, ['#ffd76a','#ff9ecb','#9fe0ff','#b8f2a6'][i % 4], {e:1, n:6}); } if (alto > 2.6) for (const gx of [-5.4, 7.5]) m.cil(gx, y, gz, .035, alto, '#54585f', {n:6}); }
  for (const px of [-7.7, -4.6, -1.5, 1.6, 4.7, 7.6]) m.caja(px, y+.9, -D/2+.24, .34, 1.75, .1, '#8d7ad6', {r:.05});
  sofa(m, y, -6.3, -.6, 1.9, '#e8794f'); mesa(m, y, -6.3, .7, .9, .6, MADERA, .45); m.cil(-6.5, y+.45, .7, .08, .13, BLANCO); m.caja(-6.05, y+.45, .7, .3, .06, .22, '#2F80ED');
  m.caja(-7.55, y, 2.3, .6, 2.2, 1.8, MADERA2, {r:.04}); m.caja(-7.23, y+.1, 1.86, .03, 1.95, .82, MADERA, {r:0}); m.caja(-7.23, y+.1, 2.74, .03, 1.95, .82, MADERA, {r:0}); for (const z of [2.18, 2.42]) m.bola(-7.19, y+1.05, z, .05, METAL);
  [['#EB5757', -2.6], ['#56CCF2', -.9], ['#F2C94C', 3.3]].forEach(([c, z]) => { m.caja(-7.78, y+1.35, z, .04, .95, .72, BLANCO, {r:0}); m.caja(-7.75, y+1.41, z, .02, .83, .6, c, {r:0, e:.25}); m.bola(-7.72, y+1.95, z+.12, .1, '#ffffff'); });
  m.bola(6.2, y+.22, -.2, .42, '#2BD47D', {sy:.6}); m.bola(7, y+.22, -1, .38, '#F2A7C3', {sy:.6});
  S.planta.push({x:6.4, z:4.2, ry:Math.PI/2, pose:'regar'});
  S.paseo.push({x:-2, z:.4, ry:0, pose:'estirar'}, {x:2.5, z:.6, ry:-.6, pose:'estirar'}, {x:7, z:.6, ry:-1, pose:'pie'});
  Z.push({z:'dorm', x:0, y:y+2.3, zz:-3, n:'Dormitorios', x0:-6, x1:8, z0:-4.6, z1:-1.4});
  return {S, Z};
}
function plantaAzotea(m, y, noche){
  m.caja(0, y-.3, 0, W+.5, .3, D+.5, '#d6d2ca', {r:.03}); m.caja(0, y-.02, 0, W, .04, D, '#8e8f91', {r:0});
  const S = {pista:[], tumbona:[], planta:[], paseo:[]}, Z = [];
  // antepecho de piedra y barandilla de vidrio
  for (const [x, z, w, d] of [[0,-D/2+.1,W,.2], [0,D/2-.1,W,.2], [-W/2+.1,0,.2,D], [W/2-.1,0,.2,D]]){ m.caja(x, y, z, w, .3, d, '#d6d2ca', {r:.02}); m.caja(x, y+.3, z, w > 1 ? w : .03, .7, d > 1 ? d : .03, '#7e98ab', {r:0, e:-.55}); m.caja(x, y+1, z, w > 1 ? w : .08, .04, d > 1 ? d : .08, '#c4c8cc', {r:0, e:-.3}); }
  // pista de pizarra
  m.caja(3.6, y+.02, 0, 7.4, .02, 8, '#5c6670', {r:0});
  for (const [x, z, w, d] of [[3.6,-3.8,7.1,.04], [3.6,3.8,7.1,.04], [.05,0,.04,7.6], [7.15,0,.04,7.6], [3.6,0,.04,7.6]]) m.caja(x, y+.045, z, w, .005, d, '#cfd3d6', {r:0});
  m.cil(3.6, y+.035, 0, 1.1, .006, '#cfd3d6', {n:32}); m.cil(3.6, y+.038, 0, 1.05, .006, '#5c6670', {n:32});
  for (const s of [-1, 1]){ const x = 3.6 + s*3.5; m.cil(x+s*.25, y, 0, .06, 2.2, '#3b3a3d', {n:8}); m.caja(x+s*.1, y+1.9, 0, .05, .7, 1.15, '#aebfcb', {r:0, e:-.6}); m.cil(x-s*.15, y+2.05, 0, .26, .03, '#b4623f'); }
  m.bola(2.2, y+.2, 1.2, .18, '#a9603a');
  for (const [x, z] of [[1.4,-2], [5.6,1.8], [3.6,2.8], [5.4,-2.4], [1.6,2.2]]) S.pista.push({x, z, ry:Math.atan2(3.6-x, -z), pose:'arbitrar'});
  // terraza de madera oscura con pérgola y jardineras
  m.caja(-4.6, y+.02, 0, 6.2, .02, 8.6, '#77604a', {r:0});
  for (let x = -7.6; x <= -1.6; x += .5) m.caja(x, y+.042, 0, .02, .003, 8.6, '#62503f', {r:0});
  for (let i = 0; i < 3; i++){ const x = -6.6 + i*2; m.caja(x, y+.1, 2.7, .85, .16, 1.7, '#cfc8bb', {r:.04}); m.caja(x, y+.2, 3.42, .85, .45, .16, '#cfc8bb', {r:.04}); m.caja(x, y+.26, 2.6, .7, .06, 1.2, '#8b8f96', {r:.02}); S.tumbona.push({x, z:2.45, ry:Math.PI, pose:'sofa', asiento:.34}); }
  // piscina: borde de piedra clara, agua con reflejo, calles de luz, escalerilla y flotadores
  m.caja(-4.6, y+.02, -1.4, 5, .34, 3.6, '#eee9df', {r:.08}); m.caja(-4.6, y+.3, -1.4, 4.4, .07, 3, '#1fb6e0', {r:0, e:-.35});
  for (let i = 0; i < 9; i++) m.caja(-6.5 + azar(i*3+1)*3.6, y+.375, -2.7 + azar(i*7+2)*2.6, .45 + azar(i)*.3, .004, .05, '#bdf3ff', {r:0, e:.7});
  for (const z of [-1.9, -1.45]) { m.cil(-2.2, y+.3, z, .035, .75, METAL, {n:8}); m.cil(-2.5, y+.3, z, .035, .55, METAL, {n:8}); m.caja(-2.35, y+1.0, z, .34, .05, .05, METAL); }
  for (let i = 0; i < 14; i++){ const a = i/14*6.283; m.bola(-5.5 + Math.cos(a)*.42, y+.45, -.9 + Math.sin(a)*.42, .15, i % 2 ? '#ffffff' : '#e8473f', {n:8}); }
  m.bola(-3.4, y+.52, -2.1, .24, '#F2C94C', {n:12});
  for (const x of [-6.9, -1.9]){ m.cil(x, y, 1.1, .04, 1.9, METAL, {n:8}); m.cil(x, y+1.85, 1.1, .85, .24, x < -4 ? '#e8473f' : '#2F80ED', {rt:.05, n:16}); }
  const jardinera = (x, z, w, d) => { m.caja(x, y, z, w, .42, d, '#4b4b4e', {r:.03}); const n = Math.round(Math.max(w, d) / .28); for (let i = 0; i < n; i++){ const f = (i + .5) / n - .5; m.bola(x + (w > d ? f*w : 0), y+.5 + azar(i+x)*.1, z + (d > w ? f*d : 0), .19 + azar(i*3+z)*.08, i % 3 ? '#4a664c' : '#5f7a55', {n:7}); } };
  jardinera(-7.45, 0, .5, 8.6); jardinera(-4.6, -4.5, 5, .5); jardinera(-1.2, 1.5, .5, 4);
  S.planta.push({x:-6.9, z:.9, ry:-Math.PI/2, pose:'regar'});
  S.paseo.push({x:-1.3, z:-3.2, ry:.6, pose:'pie'}, {x:-4, z:.9, ry:0, pose:'estirar'});
  // instalaciones: placas solares, climatizadoras y la caseta del ascensor
  for (let i = 0; i < 4; i++){ const x = .9 + i*1.75; m.caja(x, y+.04, -4.45, 1.5, .28, .08, '#c4c8cc', {r:0}); m.caja(x, y+.3, -4.45, 1.55, .05, .75, '#1f3148', {r:0, e:-.6}); }
  m.caja(ASC.x, y, ASC.z-.3, 1.9, 2.4, 1.5, '#cfcac1', {r:.03}); m.caja(ASC.x, y, ASC.z+.47, 1.1, 2, .04, '#54585f', {r:0, e:-.4});
  for (const x of [-4.6, -3.2]){ m.caja(x, y, -3.6, 1.1, .6, .8, '#b8bcc0', {r:.04}); m.cil(x, y+.6, -3.6, .26, .06, '#54585f', {n:12}); }
  letras(m, 0, y+1.18, D/2-.06, .14, noche);
  Z.push({z:'pista', x:3.6, y:y+2.9, zz:0, n:'Azotea', x0:0, x1:8, z0:-4, z1:4});
  return {S, Z};
}
/* Planta cerrada: muro cortina de vidrio con montantes finos, forjados de hormigón claro, pilares de piedra y lamas verticales */
const PIEDRA = '#d6d2ca', PIEDRA2 = '#b9b4ab', BRONCE = '#3b3a3d', VIDRIO = '#3e5366', ALU = '#c4c8cc';
function fachada(m, y, color, noche, n){
  const h = FH - .3, baja = n === 0, k = Math.round(y * 3);
  m.caja(0, y-.3, 0, W+.5, .26, D+.5, PIEDRA, {r:.03}); m.caja(0, y-.04, 0, W+.34, .05, D+.34, ALU, {r:0, e:-.25});
  m.caja(0, y, 0, W-.7, h, D-.7, '#2a2f38', {r:0});
  const luz = i => noche && azar(k*7 + i) > .45;
  const pano = (x, z, w, d, i) => { const on = luz(i); m.caja(x, y+.04, z, w, h-.08, d, on ? (azar(i+k) > .5 ? '#f3d9a6' : '#e6eefb') : VIDRIO, {r:0, e:on ? .85 : -.75}); };
  for (let i = 0; i < 14; i++){ const x = -7.15 + i*1.1; if (baja && i > 4 && i < 9) continue; pano(x, D/2-.3, 1.06, .04, i); m.caja(x-.55, y, D/2-.25, .045, h, .07, BRONCE, {r:0}); }
  for (let i = 0; i < 8; i++){ const z = -4.1 + i*1.17; pano(W/2-.3, z, .04, 1.13, i+20); m.caja(W/2-.25, y, z-.585, .07, h, .045, BRONCE, {r:0}); }
  m.caja(0, y+h-.55, D/2-.25, W-.7, .045, .06, BRONCE, {r:0}); m.caja(W/2-.25, y+h-.55, 0, .06, .045, D-.7, BRONCE, {r:0});
  // pilares de esquina y lamas de aluminio que dan sombra
  for (const [x, z] of [[-W/2+.25, D/2-.25], [W/2-.25, D/2-.25], [W/2-.25, -D/2+.25]]) m.caja(x, y-.04, z, .5, h+.04, .5, PIEDRA, {r:.03});
  if (!baja){ for (let i = 0; i < 6; i++) m.caja(-5.5 + i*2.2, y, D/2-.02, .07, h, .34, ALU, {r:0, e:-.2}); for (let i = 0; i < 3; i++) m.caja(W/2-.02, y, -2.34 + i*2.34, .34, h, .07, ALU, {r:0, e:-.2}); }
  else {
    m.caja(0, y, D/2-.34, 4.4, h-.2, .04, noche ? '#f6dfae' : '#6d8598', {r:0, e:noche ? .9 : -.6});
    for (const x of [-2.2, -.75, 0, .75, 2.2]) m.caja(x, y, D/2-.28, .06, h-.2, .08, BRONCE, {r:0});
    m.caja(0, y+2.55, D/2+.65, 5.2, .12, 1.9, BRONCE, {r:.02}); m.caja(0, y+2.56, D/2+1.61, 5.1, .06, .02, '#e9e2cf', {r:0, e:noche ? 1 : .2});
    for (const s of [-2.45, 2.45]) m.cil(s, y-.3, D/2+1.45, .045, 2.85, ALU, {n:8, e:-.3});
    letras(m, 0, y+2.72, D/2+1.55, .085, noche);
    m.caja(0, y-.3, D/2+1, 5.4, .1, 1.6, PIEDRA2, {r:.01}); m.caja(0, y-.3, D/2+1.95, 6, .05, .4, PIEDRA2, {r:0});
    for (const x of [-6, -4.4, 4.4, 6]){ m.caja(x, y-.3, D/2+.75, 1.3, .45, .55, BRONCE, {r:.04}); for (let i = 0; i < 5; i++) m.bola(x - .44 + i*.22, y+.24, D/2+.75 + (azar(i+x)-.5)*.2, .2, i % 2 ? '#47614a' : '#56704f', {n:7, sy:.8}); }
  }
  // el color de cada planta: franja en el forjado, estores en algunas ventanas y jardineras con flores
  m.caja(0, y+h+.04, D/2+.262, W+.5, .1, .02, color, {r:0, e:.3}).caja(W/2+.262, y+h+.04, 0, .02, .1, D+.5, color, {r:0, e:.3});
  for (let i = 0; i < 14; i++){ if (azar(k*3+i) < .7 || (baja && i > 4 && i < 9)) continue; m.caja(-7.15 + i*1.1, y+h-.62, D/2-.265, .98, .55, .02, mezcla(color, '#ffffff', .25), {r:0, e:noche ? .5 : .1}); }
  if (!baja) for (const x of [-4.4, 0, 4.4]){ m.caja(x, y+.02, D/2+.12, 1.7, .2, .26, '#f1ece2', {r:.03}); for (let i = 0; i < 8; i++) m.bola(x - .7 + i*.2, y+.3, D/2+.14, .13, i % 3 ? (i % 2 ? '#4f9a45' : '#6cb34f') : ['#e8473f', '#F2C94C', '#F2A7C3'][(i + n) % 3], {n:6}); }
}
/* AXIS en letras finas de bloques, centrado en (x, y, z) */
function letras(m, cx, y, z, s, noche){
  const L = {A:['010','101','111','101','101'], X:['101','101','010','101','101'], I:['111','010','010','010','111'], S:['111','100','111','001','111']};
  let x = cx - s*7.5;
  for (const c of 'AXIS'){ L[c].forEach((f, j) => [...f].forEach((b, i) => { if (b === '1') m.caja(x + i*s, y + (4-j)*s, z, s, s, .04, '#eceff2', {r:0, e:noche ? 1 : .15}); })); x += s*4; }
}
function azar(n){ const x = Math.sin(n * 127.1 + 311.7) * 43758.5453; return x - Math.floor(x); } // siempre la misma ciudad
function arbol(m, x, z, s, noche){
  m.cil(x, -.32, z, .09*s, 1.15*s, '#6b5443', {n:6, rt:.05*s});
  const V = noche ? ['#22382c', '#2a4233', '#1d3128'] : ['#4f9a45', '#6cb34f', '#3d8244'];
  for (let i = 0; i < 7; i++){ const a = azar(x*5+z+i)*6.3, r = i ? .42*s*azar(x+i*7) + .14*s : 0; m.bola(x + Math.cos(a)*r, -.32 + (1.3 + azar(z+i*3)*.75)*s, z + Math.sin(a)*r, (.34 + azar(i+x)*.18)*s, V[i % 3], {n:7, sy:.85}); }
}
/* Un edificio del fondo: torre de vidrio o bloque de piedra con ventanas */
function torre(m, x, z, w, d, plantas, col, noche, k){
  const h = plantas * 1.5 + .6, y = -.34, vidrio = azar(k+1) > .55;
  const on = i => noche && azar(k*31 + i) > .66;
  if (vidrio){
    const tono = ['#2f6f9e', '#3f7f8f', '#3a5f94', '#5b86a8'][k % 4];
    m.caja(x, y, z, w, h, d, noche ? '#1b2536' : tono, {r:0, e:noche ? 0 : -.7});
    for (let p = 0; p <= plantas; p++) m.caja(x, y + p*1.5 + .55, z, w+.04, .07, d+.04, noche ? '#2b3448' : '#aab2ba', {r:0});
    for (let i = 1; i < 4; i++){ m.caja(x - w/2 + i*w/4, y, z + d/2 + .01, .05, h, .02, '#2e343d', {r:0}); m.caja(x + w/2 + .01, y, z - d/2 + i*d/4, .02, h, .05, '#2e343d', {r:0}); }
    if (noche) for (let p = 0; p < plantas; p++) for (let i = 0; i < 4; i++){ if (on(p*7+i)) m.caja(x - w/2 + (i+.5)*w/4, y+.65 + p*1.5, z + d/2 + .02, w/4*.85, 1.2, .02, '#f0d59c', {r:0, e:.9}); if (on(p*11+i+3)) m.caja(x + w/2 + .02, y+.65 + p*1.5, z - d/2 + (i+.5)*d/4, .02, 1.2, d/4*.85, '#d9e6fa', {r:0, e:.75}); }
  } else {
    m.caja(x, y, z, w, h, d, noche ? mezcla(col, '#10151f', .62) : col, {r:0});
    for (let p = 0; p < plantas; p++){ const vy = y + .9 + p*1.5, nx = Math.max(2, Math.floor(w / 1.1)), nz = Math.max(2, Math.floor(d / 1.1));
      for (let i = 0; i < nx; i++) m.caja(x - w/2 + (i+.5)*w/nx, vy, z + d/2 + .01, w/nx*.45, .8, .02, on(p*7+i) ? '#f0d59c' : noche ? '#1c2434' : '#33414f', {r:0, e:on(p*7+i) ? .9 : noche ? 0 : -.6});
      for (let i = 0; i < nz; i++) m.caja(x + w/2 + .01, vy, z - d/2 + (i+.5)*d/nz, .02, .8, d/nz*.45, on(p*13+i) ? '#f0d59c' : noche ? '#171e2c' : '#2b3743', {r:0, e:on(p*13+i) ? .85 : noche ? 0 : -.5}); }
    m.caja(x, y+h, z, w+.18, .16, d+.18, mezcla(col, '#ffffff', .25), {r:0});
  }
  m.caja(x, y, z, w+.2, .8, d+.2, '#585b61', {r:0});
  const toldo = ['#d9493f', '#2a9d8f', '#e9a13b', '#3b6fd4'][k % 4];
  m.caja(x, y+.8, z + d/2 + .3, w*.86, .09, .55, toldo, {r:0}).caja(x + w/2 + .3, y+.8, z, .55, .09, d*.86, toldo, {r:0});
  m.caja(x, y+.08, z + d/2 + .11, w*.7, .62, .02, noche ? '#ffdd9a' : '#bfe3f5', {r:0, e:noche ? .95 : -.4});
  m.caja(x, y+h, z, w-.25, .12, d-.25, '#6f7278', {r:0});
  m.caja(x - w*.18, y+h+.12, z - d*.12, w*.34, .5, d*.3, '#9a9da2', {r:0});
  if (azar(k+3) > .72){ m.cil(x + w*.22, y+h, z - d*.2, .03, 2.2, ALU, {n:5}); m.bola(x + w*.22, y+h+2.25, z - d*.2, .07, '#d9564a', {e:1, n:6}); }
}
const CALLES_Z = [9.6, -14], CALLES_X = [-14.5, 15.5];
function entorno(m, noche){
  const cesped = noche ? '#1f3a2a' : '#6cab52', acera = noche ? '#3e434f' : '#b9b7b1', asfalto = noche ? '#1c2028' : '#4a4d52', linea = '#d8d6cc';
  m.caja(0, -.82, 0, 240, .46, 240, noche ? '#252a34' : '#a3a29e', {r:0});
  m.caja(0, -.37, -2.2, 26.5, .02, 21, acera, {r:0});
  m.caja(0, -.34, 0, W+3, .04, D+3, noche ? '#4a4f5a' : '#cbc8c1', {r:0});
  for (let x = -9; x <= 9; x += 1.5) m.caja(x, -.3, 6.3, .02, .004, 2.6, '#aeaba4', {r:0});
  for (const z of CALLES_Z){ m.caja(0, -.36, z, 200, .03, 3.2, asfalto, {r:0}); for (const s of [-2, 2]){ m.caja(0, -.36, z+s, 200, .045, .8, acera, {r:0}); m.caja(0, -.35, z+s*.81, 200, .05, .08, '#d3d0c9', {r:0}); }
    for (let x = -60; x <= 60; x += 2.4) if (!CALLES_X.some(c => Math.abs(c - x) < 2.6)) m.caja(x, -.33, z, .9, .006, .07, linea, {r:0}); }
  for (const x of CALLES_X){ m.caja(x, -.355, 0, 3.2, .03, 200, asfalto, {r:0});
    for (let z = -60; z <= 60; z += 2.4) if (!CALLES_Z.some(c => Math.abs(c - z) < 2.6)) m.caja(x, -.323, z, .07, .006, .9, linea, {r:0});
    for (const z of CALLES_Z) for (let i = -3; i <= 3; i++) m.caja(x + i*.42, -.322, z + (z > 0 ? -2.3 : 2.3), .2, .006, 1, '#e4e3de', {r:0}); }
  // plaza delante: césped en parterres, lámina de agua, bancos y arbolado en hilera
  m.caja(0, -.355, 18.5, 26, .03, 12.5, acera, {r:0});
  for (const x of [-7.6, 7.6]) m.caja(x, -.34, 19, 9.6, .03, 9.5, cesped, {r:0});
  m.caja(0, -.34, 18.6, 3.2, .06, 8, '#c9c6bf', {r:0}); m.caja(0, -.3, 18.6, 2.7, .03, 7.5, '#2f9fd0', {r:0, e:-.6});
  for (const x of [-11, -8, -5, 5, 8, 11]) for (const z of [14.6, 23]) arbol(m, x, z, .95 + azar(x*z)*.2, noche);
  for (const x of [-2.5, 2.5]) for (const z of [16, 19, 22]){ m.caja(x, -.33, z, .42, .28, 1.3, '#8a7259', {r:.02}); m.caja(x, -.33, z, .46, .06, 1.36, '#3b3a3d', {r:0}); }
  for (const [x, z, s] of [[-11.4,-9,1.1], [-11.6,-4.5,1], [-11.4,0,1.05], [-11.6,4.5,1], [11.9,-8,1], [12,-2.5,1.05], [11.8,3,.95], [-6,-9.8,1], [-1,-10,1.1], [4,-9.8,1], [9,-9.6,.95]]) arbol(m, x, z, s, noche);
  for (const x of [-9.4, -6.6, 6.6, 9.4]){ m.caja(x, -.33, 15.6, 2, .22, 1, '#8a5a3c', {r:.04}); for (let i = 0; i < 14; i++) m.bola(x - .85 + (i % 7)*.28, -.04, 15.35 + Math.floor(i / 7)*.45, .12, ['#e8473f', '#F2C94C', '#F2A7C3', '#ffffff', '#9B51E0'][(i + Math.round(x + 20)) % 5], {n:6}); }
  for (const x of [-11, -5.5, 5.5, 11]){ m.cil(x, -.32, 7.4, .035, 3, BRONCE, {n:6}); m.caja(x, 2.66, 7.62, .14, .06, .55, BRONCE, {r:0}); m.caja(x, 2.63, 7.82, .12, .03, .2, '#ffe9bd', {r:0, e:noche ? 1 : .15}); if (noche) m.cil(x, -.31, 7.8, 1.1, .005, '#5d5642', {n:16}); }
  const COL = ['#efd9b4', '#d9835f', '#8fb8c9', '#f1ece2', '#c96a52', '#e9c46a', '#9fb89a'];
  let k = 0;
  for (let gx = -8; gx <= 8; gx++) for (let gz = -8; gz <= 8; gz++){
    const x = gx*8.4 + (azar(gx*13+gz) - .5)*1.4, z = gz*8.4 + (azar(gz*29+gx) - .5)*1.4; k++;
    if (x > -19 && x < 20 && z > -18 && z < 27) continue;
    if (CALLES_X.some(c => Math.abs(c - x) < 5) || CALLES_Z.some(c => Math.abs(c - z) < 5)) continue;
    if (Math.hypot(x, z) > 72) continue;
    const fondo = (x < -18 && z < 8) || (z < -18 && x < 20), r = azar(k*5);
    if (!fondo && r < .3){ m.caja(x, -.35, z, 6.5, .03, 6.5, cesped, {r:0}); for (let i = 0; i < 4; i++) arbol(m, x + (azar(k+i)-.5)*5, z + (azar(k+i+9)-.5)*5, .7 + azar(k+i+3)*.45, noche); continue; }
    torre(m, x, z, 3.6 + azar(k*11)*2.4, 3.6 + azar(k*13)*2.4, fondo ? 3 + Math.floor(r*r*12) : 1 + Math.floor(r*1.6), COL[Math.floor(azar(k*7) * COL.length)], noche, k);
  }
}
/* Coches que dan vueltas por las calles */
let COCHES = null;
function coches(){
  if (COCHES) return COCHES;
  return COCHES = ['#e8473f', '#2F80ED', '#F2C94C', '#eef1f6', '#2BD47D', '#9B51E0', '#343b52', '#ff8a4c'].map((c, i) => {
    const m = new Malla().caja(0, .14, 0, 1.7, .42, .9, c, {r:.14}).caja(-.1, .52, 0, .95, .38, .82, '#cfe8ff', {r:.14}).caja(-.1, .86, 0, .8, .07, .84, c, {r:.03}).caja(.86, .3, 0, .02, .12, .6, '#fff3c4', {r:0, e:1}).caja(-.86, .3, 0, .02, .12, .6, '#ff5b4a', {r:0, e:.8});
    for (const x of [-.55, .55]) for (const z of [-.45, .45]) m.bola(x, .17, z, .19, '#171a24', {n:8});
    const enZ = i < 5, via = enZ ? CALLES_Z[i % 2] : CALLES_X[i % 2], sent = i % 4 < 2 ? 1 : -1;
    return {g:sube(m), enZ, via:via + sent*.75, sent, vel:3 + (i % 3)*1.1, off:i*23};
  });
}
function matCoche(c, t){
  const p = ((c.off + t * c.vel) % 100) - 50, s = p * c.sent;
  return c.enZ ? M.mul(M.t(s, -.33, c.via), M.ry(c.sent > 0 ? 0 : Math.PI)) : M.mul(M.t(c.via, -.33, s), M.ry(c.sent > 0 ? -Math.PI/2 : Math.PI/2));
}

/* ---------- Personajes: las personas de siempre, en bloques (pelo, piel y ropa de cada uno) ---------- */
const MALLAS = {};
function piezas(color, L){
  const clave = color + '|' + L.skin + L.hair + L.st;
  if (MALLAS[clave]) return MALLAS[clave];
  const st = L.st, piel = L.skin, pelo = L.hair, sombraP = mezcla(piel, '#000000', .14), ref = L.ref, gym = st === 'gym';
  const camisa = ref ? '#f4d13d' : color, pant = L.pants, zap = gym ? '#f4f5f7' : '#2b2430';
  const torso = new Malla().caja(0, 0, 0, .46, .46, .27, camisa, {r:.05}).caja(0, 0, 0, .47, .07, .28, gym ? '#141519' : '#2b2430', {r:.01}).caja(0, .44, 0, .16, .06, .15, sombraP, {r:.01});
  if (ref) for (const x of [-.14, 0, .14]) torso.caja(x, .07, .136, .05, .37, .006, '#17181c', {r:0}).caja(x, .07, -.136, .05, .37, .006, '#17181c', {r:0});
  else if (gym) torso.caja(-.1, .3, .137, .09, .07, .006, '#ffffff', {r:0}).caja(0, .41, .137, .2, .05, .006, piel, {r:0});
  else torso.caja(0, .4, .137, .14, .06, .006, mezcla(camisa, '#ffffff', .55), {r:0});
  const cabeza = ojos => { const m = new Malla().caja(0, 0, 0, .44, .44, .42, piel, {r:.07});
    if (ojos) for (const x of [-.095, .095]) m.caja(x, .18, .212, .075, .065, .006, '#ffffff', {r:0}).caja(x + (x < 0 ? .014 : -.014), .18, .217, .04, .06, .006, '#2a1f1a', {r:0});
    else for (const x of [-.095, .095]) m.caja(x, .19, .213, .085, .018, .006, '#5a3b30', {r:0});
    m.caja(0, .085, .212, .11, .025, .006, '#9c4a3a', {r:0}).caja(0, .13, .22, .05, .045, .025, sombraP, {r:.008});
    for (const x of [-.23, .23]) m.caja(x, .15, 0, .04, .1, .09, sombraP, {r:.012});
    const tapa = () => m.caja(0, .37, -.01, .48, .12, .46, pelo, {r:.05}).caja(0, .1, -.2, .47, .32, .08, pelo, {r:.03}).caja(-.215, .24, -.05, .05, .16, .3, pelo, {r:.015}).caja(.215, .24, -.05, .05, .16, .3, pelo, {r:.015});
    if (st === 'gorra'){ tapa(); m.caja(0, .36, 0, .49, .14, .47, color, {r:.07}).caja(0, .36, .28, .34, .04, .2, mezcla(color, '#000000', .35), {r:.015}); }
    else if (st === 'rizos'){ tapa(); for (let i = 0; i < 16; i++){ const a = i / 16 * 6.283; m.bola(Math.cos(a)*.19, .43 + (i % 3)*.02, Math.sin(a)*.17 - .02, .1, pelo, {n:8}); } m.bola(0, .5, -.02, .15, pelo, {n:8}); }
    else { tapa(); m.caja(.07, .38, .2, .3, .09, .05, pelo, {r:.02});
      if (st === 'melena') m.caja(0, -.1, -.19, .5, .5, .11, pelo, {r:.05}).caja(-.235, -.04, -.04, .07, .42, .24, pelo, {r:.025}).caja(.235, -.04, -.04, .07, .42, .24, pelo, {r:.025});
      if (st === 'coleta') m.caja(0, .05, -.31, .14, .34, .13, pelo, {r:.06}).caja(0, .33, -.25, .1, .08, .08, color, {r:.02});
      if (st === 'mono') m.bola(0, .56, -.06, .12, pelo, {n:10});
      if (st === 'barba') m.caja(0, -.01, .12, .42, .12, .21, pelo, {r:.04}).caja(0, .115, .217, .17, .03, .012, pelo, {r:0});
      if (gym) m.caja(0, .48, .03, .38, .06, .36, pelo, {r:.03}).caja(0, -.005, .14, .34, .06, .16, mezcla(piel, pelo, .45), {r:.02}); }
    return m; };
  const brazo = new Malla().caja(0, -.17, 0, .13, .2, .15, camisa, {r:.03}).caja(0, -.39, 0, .115, .23, .13, piel, {r:.03}).caja(0, -.45, 0, .125, .07, .14, sombraP, {r:.025});
  if (gym) brazo.caja(0, -.36, 0, .13, .05, .145, color, {r:.008});
  const pierna = new Malla().caja(0, -.34, 0, .19, .36, .21, pant, {r:.03}).caja(0, -.42, .035, .2, .1, .28, zap, {r:.035});
  if (gym) pierna.caja(.1, -.33, 0, .006, .33, .05, '#c9ccd3', {r:0}).caja(0, -.42, .035, .21, .03, .29, '#9aa0ac', {r:0});
  return MALLAS[clave] = {torso:sube(torso), cab:sube(cabeza(true)), dor:sube(cabeza(false)), brazo:sube(brazo), pierna:sube(pierna)};
}
/* Matrices de cada pieza según lo que está haciendo */
function figura(a, t){
  const p = a.pose, f = t * 1 + a.seed;
  let y = 0, inc = 0, torsoY = .36, bi = [0, 0, .12], bd = [0, 0, -.12], pi = 0, pd = 0, cab = 0, cabY = 0, gira = 0;
  if (a.anda){ const s = Math.sin(t * 9 + a.seed); pi = s * .65; pd = -s * .65; bi[0] = -s * .55; bd[0] = s * .55; y = Math.abs(Math.cos(t * 9 + a.seed)) * .05; }
  else if (p === 'teclear'){ bi[0] = -1.25 + Math.sin(f*14)*.1; bd[0] = -1.25 + Math.sin(f*14 + 2)*.1; pi = pd = -1.45; cab = .12; cabY = Math.sin(f*.7)*.12; }
  else if (p === 'comer'){ pi = pd = -1.45; bd[0] = -1.3 - Math.max(0, Math.sin(f*3))*.8; bi[0] = -.8; cab = .1 + Math.max(0, Math.sin(f*3))*.1; }
  else if (p === 'charlar'){ pi = pd = -1.45; bd[0] = -.9 + Math.sin(f*4)*.35; bi[0] = -.4; cabY = Math.sin(f*1.3)*.35; }
  else if (p === 'sofa'){ pi = pd = -1.4; bi[0] = bd[0] = -.35; inc = -.14; cabY = Math.sin(f*.5)*.25; }
  else if (p === 'cocinar'){ bd[0] = -1.1 + Math.sin(f*6)*.2; bd[2] = -.1 + Math.cos(f*6)*.2; bi[0] = -.9; cab = .18; }
  else if (p === 'beber'){ bd[0] = -1.5 - Math.max(0, Math.sin(f*1.6))*.9; cab = -.1 * Math.max(0, Math.sin(f*1.6)); }
  else if (p === 'regar'){ bd[0] = -1.15 + Math.sin(f*2)*.15; inc = .14; cab = .2; }
  else if (p === 'correr'){ const s = Math.sin(t*13); pi = s*.9; pd = -s*.9; bi[0] = -s*.9 - .3; bd[0] = s*.9 - .3; y = Math.abs(Math.cos(t*13))*.09; inc = .16; }
  else if (p === 'pesas'){ const k = (Math.sin(f*2.6) + 1) / 2; bi = [-.15 - k*2.85, 0, .2]; bd = [-.15 - k*2.85, 0, -.2]; }
  else if (p === 'sentadilla'){ const k = (Math.sin(f*2.2) + 1) / 2; y = -k*.16; pi = pd = -k*.9; bi[0] = bd[0] = -1.5; inc = k*.25; }
  else if (p === 'arbitrar'){ const k = Math.floor(f / 2.4) % 3; if (k === 0) bd[0] = -3.05; else if (k === 1){ bi[2] = 1.5; bd[2] = -1.5; } else bd[0] = -1.6; gira = Math.sin(f*.8)*.5; }
  else if (p === 'estirar'){ const k = Math.sin(f*1.4); bi = [-2.9, 0, .25 + k*.2]; bd = [-2.9, 0, -.25 + k*.2]; inc = 0; }
  else if (p === 'saludar'){ bd = [-2.8, 0, -.35 + Math.sin(t*11)*.35]; cabY = 0; }
  else if (p === 'celebrar'){ y = Math.abs(Math.sin(t*6))*.3; bi = [-2.9, 0, .35]; bd = [-2.9, 0, -.35]; }
  else { torsoY += Math.sin(f*2.2)*.008; cabY = Math.sin(f*.6)*.3; }
  return {y, inc, torsoY, bi, bd, pi, pd, cab, cabY, gira};
}
function partesDe(a, t){
  const g = figura(a, t), P = piezas(a.color, a.look), out = [];
  let raiz = M.mul(M.t(a.x, a.y, a.z), M.ry(a.ry));
  if (!a.anda && a.pose === 'dormir') raiz = M.mul(M.mul(M.t(a.x, a.y + .18, a.z + .32), M.ry(0)), M.rx(-Math.PI / 2));
  else raiz = M.mul(raiz, M.mul(M.t(0, g.y + (!a.anda && a.asiento ? a.asiento - .36 : 0), 0), M.ry(g.gira)));
  const tor = M.mul(M.mul(raiz, M.t(0, g.torsoY + .06, 0)), M.rx(g.inc));
  out.push([P.torso, tor]);
  out.push([!a.anda && a.pose === 'dormir' ? P.dor : P.cab, M.mul(M.mul(M.mul(tor, M.t(0, .49, 0)), M.ry(g.cabY)), M.rx(g.cab))]);
  for (const [s, ang] of [[-1, g.bi], [1, g.bd]]) out.push([P.brazo, M.mul(M.mul(M.mul(tor, M.t(s*.3, .43, 0)), M.rz(s * Math.abs(ang[2]))), M.rx(ang[0]))]);
  for (const [s, ang] of [[-1, g.pi], [1, g.pd]]) out.push([P.pierna, M.mul(M.mul(raiz, M.t(s*.115, .42, 0)), M.rx(ang))]);
  return out;
}

/* ---------- El carrito en el edificio: cada cosa es un holograma hasta que la compras ---------- */
const MODELOS = {};
function dibujaCosa(m, ico){
  const N = '#23262e', G = '#c3cad8', B = '#eef1f6';
  if (ico === '🎥'){ m.caja(0, .75, 0, .8, .5, .45, N, {r:.08}).caja(.52, .88, 0, .3, .26, .26, G, {r:.1}).bola(.7, 1.01, 0, .1, '#56CCF2', {e:.6}).bola(-.2, 1.4, 0, .17, N).bola(.2, 1.4, 0, .17, N).cil(0, 0, 0, .05, .75, G); for (const a of [0, 2.1, 4.2]) m.caja(Math.sin(a)*.25, 0, Math.cos(a)*.25, .12, .08, .12, N); }
  else if (ico === '💻'){ mesa(m, 0, 0, 0, 1.3, .7, B, .72); m.caja(0, .72, .05, .72, .04, .46, G, {r:.02}).caja(0, .76, -.2, .72, .46, .04, G, {r:.02}).caja(0, .79, -.175, .64, .39, .01, '#56CCF2', {r:0, e:.8}); }
  else if (ico === '📱'){ m.cil(0, 0, 0, .35, .12, N).caja(0, .3, 0, .55, 1.1, .08, N, {r:.04}).caja(0, .36, .045, .47, .97, .01, '#56CCF2', {r:0, e:.8}); }
  else if (ico === '🛋️'){ sofa(m, 0, 0, 0, 1.9, '#e8794f'); }
  else if (ico === '📺'){ m.caja(0, 0, 0, 1.5, .4, .4, '#8a5a3c', {r:.05}).caja(0, .5, 0, 1.6, .92, .08, N, {r:.03}).caja(0, .55, .045, 1.5, .82, .01, '#4a7bff', {r:0, e:.7}); }
  else if (ico === '🏋️'){ m.caja(0, 0, 0, 1.6, .06, .9, '#3a4358', {r:.02}); for (const x of [-.55, .55]) m.cil(x, 0, -.25, .04, 1.3, G); m.caja(0, 1.2, -.25, 1.7, .06, .06, G); for (const x of [-.8, .8]) m.caja(x, .98, -.25, .12, .5, .5, '#e8473f', {r:.12}); m.caja(0, .06, .15, .45, .35, .9, N, {r:.08}); }
  else if (ico === '☕'){ m.caja(0, 0, 0, .9, .8, .6, '#9a6b3f', {r:.04}).caja(-.1, .8, 0, .5, .6, .4, '#e8473f', {r:.1}).caja(-.1, 1.12, .22, .2, .08, .08, G).cil(-.1, .8, .26, .08, .15, B).cil(.28, .8, .1, .09, .18, B); }
  else if (ico === '🚲'){ for (const x of [-.55, .55]){ for (let i = 0; i < 16; i++){ const a = i/16*6.283; m.bola(x + Math.cos(a)*.38, .42 + Math.sin(a)*.38, 0, .05, N, {n:6}); } m.bola(x, .42, 0, .07, G, {n:8}); } m.caja(0, .5, 0, 1.0, .07, .07, '#2F80ED').caja(-.2, .48, 0, .07, .45, .07, '#2F80ED').caja(.45, .45, 0, .07, .62, .07, '#2F80ED').caja(-.2, .9, 0, .28, .07, .14, N).caja(.5, 1.05, 0, .1, .06, .46, N); }
  else if (ico === '🚗'){ m.caja(0, .22, 0, 2.3, .5, 1.15, '#e8473f', {r:.18}).caja(-.15, .68, 0, 1.25, .48, 1.05, '#bfe3f5', {r:.2}).caja(-.15, 1.12, 0, 1.05, .09, 1.07, '#e8473f', {r:.03}); for (const x of [-.72, .72]) for (const z of [-.56, .56]) m.bola(x, .24, z, .25, N, {n:10}); m.caja(1.16, .42, 0, .02, .14, .8, '#fff3c4', {r:0, e:1}); }
  else if (ico === '🎮'){ m.cil(0, 0, 0, .3, .55, B).caja(0, .6, 0, 1.0, .42, .25, '#343b52', {r:.18}).bola(-.28, .82, .14, .08, N).bola(.22, .86, .14, .05, '#e8473f', {e:.8}).bola(.34, .76, .14, .05, '#2BD47D', {e:.8}); }
  else if (ico === '🪴'){ planta(m, 0, 0, 0, 1.4); }
  else if (ico === '📈'){ m.caja(0, 0, 0, 1.4, .1, .7, N, {r:.03}); [.35, .6, .85, 1.25].forEach((h, i) => m.caja(-.48 + i*.32, .1, 0, .22, h, .3, ['#2F80ED', '#56CCF2', '#2BD47D', '#2bb673'][i], {r:.03, e:.25})); }
  else if (ico === '🌍'){ m.cil(0, 0, 0, .35, .15, '#9a6b3f').cil(0, .15, 0, .04, .4, G).bola(0, 1.05, 0, .55, '#2f8fd0', {n:18}); for (const [a, b, r] of [[.2, .3, .24], [2.3, -.1, .2], [4.1, .5, .17], [5.2, -.4, .22]]) m.bola(Math.cos(b)*Math.cos(a)*.4, 1.05 + Math.sin(b)*.4, Math.cos(b)*Math.sin(a)*.4, r, '#55b877'); }
  else if (ico === '🏦'){ m.caja(0, 0, 0, 1.1, 1.1, .8, '#8b93a7', {r:.1}).caja(0, .1, .41, .85, .85, .02, G).cil(0, .5, .44, .12, .06, N).caja(0, .72, .43, .5, .07, .05, N).caja(.25, .3, .43, .07, .25, .05, '#F2C94C'); }
  else if (ico === '🏢'){ m.caja(0, 0, 0, .9, 1.9, .9, '#3a5f94', {r:.04, e:-.6}); for (let j = 0; j < 5; j++) m.caja(0, .25 + j*.33, 0, .93, .05, .93, B); m.caja(0, 1.9, 0, .5, .2, .5, G); }
  else if (ico === '🪙'){ for (let i = 0; i < 6; i++) m.cil((i % 2)*.05, i*.13, 0, .42, .11, '#F2C94C', {n:22, e:.15}); m.bola(0, 1.15, 0, .3, '#e9a800', {sy:1, e:.2}); }
  else if (ico === '🏠'){ m.caja(0, 0, 0, 1.6, .9, 1.2, B, {r:.04}).caja(0, .9, 0, 1.8, .18, 1.4, '#d9493f').caja(0, 1.08, 0, 1.3, .18, 1.0, '#d9493f').caja(0, 1.26, 0, .8, .18, .6, '#d9493f').caja(0, 0, .61, .3, .55, .02, '#9a6b3f').caja(-.5, .3, .61, .3, .3, .02, '#56CCF2', {r:0, e:.6}).caja(.5, .3, .61, .3, .3, .02, '#56CCF2', {r:0, e:.6}); }
  else if (ico === '🚀'){ m.cil(0, .35, 0, .32, 1.0, B).cil(0, 1.35, 0, .32, .55, '#e8473f', {rt:.01}).bola(0, 1.05, .31, .12, '#56CCF2', {e:.7}); for (const a of [0, 2.09, 4.19]) m.caja(Math.sin(a)*.38, .25, Math.cos(a)*.38, .14, .45, .14, '#e8473f'); m.cil(0, .05, 0, .12, .3, '#ffae42', {rt:.24, e:1}); }
  else if (ico === '🎓'){ m.caja(0, 0, 0, 1.3, 1.5, .4, '#9a6b3f', {r:.03}); for (let j = 0; j < 3; j++) for (let i = 0; i < 7; i++) m.caja(-.5 + i*.165, .12 + j*.47, .18, .11, .34 - (i*j % 3)*.04, .1, ['#e8473f', '#2F80ED', '#F2C94C', '#2BD47D', '#9B51E0'][(i + j*2) % 5], {r:0}); }
  else { m.caja(0, 0, 0, .9, .75, .9, '#9B51E0', {r:.05}).caja(0, 0, 0, .18, .77, .92, '#F2C94C', {r:.01}).caja(0, 0, 0, .92, .77, .18, '#F2C94C', {r:.01}).caja(0, .75, 0, 1.0, .12, 1.0, '#8a45cc', {r:.03}).bola(-.13, .97, 0, .14, '#F2C94C').bola(.13, .97, 0, .14, '#F2C94C'); }
}
const modelo = ico => MODELOS[ico] || (MODELOS[ico] = (() => { const m = new Malla(); dibujaCosa(m, ico); return sube(m); })());
let PEANA = null;
const peana = () => PEANA || (PEANA = sube((() => { const m = new Malla(); for (let i = 0; i < 40; i++){ const a = i/40*6.283; m.caja(Math.cos(a)*.95, .02, Math.sin(a)*.95, .09, .03, .09, '#56CCF2', {r:0, e:1}); } return m; })()));
/* Dónde va cada cosa: en la planta abierta, en su rincón; con el edificio entero, las de dentro flotan junto a su planta */
const SITIOS = {calle:[[5.6, 7.3], [9.6, 4.8], [1.8, 7.4], [-2.2, 7.4], [10.4, 1.4], [-6, 7.3]], azotea:[[-1.6, -2.6], [2.4, -1.6], [5.6, 1], [-1.8, 3.4], [2, 2.6], [5.8, -2.4]],
  casa:[[2.3, 1.5], [-1.7, -1.3], [3.3, -.9], [-6.5, .3], [.2, .9], [2.6, 3.2]], proyecto:[[-6, -.2], [3, 3.9], [.2, 4.1], [-3, 4.1], [6.3, 1], [-2, .1]]};
function cosas(){
  const out = [], usados = {}, P = E.plantas, alto = P.length - 1;
  (E.datos.cosas || []).forEach(c => {
    let k = c.sitio === 'calle' ? -1 : P.findIndex(p => p.id === c.sitio); if (c.sitio !== 'calle' && k < 0) k = 0;
    const tipo = k < 0 ? 'calle' : P[k].tipo === 'azotea' ? 'azotea' : P[k].tipo === 'casa' ? 'casa' : 'proyecto';
    const puesto = c.px != null && c.pz != null;
    const j = puesto ? 1 : (usados[k] = (usados[k] || 0) + 1); if (j > 6) return;
    let x, y, z, esc = 1;
    if (k < 0){ [x, z] = puesto ? [c.px, c.pz] : SITIOS.calle[j - 1]; y = -.3; esc = E.sel < 0 ? 1.25 : 1; }
    else {
      if (E.sel >= 0 ? k !== E.sel : tipo !== 'azotea') return; // con el edificio entero solo se ve lo que está al aire libre
      [x, z] = puesto ? [c.px, c.pz] : SITIOS[tipo][j - 1]; y = k * FH + .03; esc = E.sel < 0 ? 1.3 : 1;
    }
    out.push({c, x, y, z, esc});
  });
  return out;
}
/* El aviso de una planta: una cinta de luz ámbar que la rodea y la recorre */
const HALOS = {};
const halo = (i, abierta) => HALOS[i + (abierta ? 'a' : '')] || (HALOS[i + (abierta ? 'a' : '')] = sube((() => { const m = new Malla(), y = i*FH - .2;
  for (const dy of abierta ? [0] : [0, FH - .12]){ m.caja(0, y+dy, D/2+.3, W+.66, .07, .05, '#ffbb33', {r:0, e:1}).caja(W/2+.3, y+dy, 0, .05, .07, D+.66, '#ffbb33', {r:0, e:1}).caja(-W/2-.3, y+dy, 0, .05, .07, D+.66, '#ffbb33', {r:0, e:1}).caja(0, y+dy, -D/2-.3, W+.66, .07, .05, '#ffbb33', {r:0, e:1}); }
  return m; })()));

/* ---------- Estado, escena y actores ---------- */
const E = {firma:'', geo:[], plantas:[], sel:0, datos:null, op:{}, host:null, etiquetas:null, actores:{}, foco:null, raf:0, ultimo:0, leido:0, ascY:0, ascObj:0,
  cam:{az:.62, el:.6, zoom:1, tx:0, ty:1, tz:0, px:0, pz:0, ini:false}, eventos:{}, noche:false};

function listaPlantas(d){
  return [{id:'casa', n:'Casa', corto:'PB', tipo:'casa', color:'#6ea8ff', aviso:d.casa},
    ...d.proyectos.map((p, i) => ({id:'p:' + p.id, n:p.nombre, corto:String(i + 1), tipo:'proyecto', color:p.color, p, aviso:p.aviso})),
    {id:'dorm', n:'Dormitorios', corto:'Zz', tipo:'dorm', color:'#9B7BE8'},
    {id:'azotea', n:'Azotea', corto:'▲', tipo:'azotea', color:'#e2793d'}];
}
function construye(d){
  const firma = JSON.stringify([d.proyectos.map(p => [p.id, p.nombre, p.color, Math.round(p.pct * 50), Math.min(8, p.pend)]), d.minions.length, d.noche, E.sel]);
  E.plantas = listaPlantas(d);
  if (E.sel >= E.plantas.length) E.sel = 0;
  if (firma === E.firma) return;
  E.firma = firma; E.noche = d.noche; if (E.host) E.host.classList.toggle('noche', d.noche);
  E.geo.forEach(libera); E.geo = [];
  const base = new Malla(); entorno(base, d.noche); E.geo.push(sube(base));
  E.info = E.plantas.map(() => null);
  const hasta = E.sel < 0 ? E.plantas.length : E.sel + 1;
  for (let i = 0; i < hasta; i++){
    const pl = E.plantas[i], y = i * FH, m = new Malla(), abierta = i === E.sel;
    if (abierta || pl.tipo === 'azotea' && E.sel < 0)
      E.info[i] = pl.tipo === 'casa' ? plantaCasa(m, y, d.noche) : pl.tipo === 'proyecto' ? plantaProyecto(m, y, pl.p, d.noche) : pl.tipo === 'dorm' ? plantaDorm(m, y, d.minions.length, d.noche) : plantaAzotea(m, y, d.noche);
    else fachada(m, y, pl.color, d.noche, i);
    const g = sube(m); if (!abierta) g.planta = i; E.geo.push(g); // las cerradas pueden parpadear
  }
  // los sitios de las plantas que no se ven también hacen falta, para saber dónde está cada uno
  E.plantas.forEach((pl, i) => { if (E.info[i]) return; const m = new Malla(), y = i * FH;
    E.info[i] = pl.tipo === 'casa' ? plantaCasa(m, y, false) : pl.tipo === 'proyecto' ? plantaProyecto(m, y, pl.p, false) : pl.tipo === 'dorm' ? plantaDorm(m, y, d.minions.length, false) : plantaAzotea(m, y, false); });
  const asc = new Malla().caja(0, 0, 0, 1.45, 2.45, 1.05, '#34406b', {r:.08}).caja(0, 2.2, .54, 1.1, .08, .02, '#7dffc0', {e:1}).caja(0, .1, .53, 1.2, 2, .02, '#6f86c9', {e:.25}).caja(0, .1, .55, .04, 2, .01, OSCURO);
  E.asc = sube(asc); E.geo.push(E.asc);
}

/* A qué planta y sitio va cada uno según lo que dice la app. Sin nada entre manos, elige solo qué hacer */
const LIBRE = [['casa','cafe'], ['casa','sofa'], ['casa','planta'], ['casa','paseo'], ['azotea','tumbona'], ['azotea','paseo'], ['casa','gym'], ['azotea','planta']];
function destino(b, i, d, ahora, ocupados){
  const idx = id => E.plantas.findIndex(p => p.id === id);
  let pl = 'casa', tipo = 'paseo';
  const proy = b.pid && idx('p:' + b.pid) >= 0 ? 'p:' + b.pid : null;
  if (b.estado === 'come'){ tipo = 'comedor'; }
  else if (b.estado === 'duerme'){ pl = 'dorm'; tipo = 'cama'; }
  else if (b.estado === 'trabaja' || b.estado === 'hecho'){
    if (b.zona === 'gym') tipo = 'gym';
    else if (b.zona === 'pista'){ pl = 'azotea'; tipo = 'pista'; }
    else if (b.zona === 'cocina') tipo = 'cocina';
    else if (proy){ pl = proy; tipo = 'puesto'; }
    else if (E.plantas.length > 3){ pl = E.plantas[1].id; tipo = 'puesto'; }
    else tipo = 'comedor';
  }
  else if (b.estado === 'pausa'){ tipo = 'sofa'; }
  else { // libre: cambia de actividad cada rato, cada uno a su ritmo
    const turno = Math.floor((ahora / 1000 + i * 17) / (38 + i % 4 * 7)), op = LIBRE.concat(proy ? [[proy,'reunion'], [proy,'cafe']] : []);
    [pl, tipo] = op[(turno * 5 + i * 3) % op.length];
  }
  let k = idx(pl); if (k < 0) k = 0;
  const sitios = E.info[k].S[tipo] && E.info[k].S[tipo].length ? E.info[k].S[tipo] : E.info[k].S.paseo;
  let j = tipo === 'pista' ? (i + Math.floor(ahora / 9000)) % sitios.length : i % sitios.length, n = 0;
  while (ocupados.has(k + ':' + tipo + ':' + j) && n++ < sitios.length) j = (j + 1) % sitios.length;
  ocupados.add(k + ':' + tipo + ':' + j);
  const s = sitios[j], sobra = n > sitios.length - 1 ? .5 : 0;
  return {piso:k, clave:k + ':' + tipo + ':' + j, x:s.x + sobra, z:s.z + sobra, ry:s.ry, pose:b.estado === 'hecho' ? 'celebrar' : s.pose, asiento:b.estado === 'hecho' ? 0 : s.asiento || 0, alto:s.alto || 0};
}
function mueve(dt, ahora){
  const d = E.datos, ocupados = new Set(), vivos = new Set();
  d.minions.forEach((b, i) => {
    vivos.add(b.id);
    const g = destino(b, i, d, ahora, ocupados);
    let a = E.actores[b.id];
    if (!a) a = E.actores[b.id] = {id:b.id, piso:g.piso, x:g.x, z:g.z, y:g.piso * FH + g.alto, ry:g.ry, pose:g.pose, asiento:g.asiento, clave:g.clave, ruta:[], seed:i * 2.3, anda:false, sube:0, saluda:0};
    Object.assign(a, {look:b.look, color:b.color, nombre:b.nombre, texto:b.texto, prog:b.prog, estado:b.estado});
    if (a.clave !== g.clave){
      a.clave = g.clave; a.dest = g;
      if (a.piso === g.piso) a.ruta = [{x:a.x, z:PASILLO}, {x:g.x, z:PASILLO}, {x:g.x, z:g.z}];
      else a.ruta = [{x:a.x, z:PASILLO}, {x:ASC.x, z:PASILLO}, {x:ASC.x, z:ASC.z + .1}, {viaje:g.piso}, {x:ASC.x, z:PASILLO}, {x:g.x, z:PASILLO}, {x:g.x, z:g.z}];
    }
    if (a.saluda > 0) a.saluda -= dt;
    a.anda = false;
    if (a.saluda > 0){ a.pose = 'saludar'; a.ry += giro(a.ry, E.cam.az) * Math.min(1, dt * 10); return; }
    const paso = a.ruta[0];
    if (paso){
      if (paso.viaje != null){
        a.sube += dt; E.ascObj = paso.viaje * FH; a.enAsc = true;
        const dur = .5 + Math.abs(paso.viaje - a.piso) * .4;
        if (a.sube >= dur){ a.piso = paso.viaje; a.y = a.piso * FH; a.sube = 0; a.enAsc = false; a.ruta.shift(); }
      } else {
        const dx = paso.x - a.x, dz = paso.z - a.z, L = Math.hypot(dx, dz), v = 2.3 * dt;
        a.y = a.piso * FH; a.asiento = 0; a.anda = true; a.pose = 'pie';
        if (L <= v){ a.x = paso.x; a.z = paso.z; a.ruta.shift(); }
        else { a.x += dx / L * v; a.z += dz / L * v; a.ry += giro(a.ry, Math.atan2(dx, dz)) * Math.min(1, dt * 12); }
      }
    } else {
      a.pose = g.pose; a.asiento = g.asiento; a.y = g.piso * FH + g.alto; a.x = g.x; a.z = g.z; a.piso = g.piso;
      a.ry += giro(a.ry, g.ry) * Math.min(1, dt * 8);
    }
  });
  for (const k in E.actores) if (!vivos.has(k)) delete E.actores[k];
  E.ascY += (E.ascObj - E.ascY) * Math.min(1, dt * 2.5);
}
const giro = (de, a) => Math.atan2(Math.sin(a - de), Math.cos(a - de));
const visible = a => !a.enAsc && a.piso === E.sel;

/* ---------- Cámara ---------- */
function camara(dt){
  const C = E.cam, asp = cv.width / Math.max(1, cv.height), fov = .38, t = Math.tan(fov / 2);
  let obj, ancho, alto;
  const a = E.foco && E.actores[E.foco];
  if (a){ obj = [a.x, a.y + .8 - (asp < .8 ? 2.3 : 0), a.z]; ancho = 6.5; alto = 7.5; } // en el móvil, arriba: la ficha ocupa la mitad de abajo
  else if (E.sel < 0){ const h = E.plantas.length * FH, lado = asp < .8 ? 7.6 : 1.8; obj = [-lado * Math.cos(C.az), h * .46, lado * Math.sin(C.az)]; ancho = asp < .8 ? 32 : 23; alto = h * 1.05 + 7; }
  else { const lado = asp < .8 ? -1 : 0; obj = [C.px + lado * Math.cos(C.az), E.sel * FH + .9, C.pz - lado * Math.sin(C.az)]; ancho = asp < .8 ? 17.6 : 20; alto = 11.5; }
  const dist = Math.max(ancho / (2 * t * asp), alto / (2 * t)) / C.zoom;
  const k = C.ini ? Math.min(1, dt * 6) : 1; C.ini = true;
  C.tx += (obj[0] - C.tx) * k; C.ty += (obj[1] - C.ty) * k; C.tz += (obj[2] - C.tz) * k;
  C.dist = C.dist == null || k === 1 ? dist : C.dist + (dist - C.dist) * k;
  const c = [C.tx, C.ty, C.tz], el = E.sel < 0 && !a ? Math.min(C.el, .37) : Math.min(1.25, C.el + (asp < .8 ? .12 : 0));
  const ojo = [c[0] + Math.sin(C.az) * Math.cos(el) * C.dist, c[1] + Math.sin(el) * C.dist, c[2] + Math.cos(C.az) * Math.cos(el) * C.dist];
  return {ojo, c, asp, t, vp:M.mul(M.persp(fov, asp, .5, 600), M.mira(ojo, c))};
}
const proyecta = (vp, x, y, z) => { const w = vp[3]*x + vp[7]*y + vp[11]*z + vp[15]; if (w <= 0) return null;
  return {x:((vp[0]*x + vp[4]*y + vp[8]*z + vp[12]) / w * .5 + .5) * cv.clientWidth, y:(.5 - (vp[1]*x + vp[5]*y + vp[9]*z + vp[13]) / w * .5) * cv.clientHeight}; };

/* ---------- Dibujo ---------- */
function pinta(t){
  const dpr = Math.min(2, window.devicePixelRatio || 1), w = Math.round(cv.clientWidth * dpr), h = Math.round(cv.clientHeight * dpr);
  if (!w || !h) return null;
  if (cv.width !== w || cv.height !== h){ cv.width = w; cv.height = h; }
  const cam = camara(E.dt || 0);
  const sol = norm([.55, .66, .5]), centro = E.sel < 0 ? [0, E.plantas.length * FH / 2, 0] : [0, E.sel * FH, 0], R = E.sel < 0 ? Math.max(17, E.plantas.length * FH * .7) : 14;
  const luz = M.mul(M.orto(R, R, 1, 120), M.mira([centro[0] + sol[0]*50, centro[1] + sol[1]*50, centro[2] + sol[2]*50], centro));
  const objetos = E.geo.filter(g => g !== E.asc).map(g => [g, M.id()]);
  if (E.sel >= 0 && E.plantas[E.sel].tipo !== 'azotea') objetos.push([E.asc, M.t(ASC.x, Math.min(E.ascY, E.sel * FH), ASC.z - .45)]);
  for (const k in E.actores) if (visible(E.actores[k])) for (const p of partesDe(E.actores[k], t)) objetos.push(p);
  for (const c of coches()) objetos.push([c.g, matCoche(c, t)]);
  const quieto = matchMedia('(prefers-reduced-motion: reduce)').matches, tt = quieto ? 0 : t, holos = [];
  E.cosas = cosas();
  E.cosas.forEach((q, i) => {
    const giro = q.c.hecho ? .35 : .35 + tt*.5, flota = q.c.hecho ? 0 : .14 + Math.sin(tt*2 + i)*.07;
    const mm = M.mul(M.mul(M.t(q.x, q.y + flota, q.z), M.ry(giro)), M.s(q.esc, q.esc, q.esc));
    if (q.c.hecho) objetos.push([modelo(q.c.ico), mm]);
    else { holos.push([modelo(q.c.ico), mm, 1], [peana(), M.mul(M.t(q.x, q.y, q.z), M.s(q.esc, q.esc, q.esc)), 1]); }
  });
  E.plantas.forEach((pl, i) => { if (pide(pl) && (E.sel < 0 || i === E.sel)) holos.push([halo(i, i === E.sel), M.id(), 2]); });
  const dibuja = u => { for (const [g, m] of objetos){ gl.uniformMatrix4fv(u, false, m); gl.bindVertexArray(g.vao); gl.drawArrays(gl.TRIANGLES, 0, g.n); } };
  gl.enable(gl.DEPTH_TEST); gl.disable(gl.CULL_FACE);
  gl.bindFramebuffer(gl.FRAMEBUFFER, fbo); gl.viewport(0, 0, TAM, TAM); gl.clear(gl.DEPTH_BUFFER_BIT);
  gl.useProgram(progS); gl.uniformMatrix4fv(US.luz, false, luz); gl.enable(gl.POLYGON_OFFSET_FILL); gl.polygonOffset(1.5, 2); dibuja(US.m); gl.disable(gl.POLYGON_OFFSET_FILL);
  gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.viewport(0, 0, w, h); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
  gl.useProgram(prog); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, tex); gl.uniform1i(U.mapa, 0);
  gl.uniformMatrix4fv(U.vp, false, cam.vp); gl.uniformMatrix4fv(U.luz, false, luz);
  gl.uniform3fv(U.sol, sol); gl.uniform3fv(U.ojo, cam.ojo);
  gl.uniform3fv(U.colSol, E.noche ? [.28, .34, .56] : [.95, .8, .6]);
  gl.uniform3fv(U.cielo, E.noche ? [.38, .42, .66] : [.55, .68, .88]);
  gl.uniform3fv(U.suelo, E.noche ? [.22, .2, .28] : [.42, .35, .3]);
  gl.uniform3fv(U.niebla, E.noche ? [.13, .16, .3] : [.72, .84, .97]);
  gl.uniform1f(U.base, E.sel < 0 ? -.3 : E.sel * FH); gl.uniform1f(U.noche, E.noche ? 1 : 0);
  gl.uniform1f(U.holo, 0); gl.uniform1f(U.tiempo, tt % 600); dibuja(U.m);
  gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false);
  for (const [g, m, h] of holos){ gl.uniform1f(U.holo, h); gl.uniformMatrix4fv(U.m, false, m); gl.bindVertexArray(g.vao); gl.drawArrays(gl.TRIANGLES, 0, g.n); }
  gl.depthMask(true); gl.disable(gl.BLEND); gl.bindVertexArray(null);
  return cam;
}

const pide = pl => !!(pl && pl.aviso && (pl.aviso.curso || pl.aviso.pronto));
/* Etiquetas en HTML encima del dibujo: nítidas y siempre dentro del marco */
function pon(clave, html, x, y, cls, datos, fijo){
  let el = E.eventos[clave];
  if (!el){ el = E.eventos[clave] = document.createElement('button'); el.type = 'button'; E.etiquetas.appendChild(el); }
  if (el._h !== html){ el.innerHTML = html; el._h = html; }
  if (el.className !== cls) el.className = cls;
  Object.assign(el.dataset, datos);
  const W2 = cv.clientWidth, H2 = cv.clientHeight, mw = el.offsetWidth / 2, mh = el.offsetHeight;
  const fuera = !fijo && (x < -30 || x > W2 + 30 || y < -10 || y > H2 + 40);
  el.style.display = fuera ? 'none' : '';
  let px = Math.max(mw + 4, Math.min(W2 - mw - 4, x)) - mw, py = Math.max(4, Math.min(H2 - mh - 4, y - mh));
  if (!fijo && py < 112 && (px < 96 || px + mw*2 > W2 - 70)) py = 112; // sin meterse debajo de los botones de arriba
  el.style.transform = `translate(${Math.round(px)}px,${Math.round(py)}px)`;
  el._usado = true;
  return el;
}
function linea(clave, x1, y1, x2, y2, aviso){
  let el = E.eventos[clave];
  if (!el){ el = E.eventos[clave] = document.createElement('i'); E.etiquetas.prepend(el); }
  el.className = aviso ? 's3-lin aviso' : 's3-lin';
  const L = Math.hypot(x2 - x1, y2 - y1);
  el.style.width = Math.max(0, L) + 'px';
  el.style.transform = `translate(${x1}px,${y1}px) rotate(${Math.atan2(y2 - y1, x2 - x1)}rad)`;
  el._usado = true;
}
const esc = s => String(s == null ? '' : s).replace(/[&<>"]/g, c => ({'&':'&amp;', '<':'&lt;', '>':'&gt;', '"':'&quot;'}[c]));
function etiquetas(cam){
  for (const k in E.eventos) E.eventos[k]._usado = false;
  const W2 = cv.clientWidth, H2 = cv.clientHeight;
  if (E.sel < 0){ // una columna a la izquierda, de arriba (azotea) abajo (casa), con su línea hasta la esquina de la planta
    const L = E.plantas.map((pl, i) => ({pl, i, q:proyecta(cam.vp, -W/2 - .3, i * FH + 1.5, D/2 + .3)})).filter(o => o.q).reverse();
    const nCosas = id => (E.datos.cosas || []).filter(c => !c.hecho && c.sitio === id && id !== 'azotea').length;
    const texto = pl => pide(pl) ? [pl.aviso.curso ? pl.aviso.curso + ' en curso' : '', pl.aviso.pronto ? pl.aviso.pronto + ' por empezar' : ''].filter(Boolean).join(' · ') : pl.p ? Math.round(pl.p.pct * 100) + ' % hecho' : pl.tipo === 'casa' ? 'Cocina, gimnasio, salón' : pl.tipo === 'dorm' ? 'Descanso' : 'Pista y terraza';
    for (const o of L){ const pl = o.pl, av = pide(pl);
      o.el = pon('f:' + o.i, `<i style="background:${esc(pl.color)}"></i><b>${esc(pl.n)}</b>${nCosas(pl.id) ? `<small>🛒 ${nCosas(pl.id)}</small>` : ''}${av ? `<em>${pl.aviso.curso + pl.aviso.pronto}</em>` : ''}`, 0, 0, av ? 's3-piso aviso' : 's3-piso', {piso:o.i}, true);
      o.h = o.el.offsetHeight; }
    const H0 = 116; let suelo = H0;
    for (const o of L){ // la esquina que más a la izquierda queda al girar: el nombre sale de ahí y se mueve con el edificio
      const esq = [[-W/2 - .3, D/2 + .3], [W/2 + .3, D/2 + .3], [-W/2 - .3, -D/2 - .3]].map(([x, z]) => proyecta(cam.vp, x, o.i * FH + 1.5, z)).filter(Boolean).sort((a, b) => a.x - b.x)[0]; if (esq) o.q = esq;
      o.y = Math.max(suelo + o.h / 2, o.q.y); suelo = o.y + o.h / 2 + 4; }
    let techo = H2 - 122;
    for (let n = L.length - 1; n >= 0; n--){ const o = L[n]; o.y = Math.min(o.y, techo - o.h / 2); techo = o.y - o.h / 2 - 4; }
    for (const o of L) o.el.style.transform = `translate(${Math.round(Math.max(6, Math.min(W2 - o.el.offsetWidth - 6, o.q.x - o.el.offsetWidth + 6)))}px,${Math.round(o.y - o.h / 2)}px)`;
  } else {
    const info = E.info[E.sel], puestos = [];
    const sitio = (x, y, w) => { while (puestos.some(p => Math.abs(p.x - x) < (p.w + w) / 2 && Math.abs(p.y - y) < 36)) y -= 36; puestos.push({x, y, w}); return y; };
    info.Z.forEach((z, i) => { const q = proyecta(cam.vp, z.x, z.y, z.zz); if (q && !E.foco) pon('z:' + E.sel + ':' + i, `<b>${esc(z.n)}</b>`, q.x, sitio(q.x, q.y, 100), 's3-zona', {zona:z.z, pid:z.pid || ''}); });
    Object.values(E.actores).filter(visible).map(a => ({a, q:proyecta(cam.vp, a.x, a.y + (a.pose === 'dormir' ? 1.1 : 1.85), a.z)})).filter(o => o.q).sort((x, y) => y.q.y - x.q.y).forEach(({a, q}) => {
      pon('m:' + a.id, `<b><i style="background:${esc(a.color)}"></i>${esc(a.nombre)}</b>${a.texto ? `<small>${esc(a.texto)}</small>` : ''}${a.estado === 'trabaja' ? `<u><s style="width:${Math.round(Math.min(1, a.prog || 0) * 100)}%"></s></u>` : ''}`, q.x, sitio(q.x, q.y, 80), 's3-tag', {minion:a.id});
    });
  }
  const usados = [];
  if (!E.foco && E.sel >= 0) (E.cosas || []).forEach(q => { if (q.c.hecho || q.c.sitio === 'calle') return; const p = proyecta(cam.vp, q.x, q.y + 2 * q.esc, q.z); if (!p) return;
    p.y = Math.min(p.y, H2 - 130); while (usados.some(u => Math.abs(u.x - p.x) < 72 && Math.abs(u.y - p.y) < 26)) p.y -= 26; usados.push(p); pon('h:' + q.c.id, `<span>${q.c.ico}</span><b>${esc(q.c.precio)}</b>`, p.x, p.y, 's3-holo', {cosa:q.c.id}); });
  for (const k in E.eventos) if (!E.eventos[k]._usado){ E.eventos[k].remove(); delete E.eventos[k]; }
}
function bucle(ts){
  if (!cv || !cv.isConnected){ E.raf = 0; E.ultimo = 0; return; }
  E.raf = requestAnimationFrame(bucle);
  if (document.hidden) return;
  if (E.ultimo && ts - E.ultimo < 30) return; // ~30 imágenes por segundo: suficiente y ahorra batería
  E.dt = E.ultimo ? Math.min(.1, (ts - E.ultimo) / 1000) : 0; E.ultimo = ts;
  if (ts - E.leido > 700){ E.leido = ts; E.datos = E.op.datos(); construye(E.datos); }
  mueve(E.dt, Date.now());
  const cam = pinta(ts / 1000);
  if (cam) etiquetas(cam);
}

/* ---------- Toques: arrastrar para girar, pellizcar para acercar ---------- */
function gestos(){
  const P = new Map(); let mov = 0, d0 = 0, z0 = 1, ult = 0;
  cv.style.touchAction = 'none';
  cv.addEventListener('pointerdown', e => { try { cv.setPointerCapture(e.pointerId); } catch (x) {} P.set(e.pointerId, {x:e.clientX, y:e.clientY}); if (P.size === 1) mov = 0; if (P.size === 2){ const [a, b] = [...P.values()]; d0 = Math.hypot(a.x - b.x, a.y - b.y); z0 = E.cam.zoom; mov = 99; } });
  cv.addEventListener('pointermove', e => {
    const p = P.get(e.pointerId); if (!p) return; const dx = e.clientX - p.x, dy = e.clientY - p.y; p.x = e.clientX; p.y = e.clientY; mov += Math.abs(dx) + Math.abs(dy);
    const C = E.cam;
    if (P.size === 2){
      const [a, b] = [...P.values()], d = Math.hypot(a.x - b.x, a.y - b.y); if (d0) C.zoom = Math.max(.6, Math.min(4.5, z0 * d / d0));
      const k = (C.dist || 40) * .00035; C.px = lim(C.px - (dx * Math.cos(C.az) + dy * Math.sin(C.az)) * k, 8); C.pz = lim(C.pz - (-dx * Math.sin(C.az) + dy * Math.cos(C.az)) * k, 5);
    } else if (mov > 6){
      C.az = Math.max(-.25, Math.min(1.45, C.az - dx * .007)); C.el = Math.max(.22, Math.min(1.25, C.el + dy * .005));
    }
  });
  const fin = e => { const solo = P.size === 1; P.delete(e.pointerId); if (e.type === 'pointerup' && solo && mov <= 6){
    const ahora = Date.now(); if (ahora - ult < 320){ ajustar(); ult = 0; return; } ult = ahora; toque(e); } };
  cv.addEventListener('pointerup', fin); cv.addEventListener('pointercancel', fin);
  cv.addEventListener('wheel', e => { e.preventDefault(); E.cam.zoom = Math.max(.6, Math.min(4.5, E.cam.zoom * Math.exp(-e.deltaY * .0012))); }, {passive:false});
}
const lim = (v, m) => Math.max(-m, Math.min(m, v));
function toque(e){
  const r = cv.getBoundingClientRect(), x = e.clientX - r.left, y = e.clientY - r.top, cam = camara(0);
  if (E.colocando){ // el rayo del dedo contra el suelo de la planta (o la calle, con el edificio entero)
    const f = norm([cam.c[0]-cam.ojo[0], cam.c[1]-cam.ojo[1], cam.c[2]-cam.ojo[2]]), d = norm(cruz(f, [0,1,0])), u = cruz(d, f), nx = (x / r.width * 2 - 1) * cam.t * cam.asp, ny = (1 - y / r.height * 2) * cam.t;
    const v = [0,1,2].map(i => f[i] + d[i]*nx + u[i]*ny), s = ((E.sel < 0 ? -.3 : E.sel * FH + .03) - cam.ojo[1]) / v[1]; if (!(s > 0)) return;
    const px = Math.round((cam.ojo[0] + v[0]*s)*10)/10, pz = Math.round((cam.ojo[2] + v[2]*s)*10)/10;
    if (E.sel < 0){ if (Math.abs(px) < W/2 + .5 && Math.abs(pz) < D/2 + .5) E.colocando(null); else E.colocando('calle', Math.max(-13, Math.min(13, px)), Math.max(-11, Math.min(13, pz))); }
    else E.colocando(E.plantas[E.sel].id, Math.max(-W/2 + .9, Math.min(W/2 - .9, px)), Math.max(-D/2 + .9, Math.min(D/2 - .7, pz)));
    E.leido = -1e9; return;
  }
  for (const q of E.cosas || []){ const p = proyecta(cam.vp, q.x, q.y + .7 * q.esc, q.z); if (p && Math.hypot(p.x - x, p.y - y) < 30){ E.op.onCosa && E.op.onCosa(q.c.id); return; } }
  if (E.sel < 0){ // la planta cuya fachada queda más cerca del dedo
    let mejor = -1, md = 1e9;
    E.plantas.forEach((pl, i) => { for (const [fx, fz] of [[-5, D/2], [0, D/2], [5, D/2], [W/2, 0]]){ const q = proyecta(cam.vp, fx, i * FH + 1.5, fz); if (!q) continue; const d = Math.hypot(q.x - x, (q.y - y) * 2.2); if (d < md){ md = d; mejor = i; } } });
    if (mejor >= 0 && md < 110) irPiso(mejor);
    return;
  }
  let m = null, md = 34;
  for (const a of Object.values(E.actores)) if (visible(a)){ const q = proyecta(cam.vp, a.x, a.y + .7, a.z); if (q){ const d = Math.hypot(q.x - x, q.y - y); if (d < md){ md = d; m = a; } } }
  if (m){ m.saluda = 1.1; E.op.onMinion && E.op.onMinion(m.id); return; }
  if (E.foco){ enfocar(null); E.op.onMinion && E.op.onMinion(null); return; }
  for (const z of E.info[E.sel].Z){ // ¿el toque cae en el suelo de una estancia?
    const esq = [[z.x0, z.z0], [z.x1, z.z0], [z.x1, z.z1], [z.x0, z.z1]].map(([px, pz]) => proyecta(cam.vp, px, E.sel * FH + .5, pz));
    if (esq.every(Boolean) && dentro(x, y, esq)){ E.op.onZona && E.op.onZona(z.z, z.pid); return; }
  }
}
const dentro = (x, y, P) => { let c = false; for (let i = 0, j = P.length - 1; i < P.length; j = i++) if ((P[i].y > y) !== (P[j].y > y) && x < (P[j].x - P[i].x) * (y - P[i].y) / (P[j].y - P[i].y) + P[i].x) c = !c; return c; };

/* ---------- API ---------- */
function irPiso(i){ E.sel = i; E.foco = null; Object.assign(E.cam, {zoom:1, px:0, pz:0}); E.leido = -1e9; E.ultimo = 0; if (E.datos) construye(E.datos); E.op.onPiso && E.op.onPiso(i); }
function enfocar(id){
  if (E.foco === id) return;
  E.foco = id; E.cam.zoom = 1;
  const a = id && E.actores[id]; if (a && a.piso !== E.sel){ E.sel = a.piso; if (E.datos) construye(E.datos); E.op.onPiso && E.op.onPiso(a.piso); }
}
function ajustar(){ E.foco = null; Object.assign(E.cam, {az:.62, el:.6, zoom:1, px:0, pz:0}); E.op.onMinion && E.op.onMinion(null); }
function montar(host, op){
  if (!inicia()) return false;
  E.op = op; if (op.piso != null) E.sel = op.piso;
  E.host = host;
  if (cv.parentNode !== host){
    host.innerHTML = ''; host.appendChild(cv);
    E.etiquetas = E.etiquetas || document.createElement('div'); E.etiquetas.className = 's3-eti'; host.appendChild(E.etiquetas);
    E.etiquetas.onclick = e => { const b = e.target.closest('button'); if (!b) return; const s = b.dataset;
      if (s.cosa) E.op.onCosa && E.op.onCosa(s.cosa);
      else if (s.piso != null && s.piso !== '') irPiso(+s.piso);
      else if (s.minion){ const a = E.actores[s.minion]; if (a) a.saluda = 1.1; E.op.onMinion && E.op.onMinion(s.minion); }
      else if (s.zona) E.op.onZona && E.op.onZona(s.zona, s.pid); };
  }
  E.datos = op.datos(); construye(E.datos); host.classList.toggle('noche', E.noche);
  if (!E.raf){ E.ultimo = 0; E.raf = requestAnimationFrame(bucle); }
  return true;
}
window.Sala3D = {
  soportado:() => { try { return inicia(); } catch (e) { console.error('Sala3D', e); return false; } },
  montar, irPiso, enfocar, ajustar, colocar:f => { E.colocando = f; E.leido = -1e9; },
  piso:() => E.sel, plantas:() => E.plantas, actores:() => E.actores,
};
})();
