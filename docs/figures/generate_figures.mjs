#!/usr/bin/env node
/**
 * Generate 6 publication-grade 2x retina PNG technical figures for the
 * Rattle x86-64 / Lean 4 binary-verification writeup and lean-silicon roadmap.
 *
 * Zero npm dependencies: drives headless Chrome/Chromium via built-in CDP
 * (Node.js >= 22 required for native fetch + WebSocket).
 *
 * Usage:
 *   node docs/figures/generate_figures.mjs
 *   node docs/figures/generate_figures.mjs lean-silicon-roadmap.png
 *   CHROME_BIN=/path/to/chrome node docs/figures/generate_figures.mjs
 */

import { spawn, spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const OUT_DIR = path.dirname(fileURLToPath(import.meta.url));
const LOGICAL_WIDTH = 800; // 2x DPR -> 1600px physical PNG width
const DPR = 2;

function findChrome() {
  const candidates = [
    process.env.CHROME_BIN,
    "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    "/Applications/Chromium.app/Contents/MacOS/Chromium",
    "/Applications/Brave Browser.app/Contents/MacOS/Brave Browser",
    "/usr/bin/google-chrome",
    "/usr/bin/google-chrome-stable",
    "/usr/bin/chromium",
    "/usr/bin/chromium-browser",
  ].filter(Boolean);

  for (const bin of candidates) {
    if (fs.existsSync(bin)) return bin;
  }

  for (const name of ["google-chrome", "chromium", "chromium-browser", "chrome"]) {
    const res = spawnSync("which", [name], { encoding: "utf8" });
    if (res.status === 0 && res.stdout.trim()) return res.stdout.trim();
  }

  throw new Error(
    "No Chrome/Chromium binary found. Install Chrome or set CHROME_BIN=/path/to/chrome."
  );
}

const BASE_CSS = `
  *, *::before, *::after { box-sizing: border-box; margin: 0; padding: 0; }
  :root {
    --bg: #ffffff;
    --border: #d8e1ea;
    --tint: #f4f7fa;
    --navy-tint: #eef5fc;
    --navy-border: #bfd6ec;
    --navy: #174d80;
    --ink: #1e293b;
    --body: #28323b;
    --muted: #59636d;
    --emerald: #0f766e;
    --emerald-bar: #0d9488;
    --emerald-bg: #ecfdf5;
    --emerald-border: #a7f3d0;
    --amber: #b45309;
    --amber-bg: #fffbeb;
    --amber-border: #fde68a;
    --rose: #b91c1c;
    --rose-bg: #fef2f2;
    --rose-border: #fecaca;
    --slate: #475569;
    --slate-bg: #f1f5f9;
    --slate-border: #cbd5e1;
    --sans: -apple-system, BlinkMacSystemFont, "SF Pro Text", "Helvetica Neue", Arial, sans-serif;
    --mono: "SF Mono", ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  }
  html, body {
    background: #ffffff;
    font-family: var(--sans);
    color: var(--body);
    -webkit-font-smoothing: antialiased;
    text-rendering: optimizeLegibility;
  }
  #figure {
    width: ${LOGICAL_WIDTH}px;
    background: var(--bg);
    border: 1px solid var(--border);
    border-top: 3.5px solid var(--navy);
    padding: 19px 24px 15px;
    position: relative;
  }
  .fig-header {
    margin-bottom: 13px;
    padding-bottom: 10px;
    border-bottom: 1px solid #e6edf4;
  }
  .kicker-row {
    display: flex;
    align-items: center;
    justify-content: space-between;
    margin-bottom: 4px;
  }
  .kicker {
    font-size: 9.5px;
    font-weight: 700;
    letter-spacing: 0.11em;
    text-transform: uppercase;
    color: var(--navy);
  }
  .kicker-meta {
    font-size: 9.5px;
    font-family: var(--mono);
    color: var(--muted);
  }
  .fig-title {
    font-size: 18.5px;
    font-weight: 700;
    letter-spacing: -0.02em;
    line-height: 1.22;
    color: #0f172a;
  }
  .fig-subtitle {
    margin-top: 3px;
    font-size: 11.4px;
    line-height: 1.4;
    color: var(--muted);
  }
  code, .mono {
    font-family: var(--mono);
    font-size: 0.91em;
  }
  .nowrap { white-space: nowrap; }
  .pill {
    display: inline-flex;
    align-items: center;
    gap: 4px;
    padding: 2px 7px;
    border-radius: 999px;
    font-size: 9.5px;
    font-weight: 650;
    line-height: 1.3;
    white-space: nowrap;
  }
  .pill-emerald { background: var(--emerald-bg); color: var(--emerald); border: 1px solid var(--emerald-border); }
  .pill-navy    { background: var(--navy-tint);  color: var(--navy);    border: 1px solid var(--navy-border); }
  .pill-amber   { background: var(--amber-bg);   color: var(--amber);   border: 1px solid var(--amber-border); }
  .pill-rose    { background: var(--rose-bg);    color: var(--rose);    border: 1px solid var(--rose-border); }
  .pill-slate   { background: var(--slate-bg);   color: var(--slate);   border: 1px solid var(--slate-border); }

  .fig-footer {
    margin-top: 12px;
    padding-top: 8px;
    border-top: 1px solid #e6edf4;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    font-size: 10px;
    color: var(--muted);
  }
  .fig-footer .cta {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    color: var(--navy);
    font-weight: 600;
    white-space: nowrap;
  }
  .fig-footer .src {
    font-family: var(--mono);
    font-size: 9.2px;
    color: #64748b;
    white-space: nowrap;
  }
`;

const LINK_ICON = `<svg width="11" height="11" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M6.5 3.5H3.5a1 1 0 0 0-1 1v8a1 1 0 0 0 1 1h8a1 1 0 0 0 1-1v-3"/><path d="M9.5 2.5h4v4"/><path d="M13.5 2.5 7 9"/></svg>`;

function wrapDoc(extraCss, bodyHtml, script = "") {
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<style>${BASE_CSS}\n${extraCss}</style>
</head>
<body>
${bodyHtml}
${script ? `<script>${script}</script>` : ""}
</body>
</html>`;
}

// ============================================================================
// FIGURE 1: audit-bugs-matrix.png
// ============================================================================
function buildAuditBugsMatrix() {
  const css = `
    .cols {
      display: grid;
      grid-template-columns: 1fr 1fr;
      gap: 14px;
      align-items: stretch;
    }
    .tool-card {
      background: #ffffff;
      border: 1px solid var(--border);
      border-radius: 8px;
      overflow: hidden;
      display: flex;
      flex-direction: column;
    }
    .tool-head {
      background: var(--navy-tint);
      border-bottom: 1px solid var(--navy-border);
      padding: 9px 12px;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
    }
    .tool-name {
      font-size: 13.5px;
      font-weight: 700;
      color: #0f172a;
      font-family: var(--mono);
    }
    .tool-branch {
      font-size: 9.5px;
      color: var(--navy);
      font-family: var(--mono);
      margin-top: 1px;
    }
    .tool-body {
      padding: 11px 12px 12px;
      display: flex;
      flex-direction: column;
      gap: 9px;
      flex: 1;
    }
    .kpi-strip {
      display: grid;
      grid-template-columns: repeat(3, 1fr);
      gap: 6px;
    }
    .kpi {
      background: var(--tint);
      border: 1px solid #e2e8f0;
      border-radius: 6px;
      padding: 6px 7px;
      text-align: center;
    }
    .kpi-val {
      font-size: 13.5px;
      font-weight: 750;
      color: var(--navy);
      line-height: 1.15;
      font-variant-numeric: tabular-nums;
    }
    .kpi-val.em { color: var(--emerald); }
    .kpi-lbl {
      font-size: 9px;
      color: var(--muted);
      margin-top: 2px;
      line-height: 1.22;
    }
    .panel {
      border-radius: 6px;
      padding: 8px 10px;
      border: 1px solid transparent;
    }
    .panel-rose    { background: var(--rose-bg);    border-color: var(--rose-border); }
    .panel-emerald { background: var(--emerald-bg); border-color: var(--emerald-border); }
    .panel-navy    { background: var(--navy-tint);  border-color: var(--navy-border); }
    .panel-head {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 6px;
      margin-bottom: 6px;
    }
    .panel-title {
      font-size: 10px;
      font-weight: 750;
      text-transform: uppercase;
      letter-spacing: 0.045em;
      white-space: nowrap;
    }
    .panel-title code {
      text-transform: none;
      letter-spacing: 0;
      font-size: 10px;
      font-weight: 700;
    }
    .panel-rose .panel-title    { color: var(--rose); }
    .panel-emerald .panel-title { color: var(--emerald); }
    .panel-navy .panel-title    { color: var(--navy); }
    .bug-list {
      list-style: none;
      display: flex;
      flex-direction: column;
      gap: 5.5px;
    }
    .bug-list li {
      font-size: 10.7px;
      line-height: 1.36;
      color: var(--ink);
      display: flex;
      gap: 6px;
      align-items: flex-start;
    }
    .num-dot {
      flex: 0 0 16px;
      height: 16px;
      border-radius: 50%;
      font-size: 9.5px;
      font-weight: 700;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      margin-top: 1px;
    }
    .num-rose { background: #fee2e2; color: var(--rose); border: 1px solid #fca5a5; }
    .subnote {
      font-size: 9.3px;
      color: var(--muted);
      line-height: 1.32;
    }
    .code-inline {
      background: rgba(15, 23, 42, 0.06);
      padding: 0.5px 3.5px;
      border-radius: 3px;
      font-family: var(--mono);
      font-size: 9.6px;
      color: #0f172a;
      white-space: nowrap;
    }
    .e2e-flow {
      display: flex;
      align-items: stretch;
      justify-content: space-between;
      gap: 5px;
      margin-top: 5px;
    }
    .e2e-step {
      flex: 1;
      background: #ffffff;
      border: 1px solid var(--navy-border);
      border-radius: 5px;
      padding: 6px 6px;
      text-align: center;
      display: flex;
      flex-direction: column;
      justify-content: center;
    }
    .e2e-step.wide { flex: 1.38; }
    .e2e-step.bad  { border-color: var(--rose-border); background: #fff8f8; }
    .e2e-step.good { border-color: var(--emerald-border); background: #f2fdf8; }
    .e2e-step .s-top { font-size: 8.8px; color: var(--muted); font-family: var(--mono); line-height: 1.2; }
    .e2e-step .s-main { font-size: 10.3px; font-weight: 750; color: var(--ink); margin-top: 2px; line-height: 1.25; }
    .e2e-step.bad .s-main  { color: var(--rose); }
    .e2e-step.good .s-main { color: var(--emerald); }
    .e2e-arr {
      color: var(--navy);
      font-weight: 700;
      font-size: 12px;
      flex: 0 0 auto;
      display: inline-flex;
      align-items: center;
    }
    .insn-chips {
      font-size: 10.2px;
      line-height: 1.46;
      color: #134e4a;
    }
    .proof-split {
      display: flex;
      flex-direction: column;
      gap: 6px;
      font-size: 10.5px;
      line-height: 1.4;
      color: var(--ink);
    }
  `;

  const html = `
  <div id="figure">
    <div class="fig-header">
      <div class="kicker-row">
        <span class="kicker">Differential Audit &amp; Refinement</span>
        <span class="kicker-meta">reference: anthropics/rattle X86 @ 3237c149</span>
      </div>
      <div class="fig-title">What Rattle's x86-64 Model Caught Across Two Lean Binary Tools</div>
      <div class="fig-subtitle">Independent differential sweeps and mechanized refinements against Anthropic's Apache-2.0 Lean 4 x86-64 semantics</div>
    </div>

    <div class="cols">
      <!-- LEFT CARD: MachineChecked -->
      <div class="tool-card">
        <div class="tool-head">
          <div>
            <div class="tool-name">MachineChecked</div>
            <div class="tool-branch">proto/rattle-x86-model</div>
          </div>
          <span class="pill pill-navy">Lean v4.36.0-rc2</span>
        </div>
        <div class="tool-body">
          <div class="kpi-strip">
            <div class="kpi">
              <div class="kpi-val">93,696</div>
              <div class="kpi-lbl">opcode probes<br/>488 × 12 × 16</div>
            </div>
            <div class="kpi">
              <div class="kpi-val em">229/229</div>
              <div class="kpi-lbl">curated PASS<br/>2,290 transitions*</div>
            </div>
            <div class="kpi">
              <div class="kpi-val">8,000</div>
              <div class="kpi-lbl">random byte<br/>streams tested</div>
            </div>
          </div>
          <div class="subnote">*229 curated × 10 states, incl. 3 documented 128-bit <code>idiv</code> aborts.</div>

          <div class="panel panel-rose">
            <div class="panel-head">
              <span class="panel-title">2 Decoder Bugs Caught &amp; Fixed</span>
              <span class="pill pill-emerald">0 / 93,696 post-fix</span>
            </div>
            <ul class="bug-list">
              <li>
                <span class="num-dot num-rose">1</span>
                <span><strong><code class="code-inline">66 C9</code> (16-bit <code class="code-inline">leave</code>):</strong> silently popped 8 bytes instead of 2 (<code class="code-inline">Instr.lean:404</code>).</span>
              </li>
              <li>
                <span class="num-dot num-rose">2</span>
                <span><strong>Prefix-count off-by-one:</strong> capped at 13 instead of 14, rejecting legal 15-byte insns (<code class="code-inline">Instr.lean:452</code>).</span>
              </li>
            </ul>
          </div>

          <div class="panel panel-emerald">
            <div class="panel-head">
              <span class="panel-title">30 Newly Unlocked Insns</span>
              <span class="pill pill-emerald">30/30 PASS · 240 trans.</span>
            </div>
            <div class="insn-chips">
              Across 8 states: <code class="code-inline">endbr64</code>/<code class="code-inline">32</code>, fences, <code class="code-inline">clc</code>/<code class="code-inline">stc</code>/<code class="code-inline">cmc</code>, 8-bit <code class="code-inline">xchg</code>, 32-bit <code class="code-inline">movsxd</code>, <code class="code-inline">xadd</code>, <code class="code-inline">cmpxchg</code> (<code class="code-inline">lock</code>).
            </div>
          </div>

          <div class="panel panel-navy" style="margin-top:auto;">
            <div class="panel-head">
              <span class="panel-title">End-to-End <code>atomic_bump</code></span>
              <span class="subnote" style="color:var(--navy);">CET + <code>lock xadd</code> + cold <code>pxor xmm0</code></span>
            </div>
            <div class="e2e-flow">
              <div class="e2e-step bad">
                <div class="s-top">Old Lift.decode</div>
                <div class="s-main">0/10 lifted</div>
              </div>
              <span class="e2e-arr">→</span>
              <div class="e2e-step wide good">
                <div class="s-top">RattleLift</div>
                <div class="s-main">10/10 decoded<br/>9/10 lifted</div>
              </div>
              <span class="e2e-arr">→</span>
              <div class="e2e-step good">
                <div class="s-top">Pancake IR</div>
                <div class="s-main">35 decls</div>
              </div>
            </div>
          </div>
        </div>
      </div>

      <!-- RIGHT CARD: lean-bincheck -->
      <div class="tool-card">
        <div class="tool-head">
          <div>
            <div class="tool-name">lean-bincheck</div>
            <div class="tool-branch">proto/rattle-x86-refinement</div>
          </div>
          <span class="pill pill-navy">Lean v4.35.0</span>
        </div>
        <div class="tool-body">
          <div class="kpi-strip">
            <div class="kpi">
              <div class="kpi-val em">66/66</div>
              <div class="kpi-lbl">DOIT PASS<br/>264 transitions</div>
            </div>
            <div class="kpi">
              <div class="kpi-val">49</div>
              <div class="kpi-lbl">stress tests<br/>Choice &amp; Req.any</div>
            </div>
            <div class="kpi">
              <div class="kpi-val em">15 + 5</div>
              <div class="kpi-lbl">kernel theorems<br/>0 sorry</div>
            </div>
          </div>
          <div class="subnote">66 DOIT encodings × 4 edge states; 49 tests vary <code>X86.Choice</code> &amp; <code>X86.Req.any</code>.</div>

          <div class="panel panel-rose">
            <div class="panel-head">
              <span class="panel-title">3 Bugs in <code>LeanBinCheck.Sail</code></span>
              <span class="pill pill-amber">Surfaced by X86</span>
            </div>
            <ul class="bug-list">
              <li>
                <span class="num-dot num-rose">1</span>
                <span><strong>Indirect <code class="code-inline">jmp</code>:</strong> missing 48-bit canonical-address <code class="code-inline">#GP</code> check.</span>
              </li>
              <li>
                <span class="num-dot num-rose">2</span>
                <span><strong>Undefined flags:</strong> modeled deterministically (<code class="code-inline">imul</code>/<code class="code-inline">mul</code>/<code class="code-inline">bt</code>/shifts/rotates) instead of <code class="code-inline">X86.Req.any</code>.</span>
              </li>
              <li>
                <span class="num-dot num-rose">3</span>
                <span><strong>Non-DOIT <code class="code-inline">div</code>/<code class="code-inline">idiv</code>:</strong> stubbed concrete semantics (rejected as non-DOIT).</span>
              </li>
            </ul>
          </div>

          <div class="panel panel-emerald" style="margin-top:auto;">
            <div class="panel-head">
              <span class="panel-title">Proved Refinements</span>
              <span class="pill pill-emerald">0 sorry · + bv_decide</span>
            </div>
            <div class="proof-split">
              <div>
                <strong>15 universal bitvector instruction refinements:</strong><br/>
                <span class="insn-chips">
                  <code class="code-inline">movRR64/32</code>, <code class="code-inline">add</code>, <code class="code-inline">sub</code>, <code class="code-inline">adc</code>, <code class="code-inline">sbb</code>, <code class="code-inline">xor</code>, <code class="code-inline">cmp</code>, <code class="code-inline">neg</code>, <code class="code-inline">not</code>, <code class="code-inline">cmovcc64</code>, <code class="code-inline">setcc</code>, <code class="code-inline">cqo</code>, <code class="code-inline">clc</code>, <code class="code-inline">nop</code>
                </span>
              </div>
              <div style="padding-top:5px; border-top:1px solid #bbf7d0;">
                <strong>5 kernel-checked <code class="code-inline">X86.encodeDecodes</code></strong> byte-agreement theorems linking concrete encodings to Rattle's decoder.
              </div>
            </div>
          </div>
        </div>
      </div>
    </div>

    <div class="fig-footer">
      <span class="cta">${LINK_ICON} Click image for underlying Lean audit &amp; refinement code</span>
      <span class="src">Tools/Test/X86Diff.lean · LeanBinCheckX86Ref/Refine.lean</span>
    </div>
  </div>`;

  return wrapDoc(css, html);
}

// ============================================================================
// FIGURE 2: decode-throughput.png
// ============================================================================
function buildDecodeThroughput() {
  const MAX_M = 20.0;

  const panels = [
    {
      title: "Scalar Workload",
      meta: "22,900 insns (100 × 229) · Checksum 77000 · Parity verified",
      rows: [
        {
          name: "OrigRattle",
          sub: "X86.decode ref",
          mps: 0.30,
          mpsLabel: "0.30M",
          ms: "76.54 ms",
          range: "72.98–78.65",
          badge: "1.0× baseline",
          kind: "ref",
        },
        {
          name: "Fixed Lift.decode",
          sub: "unproved",
          mps: 2.10,
          mpsLabel: "2.10M",
          ms: "10.89 ms",
          range: "10.16–12.91",
          badge: "7.0× vs Orig",
          kind: "slate",
        },
        {
          name: "HybridLift",
          sub: "Lift + FastRattle",
          mps: 2.16,
          mpsLabel: "2.16M",
          ms: "10.61 ms",
          range: "10.37–10.92",
          badge: "7.2× vs Orig",
          kind: "navy",
        },
        {
          name: "FastRattle",
          sub: "PROVED = X86.decode",
          mps: 18.86,
          mpsLabel: "18.86M insns/s",
          ms: "1.21 ms",
          range: "1.19–1.23",
          badge: "63.0× Orig · 9.0× Fixed",
          kind: "hero",
        },
      ],
    },
    {
      title: "Mixed Workload",
      meta: "23,900 insns (95.8% scalar + 4.2% CET/atomic/SIMD) · Checksum 80600",
      rows: [
        {
          name: "OrigRattle",
          sub: "X86.decode ref",
          mps: 0.30,
          mpsLabel: "0.30M",
          ms: "79.14 ms",
          range: "77.82–83.52",
          badge: "1.0× baseline",
          kind: "ref",
        },
        {
          name: "HybridLift",
          sub: "Lift + FastRattle",
          mps: 2.12,
          mpsLabel: "2.12M",
          ms: "11.27 ms",
          range: "10.56–12.27",
          badge: "7.0× vs Orig",
          kind: "navy",
        },
        {
          name: "Fixed Lift.decode",
          sub: "partial! rejects 9/239",
          mps: 2.29,
          mpsLabel: "2.29M*",
          ms: "10.43 ms",
          range: "checksum 77000*",
          badge: "Incomplete",
          kind: "partial",
        },
        {
          name: "FastRattle",
          sub: "PROVED = X86.decode",
          mps: 17.47,
          mpsLabel: "17.47M insns/s",
          ms: "1.37 ms",
          range: "1.34–1.44",
          badge: "57.8× Orig · 8.2× Hybrid",
          kind: "hero",
        },
      ],
    },
  ];

  const css = `
    .bench-panel {
      background: #ffffff;
      border: 1px solid var(--border);
      border-radius: 8px;
      padding: 9px 12px 8px;
      margin-bottom: 9px;
    }
    .bp-head {
      display: flex;
      align-items: baseline;
      justify-content: space-between;
      margin-bottom: 6px;
      padding-bottom: 5px;
      border-bottom: 1px solid #edf2f7;
    }
    .bp-title {
      font-size: 12.2px;
      font-weight: 700;
      color: #0f172a;
    }
    .bp-meta {
      font-size: 9.8px;
      color: var(--muted);
      font-family: var(--mono);
    }
    .chart-grid {
      display: flex;
      flex-direction: column;
      gap: 3px;
    }
    .bar-row {
      display: grid;
      grid-template-columns: 150px 1fr 226px;
      align-items: center;
      gap: 10px;
      padding: 3.5px 6px;
      border-radius: 6px;
    }
    .bar-row.hero {
      background: var(--emerald-bg);
      border: 1px solid var(--emerald-border);
      padding: 4.5px 6px;
    }
    .bar-row.partial {
      background: #fafafa;
      border: 1px dashed #cbd5e1;
    }
    .row-label {
      display: flex;
      flex-direction: column;
      line-height: 1.18;
    }
    .rl-name {
      font-family: var(--mono);
      font-size: 10.8px;
      font-weight: 700;
      color: var(--ink);
    }
    .bar-row.hero .rl-name { color: #065f46; }
    .bar-row.partial .rl-name { color: #64748b; }
    .rl-sub {
      font-size: 9.2px;
      color: var(--muted);
      margin-top: 1px;
    }
    .bar-row.hero .rl-sub { color: var(--emerald); font-weight: 650; }
    .bar-row.partial .rl-sub { color: var(--rose); font-weight: 600; }

    .track-wrap {
      position: relative;
      height: 22px;
      display: flex;
      align-items: center;
    }
    .grid-lines {
      position: absolute;
      inset: 0;
      pointer-events: none;
    }
    .gl {
      position: absolute;
      top: 0;
      bottom: 0;
      width: 1px;
      background: #e6edf4;
    }
    .bar-row.hero .gl { background: rgba(15, 118, 110, 0.14); }
    .bar {
      position: relative;
      z-index: 1;
      height: 17px;
      border-radius: 4px;
      min-width: 5px;
      display: flex;
      align-items: center;
      justify-content: flex-end;
      padding-right: 7px;
    }
    .bar-ref     { background: #94a3b8; }
    .bar-slate   { background: #64748b; }
    .bar-navy    { background: #2c6296; }
    .bar-hero    {
      background: linear-gradient(90deg, #0f766e 0%, #0d9488 100%);
      height: 19px;
      box-shadow: 0 1px 2px rgba(15, 118, 110, 0.22);
    }
    .bar-partial {
      background: repeating-linear-gradient(
        -45deg,
        #f1f5f9,
        #f1f5f9 4px,
        #e2e8f0 4px,
        #e2e8f0 8px
      );
      border: 1.5px dashed #94a3b8;
    }
    .val-in {
      color: #ffffff;
      font-size: 10.2px;
      font-weight: 700;
      font-family: var(--mono);
      letter-spacing: -0.01em;
      white-space: nowrap;
    }
    .val-out {
      position: relative;
      z-index: 1;
      margin-left: 7px;
      font-size: 10.2px;
      font-weight: 700;
      font-family: var(--mono);
      color: var(--ink);
      white-space: nowrap;
    }
    .bar-row.partial .val-out { color: #64748b; }

    .metrics-col {
      display: grid;
      grid-template-columns: 84px 1fr;
      align-items: center;
      gap: 8px;
    }
    .timing {
      display: flex;
      flex-direction: column;
      align-items: flex-end;
      line-height: 1.16;
      font-variant-numeric: tabular-nums;
      white-space: nowrap;
    }
    .t-med { font-size: 10.5px; font-weight: 700; color: var(--ink); font-family: var(--mono); }
    .bar-row.hero .t-med { color: #065f46; }
    .t-rng { font-size: 8.6px; color: var(--muted); font-family: var(--mono); }
    .bar-row.partial .t-rng { color: var(--rose); }
    .badge-slot {
      display: flex;
      justify-content: flex-end;
    }

    .axis-row {
      display: grid;
      grid-template-columns: 150px 1fr 226px;
      gap: 10px;
      padding: 3px 6px 0;
      align-items: center;
    }
    .axis-ticks {
      position: relative;
      height: 12px;
      font-size: 8.8px;
      font-family: var(--mono);
      color: #7b8794;
    }
    .axis-ticks span {
      position: absolute;
      transform: translateX(-50%);
      white-space: nowrap;
    }
    .axis-ticks span:first-child { transform: translateX(0); }
    .axis-ticks span:last-child  { transform: translateX(-100%); }
    .axis-right {
      display: grid;
      grid-template-columns: 84px 1fr;
      gap: 8px;
      font-size: 8.6px;
      color: #7b8794;
      font-family: var(--mono);
    }

    .proof-box {
      background: var(--emerald-bg);
      border: 1px solid var(--emerald-border);
      border-left: 4px solid var(--emerald);
      border-radius: 6px;
      padding: 8px 12px;
      display: flex;
      align-items: flex-start;
      gap: 9px;
    }
    .proof-icon {
      flex: 0 0 18px;
      height: 18px;
      border-radius: 50%;
      background: var(--emerald);
      color: #ffffff;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      font-size: 11px;
      font-weight: 800;
      margin-top: 1px;
    }
    .proof-text {
      font-size: 10.4px;
      line-height: 1.42;
      color: #134e4a;
    }
    .proof-text code {
      background: rgba(15, 118, 110, 0.1);
      padding: 0.5px 3.5px;
      border-radius: 3px;
      color: #064e3b;
      font-weight: 600;
    }
  `;

  function renderPanel(panel) {
    const rowsHtml = panel.rows
      .map((r) => {
        const pct = Math.min(100, (r.mps / MAX_M) * 100);
        const inside = pct >= 40;
        const badgeClass =
          r.kind === "hero"
            ? "pill-emerald"
            : r.kind === "partial"
            ? "pill-rose"
            : r.kind === "navy"
            ? "pill-navy"
            : "pill-slate";
        return `
        <div class="bar-row ${r.kind}">
          <div class="row-label">
            <span class="rl-name">${r.name}</span>
            <span class="rl-sub">${r.sub}</span>
          </div>
          <div class="track-wrap">
            <div class="grid-lines">
              <div class="gl" style="left:0%"></div>
              <div class="gl" style="left:25%"></div>
              <div class="gl" style="left:50%"></div>
              <div class="gl" style="left:75%"></div>
              <div class="gl" style="left:100%"></div>
            </div>
            <div class="bar bar-${r.kind}" style="width:${pct.toFixed(2)}%;">
              ${inside ? `<span class="val-in">${r.mpsLabel}</span>` : ""}
            </div>
            ${!inside ? `<span class="val-out">${r.mpsLabel} insns/s</span>` : ""}
          </div>
          <div class="metrics-col">
            <div class="timing">
              <span class="t-med">${r.ms}</span>
              <span class="t-rng">${r.range}</span>
            </div>
            <div class="badge-slot">
              <span class="pill ${badgeClass}">${r.badge}</span>
            </div>
          </div>
        </div>`;
      })
      .join("");

    return `
    <div class="bench-panel">
      <div class="bp-head">
        <span class="bp-title">${panel.title}</span>
        <span class="bp-meta">${panel.meta}</span>
      </div>
      <div class="chart-grid">${rowsHtml}</div>
      <div class="axis-row">
        <div style="font-size:8.6px;color:#7b8794;font-family:var(--mono);">throughput (M insns/s)</div>
        <div class="axis-ticks">
          <span style="left:0%">0</span>
          <span style="left:25%">5M</span>
          <span style="left:50%">10M</span>
          <span style="left:75%">15M</span>
          <span style="left:100%">20M</span>
        </div>
        <div class="axis-right">
          <span style="text-align:right;">median / range</span>
          <span style="text-align:right;">speedup</span>
        </div>
      </div>
    </div>`;
  }

  const html = `
  <div id="figure">
    <div class="fig-header">
      <div class="kicker-row">
        <span class="kicker">Decoder Benchmark · Proved Fast Path</span>
        <span class="kicker-meta">higher throughput is better · true zero baseline</span>
      </div>
      <div class="fig-title">Native x86-64 Decode Throughput (Warmed Multi-Trial Benchmark)</div>
      <div class="fig-subtitle">Compiled Lean v4.36.0-rc2 · 2 warmup trials + 10 timed trials (median + min–max range) · Checksum parity verified</div>
    </div>

    ${panels.map(renderPanel).join("")}

    <div class="proof-box">
      <div class="proof-icon">✓</div>
      <div class="proof-text">
        <strong>Kernel-Proved Equivalence (0 <code>sorry</code>):</strong>
        <code>fastDecodeAt_eq_decodeRattleAt</code> &amp; general <code>fastDecodeAtFor_eq</code> ·
        Axioms strictly <code>[propext, Classical.choice, Quot.sound]</code> (no <code>bv_decide</code>, no <code>native_decide</code>) ·
        <code>vendor/x86/</code> untouched.
      </div>
    </div>

    <div class="fig-footer">
      <span class="cta">${LINK_ICON} Click image for FastDecode.lean proof &amp; benchmark code</span>
      <span class="src">FastDecode.lean · FastDecode/Tables.lean · FastDecode/Head.lean</span>
    </div>
  </div>`;

  return wrapDoc(css, html);
}

// ============================================================================
// FIGURE 3: scope-and-trust-matrix.png
// ============================================================================
function buildScopeAndTrustMatrix() {
  const css = `
    .ledger-grid {
      display: grid;
      grid-template-columns: repeat(3, 1fr);
      gap: 12px;
      align-items: stretch;
    }
    .col-card {
      border-radius: 8px;
      border: 1px solid var(--border);
      overflow: hidden;
      display: flex;
      flex-direction: column;
      background: #ffffff;
    }
    .col-card.em { border-color: var(--emerald-border); }
    .col-card.am { border-color: var(--amber-border); }
    .col-card.rs { border-color: var(--rose-border); }

    .col-head {
      padding: 10px 12px 9px;
      border-bottom: 1px solid transparent;
    }
    .col-card.em .col-head { background: var(--emerald-bg); border-bottom-color: var(--emerald-border); }
    .col-card.am .col-head { background: var(--amber-bg);   border-bottom-color: var(--amber-border); }
    .col-card.rs .col-head { background: var(--rose-bg);    border-bottom-color: var(--rose-border); }

    .col-tag {
      font-size: 9px;
      font-weight: 750;
      letter-spacing: 0.08em;
      text-transform: uppercase;
      display: flex;
      align-items: center;
      gap: 5px;
      margin-bottom: 2px;
    }
    .col-card.em .col-tag { color: var(--emerald); }
    .col-card.am .col-tag { color: var(--amber); }
    .col-card.rs .col-tag { color: var(--rose); }

    .dot {
      width: 7px;
      height: 7px;
      border-radius: 50%;
      display: inline-block;
    }
    .col-card.em .dot { background: var(--emerald); }
    .col-card.am .dot { background: var(--amber); }
    .col-card.rs .dot { background: var(--rose); }

    .col-title {
      font-size: 13.5px;
      font-weight: 750;
      color: #0f172a;
      line-height: 1.2;
    }
    .col-items {
      padding: 8px 11px 10px;
      display: flex;
      flex-direction: column;
      flex: 1;
    }
    .item {
      padding: 7px 0;
      border-bottom: 1px solid #edf2f7;
    }
    .item:first-child { padding-top: 2px; }
    .item:last-child  { border-bottom: none; padding-bottom: 2px; }
    .item-h {
      font-size: 11px;
      font-weight: 700;
      color: #0f172a;
      margin-bottom: 2px;
      line-height: 1.28;
    }
    .item-p {
      font-size: 10.3px;
      line-height: 1.38;
      color: var(--body);
    }
    .item-p code, .item-h code {
      background: #f1f5f9;
      padding: 0.5px 3px;
      border-radius: 3px;
      font-size: 9.4px;
      color: #0f172a;
    }
    .col-card.em .item-p code { background: #ecfdf5; color: #065f46; }
    .col-card.am .item-p code { background: #fffbeb; color: #92400e; }
    .col-card.rs .item-p code { background: #f1f5f9; color: #334155; }

    .col-foot {
      margin-top: auto;
      padding: 7px 11px;
      font-size: 9.5px;
      font-weight: 600;
      border-top: 1px solid #edf2f7;
    }
    .col-card.em .col-foot { background: #f6fefb; color: var(--emerald); border-top-color: #d1fae5; }
    .col-card.am .col-foot { background: #fffdf5; color: var(--amber);   border-top-color: #fef3c7; }
    .col-card.rs .col-foot { background: #f8fafc; color: var(--slate);   border-top-color: #e2e8f0; }
  `;

  const html = `
  <div id="figure">
    <div class="fig-header">
      <div class="kicker-row">
        <span class="kicker">Verification Ledger · Honest Trust Boundary</span>
        <span class="kicker-meta">proved ≠ tested ≠ trusted</span>
      </div>
      <div class="fig-title">Verification Ledger: What Is Proved, Tested, and Still Trusted</div>
      <div class="fig-subtitle">Clear separation between kernel-checked theorems, empirical differential checks, and the remaining trusted computing base</div>
    </div>

    <div class="ledger-grid">
      <!-- Column 1: Proved -->
      <div class="col-card em">
        <div class="col-head">
          <div class="col-tag"><span class="dot"></span>0 sorry · Mechanized</div>
          <div class="col-title">Kernel-Proved Today</div>
        </div>
        <div class="col-items">
          <div class="item">
            <div class="item-h"><code>FastDecode</code> (MachineChecked)</div>
            <div class="item-p"><code>fastDecodeAt_eq_decodeRattleAt</code> &amp; <code>fastDecodeAtFor_eq</code>. Axioms strictly <code>[propext, Classical.choice, Quot.sound]</code> only.</div>
          </div>
          <div class="item">
            <div class="item-h"><code>MachineChecked</code> x86-64</div>
            <div class="item-p"><code>X86.subsetMonotone</code> instantiated + <strong>6</strong> starter Layer 0→0.5 lift proofs (<code class="nowrap">+ bv_decide</code>).</div>
          </div>
          <div class="item">
            <div class="item-h"><code>MachineChecked</code> RISC-V</div>
            <div class="item-p"><strong>79</strong> C/Rust functions proved on machine alone (per upstream <code>ROADMAP.md</code>; no whole program).</div>
          </div>
          <div class="item">
            <div class="item-h"><code>lean-bincheck</code></div>
            <div class="item-p"><strong>15</strong> instruction refinements (<code class="nowrap">+ bv_decide</code>) + <strong>5</strong> <code>X86.encodeDecodes</code> proofs + <code>sail_taint_sound</code> over <code>LeanBinCheck.Sail</code>.</div>
          </div>
        </div>
        <div class="col-foot">Checked by Lean's type-checking kernel</div>
      </div>

      <!-- Column 2: Tested -->
      <div class="col-card am">
        <div class="col-head">
          <div class="col-tag"><span class="dot"></span>Not Mechanically Proved</div>
          <div class="col-title">Tested / Audited</div>
        </div>
        <div class="col-items">
          <div class="item">
            <div class="item-h"><code>RattleLift</code> (<code>X86.Instr → Lprog</code>)</div>
            <div class="item-p">Lifting beyond the 6 starter proofs: <strong>229/229</strong> curated + <strong>30/30</strong> unlocked + <code>atomic_bump</code> Pancake output.</div>
          </div>
          <div class="item">
            <div class="item-h">Differential Sweeps</div>
            <div class="item-p"><strong>93,696</strong>-probe opcode sweep (<code>0</code> post-fix diffs) &amp; <strong>8,000</strong> random byte streams.</div>
          </div>
          <div class="item">
            <div class="item-h"><code>lean-bincheck</code> CLI &amp; Sail</div>
            <div class="item-p"><code>main</code> (<code>objdump</code> linter, fail-closed, no proof) &amp; unrefined <code>LeanBinCheck.Sail</code> instructions.</div>
          </div>
          <div class="item">
            <div class="item-h">Compiler → Checker E2E Runs</div>
            <div class="item-p"><code>secret-v1</code>, <code class="nowrap">feat/emit-secret-manifest</code>, &amp; <code>verification</code> runs (<code>silo_e2e</code>, <code>silo_lake_e2e</code>).</div>
          </div>
        </div>
        <div class="col-foot">High empirical confidence, zero proof term</div>
      </div>

      <!-- Column 3: Trusted / Out of Scope -->
      <div class="col-card rs">
        <div class="col-head">
          <div class="col-tag"><span class="dot"></span>Remaining TCB &amp; Boundaries</div>
          <div class="col-title">Still Trusted / Out of Scope</div>
        </div>
        <div class="col-items">
          <div class="item">
            <div class="item-h">Lean Kernel &amp; SAT Backends</div>
            <div class="item-p">Lean kernel (+ <code>bv_decide</code> where noted; <em>not</em> used in <code>FastDecode</code>).</div>
          </div>
          <div class="item">
            <div class="item-h">Rattle <code>X86</code> ↔ Silicon</div>
            <div class="item-p">Match against physical Intel/AMD silicon is tested by Rattle's authors, not proved.</div>
          </div>
          <div class="item">
            <div class="item-h">Clang/LLVM <code>-O3</code>, ELF &amp; Manifest</div>
            <div class="item-p">Lean stops at <code>.c</code> (barriers/<code>volatile</code> are defensive); ELF loader &amp; <code>.secret.json</code> manifest accuracy trusted.</div>
          </div>
          <div class="item">
            <div class="item-h">Hardware Timing / Microarch</div>
            <div class="item-p">Speculation, OS-enabled <code>DOITM</code> / <code>PSTATE.DIT</code>, DMP, Hertzbleed, power/EM. Checker allows <strong>74</strong> scalar Intel DOIT mnemonics.</div>
          </div>
        </div>
        <div class="col-foot">Assumed or outside software-level scope</div>
      </div>
    </div>

    <div class="fig-footer">
      <span class="cta">${LINK_ICON} Click image for BareMachine.lean &amp; verification scope sources</span>
      <span class="src">BareMachine.lean · Soundness.lean · Doit.lean · ROADMAP.md</span>
    </div>
  </div>`;

  return wrapDoc(css, html);
}

// ============================================================================
// FIGURE 4: pipeline-architecture.png
// ============================================================================
function buildPipelineArchitecture() {
  const css = `
    .old-strip {
      background: #fff9f9;
      border: 1px dashed #fca5a5;
      border-radius: 7px;
      padding: 8px 11px;
      margin-bottom: 13px;
    }
    .strip-label {
      font-size: 9px;
      font-weight: 750;
      letter-spacing: 0.09em;
      text-transform: uppercase;
      color: var(--rose);
      margin-bottom: 6px;
      display: flex;
      align-items: center;
      justify-content: space-between;
    }
    .old-flow {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 4px;
    }
    .old-node {
      background: #ffffff;
      border: 1px solid #e2e8f0;
      border-radius: 5px;
      padding: 4.5px 7px;
      text-align: center;
      flex: 1;
    }
    .old-node.warn { border-color: #fecaca; background: #fef2f2; }
    .old-node .on-t { font-size: 10.2px; font-weight: 700; color: var(--ink); }
    .old-node .on-s { font-size: 8.8px; color: var(--rose); margin-top: 1px; }
    .old-node .on-s sup { font-size: 7.4px; }
    .old-arr { color: #b91c1c; font-weight: 700; font-size: 11px; flex: 0 0 auto; }

    .section-divider {
      display: flex;
      align-items: center;
      gap: 8px;
      margin-bottom: 10px;
    }
    .section-divider span {
      font-size: 9.5px;
      font-weight: 750;
      letter-spacing: 0.09em;
      text-transform: uppercase;
      color: var(--navy);
      white-space: nowrap;
    }
    .section-divider::after {
      content: "";
      flex: 1;
      height: 1px;
      background: #d8e1ea;
    }

    .stage {
      position: relative;
      width: 100%;
    }
    #arrows-svg {
      position: absolute;
      inset: 0;
      width: 100%;
      height: 100%;
      pointer-events: none;
      overflow: visible;
      z-index: 2;
    }
    .row-top {
      display: grid;
      grid-template-columns: 1.02fr 1.24fr 0.90fr;
      gap: 26px;
      margin-bottom: 42px;
      position: relative;
      z-index: 1;
    }
    .row-bot {
      display: grid;
      grid-template-columns: 0.88fr 1.38fr 0.88fr;
      gap: 26px;
      position: relative;
      z-index: 1;
    }
    .node {
      border-radius: 8px;
      border: 1.25px solid var(--border);
      background: #ffffff;
      padding: 9px 11px 10px;
      display: flex;
      flex-direction: column;
      gap: 4px;
    }
    .node-navy  { background: var(--navy-tint); border-color: var(--navy-border); }
    .node-amber { background: var(--amber-bg);  border: 1.5px dashed #d97706; }
    .node-slate { background: var(--tint);      border-color: var(--slate-border); }
    .node-gate  {
      background: var(--emerald-bg);
      border: 1.5px solid var(--emerald);
      box-shadow: 0 2px 6px rgba(15, 118, 110, 0.09);
    }
    .node-out {
      background: #0f766e;
      border: 1.5px solid #0f766e;
      color: #ffffff;
    }
    .n-kicker {
      font-size: 8.6px;
      font-weight: 750;
      letter-spacing: 0.08em;
      text-transform: uppercase;
      color: var(--navy);
    }
    .node-amber .n-kicker { color: var(--amber); }
    .node-slate .n-kicker { color: var(--slate); }
    .node-gate  .n-kicker { color: var(--emerald); }
    .node-out   .n-kicker { color: #a7f3d0; }

    .n-title {
      font-size: 12.2px;
      font-weight: 750;
      color: #0f172a;
      line-height: 1.2;
    }
    .node-out .n-title { color: #ffffff; font-size: 13px; }

    .n-list {
      list-style: none;
      display: flex;
      flex-direction: column;
      gap: 3px;
      margin-top: 2px;
    }
    .n-list li {
      font-size: 9.7px;
      line-height: 1.36;
      color: var(--body);
      padding-left: 9px;
      position: relative;
    }
    .n-list li::before {
      content: "•";
      position: absolute;
      left: 0;
      color: var(--navy);
      font-weight: 700;
    }
    .node-amber .n-list li::before { color: var(--amber); }
    .node-slate .n-list li::before { color: var(--slate); }
    .node-gate  .n-list li::before { color: var(--emerald); }
    .node-out   .n-list li { color: #ecfdf5; }
    .node-out   .n-list li::before { color: #6ee7b7; }

    .node code {
      background: rgba(15, 23, 42, 0.07);
      padding: 0.5px 3px;
      border-radius: 3px;
      font-size: 9px;
      color: #0f172a;
      white-space: nowrap;
    }
    .node-gate code { background: rgba(15, 118, 110, 0.12); color: #064e3b; }
    .node-out code  { background: rgba(255, 255, 255, 0.16); color: #ffffff; }
  `;

  const html = `
  <div id="figure">
    <div class="fig-header">
      <div class="kicker-row">
        <span class="kicker">End-to-End Architecture</span>
        <span class="kicker-meta">opt-in contracts · post-link verification</span>
      </div>
      <div class="fig-title">Closing the Loop: Opt-In Compiler Contracts + Formal Binary Gate</div>
      <div class="fig-subtitle">Carrying uniqueness and secrecy contracts across an untrusted -O3 backend into a proved x86-64 decoder and gate</div>
    </div>

    <!-- OLD SPLIT -->
    <div class="old-strip">
      <div class="strip-label">
        <span>The Old Split (Broken Trust Chain)</span>
        <span style="font-family:var(--mono);font-weight:600;">source proof &amp; runtime binary diverge</span>
      </div>
      <div class="old-flow">
        <div class="old-node"><div class="on-t">Source</div><div class="on-s" style="color:var(--muted);">intent &amp; invariants</div></div>
        <span class="old-arr">→</span>
        <div class="old-node warn"><div class="on-t">Source-Only Proof</div><div class="on-s">trusts compiler</div></div>
        <span class="old-arr">→</span>
        <div class="old-node warn"><div class="on-t">-O3 Compiler</div><div class="on-s">erases contracts</div></div>
        <span class="old-arr">→</span>
        <div class="old-node"><div class="on-t">Binary</div><div class="on-s" style="color:var(--muted);">shipped ELF</div></div>
        <span class="old-arr">→</span>
        <div class="old-node warn"><div class="on-t">Fuzzing</div><div class="on-s">samples 2<sup>−224</sup> blind spots</div></div>
      </div>
    </div>

    <div class="section-divider"><span>Contract-Carrying Compiler + Formal Binary Gate</span></div>

    <div class="stage" id="stage">
      <svg id="arrows-svg"></svg>

      <div class="row-top">
        <div class="node node-navy" id="n-lean">
          <div class="n-kicker">1 · Lean 4 Patch Set</div>
          <div class="n-title">Opt-In Contracts</div>
          <ul class="n-list">
            <li><code>@*</code> Uniqueness (<code>uniqueness-v2</code>)</li>
            <li><code>@[secret]</code> Confidentiality (<code>secret-v1</code>)</li>
            <li>Proofs stay clean outside kernel</li>
          </ul>
        </div>

        <div class="node node-navy" id="n-emit">
          <div class="n-kicker">2 · Defensive C + Manifest</div>
          <div class="n-title">EmitC + <code>lean.h</code></div>
          <ul class="n-list">
            <li><code>lean_ct_barrier_u64</code>, <code>lean_memzero_explicit</code> + clobber</li>
            <li><code>zero_call_used_regs</code>, <code>no-sse</code></li>
            <li>Emits <code>.secret.json</code>:<br/><code>feat/emit-secret-manifest</code>, <code>secret-compiler</code></li>
          </ul>
        </div>

        <div class="node node-amber" id="n-clang">
          <div class="n-kicker">3 · Untrusted Backend</div>
          <div class="n-title">Clang <code>-O3</code> + Link</div>
          <ul class="n-list">
            <li>Clang <code>-O3</code> + Assembler + Linker</li>
            <li>Optimizations may break source invariants</li>
            <li>Produces shipped x86-64 ELF binary</li>
          </ul>
        </div>
      </div>

      <div class="row-bot">
        <div class="node node-slate" id="n-models">
          <div class="n-kicker">Open CPU Models</div>
          <div class="n-title">Formal ISA Semantics</div>
          <ul class="n-list">
            <li><strong>Rattle <code>X86</code></strong> (Apache-2.0, Lean 4)</li>
            <li><code>arm64-semantics</code> (DeepMind)</li>
            <li><code>riscv-zkvm</code></li>
          </ul>
        </div>

        <div class="node node-gate" id="n-gate">
          <div class="n-kicker">4 · Formal Binary Gate</div>
          <div class="n-title">Post-Link Verification</div>
          <ul class="n-list">
            <li><strong><code>FastDecode</code></strong> — proved = <code>X86.decode</code> (18.9M insns/s)</li>
            <li><strong><code>lean-bincheck</code></strong> — DOIT 74 ops, no secret branches/addrs, zeroization</li>
            <li><strong><code>MachineChecked</code></strong> — <code>Lprog</code> / Pancake lifting</li>
          </ul>
        </div>

        <div class="node node-out" id="n-out">
          <div class="n-kicker">Verified Artifact</div>
          <div class="n-title">Checked Binary</div>
          <ul class="n-list">
            <li>Compiler removed from decoder &amp; gate trust</li>
            <li>Targets timing &amp; side-channel checks open on Rattle's roadmap</li>
          </ul>
        </div>
      </div>
    </div>

    <div class="fig-footer">
      <span class="cta">${LINK_ICON} Click image for end-to-end compiler &amp; binary-gate examples</span>
      <span class="src">examples/silo_e2e · uniqueness-v2 · secret-v1 · lean-bincheck</span>
    </div>
  </div>`;

  const script = `
    (function drawArrows() {
      const stage = document.getElementById("stage");
      const svg = document.getElementById("arrows-svg");
      const sr = stage.getBoundingClientRect();
      svg.setAttribute("viewBox", "0 0 " + sr.width + " " + sr.height);

      const NS = "http://www.w3.org/2000/svg";
      const el = (tag, attrs) => {
        const node = document.createElementNS(NS, tag);
        for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v);
        return node;
      };

      const defs = el("defs", {});
      const markers = [
        ["arr-navy", "#174d80"],
        ["arr-amber", "#b45309"],
        ["arr-em", "#0f766e"],
        ["arr-slate", "#475569"],
      ];
      for (const [id, color] of markers) {
        const m = el("marker", {
          id, viewBox: "0 0 10 10", refX: "8.5", refY: "5",
          markerWidth: "6", markerHeight: "6", orient: "auto-start-reverse"
        });
        m.appendChild(el("path", { d: "M 0 1.2 L 9 5 L 0 8.8 z", fill: color }));
        defs.appendChild(m);
      }
      svg.appendChild(defs);

      const box = (id) => {
        const r = document.getElementById(id).getBoundingClientRect();
        return {
          l: r.left - sr.left,
          r: r.right - sr.left,
          t: r.top - sr.top,
          b: r.bottom - sr.top,
          cx: (r.left + r.right) / 2 - sr.left,
          cy: (r.top + r.bottom) / 2 - sr.top,
        };
      };

      const bLean   = box("n-lean");
      const bEmit   = box("n-emit");
      const bClang  = box("n-clang");
      const bModels = box("n-models");
      const bGate   = box("n-gate");
      const bOut    = box("n-out");

      const addPath = (d, color, markerId, dashed = false) => {
        const attrs = {
          d, fill: "none", stroke: color, "stroke-width": "1.75",
          "stroke-linecap": "round", "stroke-linejoin": "round",
          "marker-end": "url(#" + markerId + ")"
        };
        if (dashed) attrs["stroke-dasharray"] = "4 3";
        svg.appendChild(el("path", attrs));
      };

      const addLabel = (x, y, text, color, bg = "#ffffff", border = "#d8e1ea") => {
        const g = el("g", {});
        const padX = 6, h = 16;
        const approxW = text.length * 5.25 + padX * 2;
        g.appendChild(el("rect", {
          x: x - approxW / 2, y: y - h / 2, width: approxW, height: h,
          rx: "8", fill: bg, stroke: border, "stroke-width": "1"
        }));
        const t = el("text", {
          x, y: y + 3.2, "text-anchor": "middle",
          "font-family": '"SF Mono", ui-monospace, Menlo, monospace',
          "font-size": "8.8", "font-weight": "650", fill: color
        });
        t.textContent = text;
        g.appendChild(t);
        svg.appendChild(g);
      };

      // 1. Lean -> EmitC
      addPath("M " + (bLean.r + 1) + " " + bLean.cy + " L " + (bEmit.l - 3) + " " + bEmit.cy, "#174d80", "arr-navy");

      // 2. EmitC -> Clang (.c)
      addPath("M " + (bEmit.r + 1) + " " + bEmit.cy + " L " + (bClang.l - 3) + " " + bClang.cy, "#174d80", "arr-navy");
      addLabel((bEmit.r + bClang.l) / 2, bEmit.cy - 14, ".c", "#174d80", "#eef5fc", "#bfd6ec");

      // 3. EmitC -> Gate (.secret.json manifest): straight vertical dashed drop inside overlapping span
      const midY = (bEmit.b + bGate.t) / 2;
      const manifestX = Math.max(bEmit.l + 55, bGate.l + 68);
      addPath(
        "M " + manifestX + " " + (bEmit.b + 1) +
        " L " + manifestX + " " + (bGate.t - 3),
        "#174d80", "arr-navy", true
      );
      addLabel(manifestX, midY, ".secret.json", "#174d80", "#eef5fc", "#bfd6ec");

      // 4. Clang -> Gate (shipped ELF binary): smooth rounded orthogonal path
      const gateRightX = bGate.cx + 68;
      const r = 7;
      addPath(
        "M " + bClang.cx + " " + (bClang.b + 1) +
        " L " + bClang.cx + " " + (midY - r) +
        " Q " + bClang.cx + " " + midY + " " + (bClang.cx - r) + " " + midY +
        " L " + (gateRightX + r) + " " + midY +
        " Q " + gateRightX + " " + midY + " " + gateRightX + " " + (midY + r) +
        " L " + gateRightX + " " + (bGate.t - 3),
        "#b45309", "arr-amber"
      );
      addLabel((bClang.cx + gateRightX) / 2, midY, "x86-64 ELF binary", "#b45309", "#fffbeb", "#fde68a");

      // 5. Open CPU Models -> Gate
      addPath("M " + (bModels.r + 1) + " " + bModels.cy + " L " + (bGate.l - 3) + " " + bGate.cy, "#475569", "arr-slate");

      // 6. Gate -> Checked Binary
      addPath("M " + (bGate.r + 1) + " " + bGate.cy + " L " + (bOut.l - 3) + " " + bOut.cy, "#0f766e", "arr-em");
    })();
  `;

  return wrapDoc(css, html, script);
}

// ============================================================================
// FIGURE 5: vendoring-and-upstream.png
// ============================================================================
function buildVendoringAndUpstream() {
  const css = `
    .cols {
      display: grid;
      grid-template-columns: 0.96fr 1.04fr;
      gap: 14px;
      align-items: stretch;
    }
    .card {
      background: #ffffff;
      border: 1px solid var(--border);
      border-radius: 8px;
      overflow: hidden;
      display: flex;
      flex-direction: column;
    }
    .card-head {
      padding: 9px 12px;
      border-bottom: 1px solid var(--border);
      background: var(--tint);
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
      min-height: 48px;
    }
    .card-head.navy { background: var(--navy-tint); border-bottom-color: var(--navy-border); }
    .ch-title { font-size: 12.2px; font-weight: 750; color: #0f172a; line-height: 1.2; }
    .ch-sub { font-size: 9.4px; font-family: var(--mono); color: var(--navy); margin-top: 2px; line-height: 1.2; }
    .card-body {
      padding: 11px 12px;
      display: flex;
      flex-direction: column;
      gap: 7px;
      flex: 1;
    }
    .step-box {
      border-radius: 6px;
      padding: 8px 10px;
      border: 1px solid var(--border);
      background: var(--tint);
    }
    .step-box.navy { background: var(--navy-tint);  border-color: var(--navy-border); }
    .step-box.em   { background: var(--emerald-bg); border-color: var(--emerald-border); }
    .sb-tag {
      font-size: 8.8px;
      font-weight: 750;
      text-transform: uppercase;
      letter-spacing: 0.08em;
      color: var(--slate);
      margin-bottom: 2px;
    }
    .step-box.navy .sb-tag { color: var(--navy); }
    .step-box.em   .sb-tag { color: var(--emerald); }
    .sb-main {
      font-size: 10.6px;
      line-height: 1.38;
      color: var(--ink);
    }
    .sb-main code {
      background: rgba(15, 23, 42, 0.06);
      padding: 0.5px 3px;
      border-radius: 3px;
      font-size: 9.4px;
      color: #0f172a;
      white-space: nowrap;
    }
    .down-arrow {
      text-align: center;
      color: var(--navy);
      font-size: 10px;
      line-height: 1;
      margin: -3px 0;
      font-weight: 700;
    }
    .stat-row {
      display: grid;
      grid-template-columns: repeat(5, 1fr);
      gap: 4px;
      margin-top: 7px;
    }
    .mini-stat {
      background: #ffffff;
      border: 1px solid #a7f3d0;
      border-radius: 5px;
      padding: 4.5px 3px;
      text-align: center;
    }
    .ms-v { font-size: 10.8px; font-weight: 750; color: var(--emerald); line-height: 1.15; }
    .ms-k { font-size: 8px; color: var(--muted); margin-top: 1px; }

    .meta-block {
      margin-top: auto;
      background: #f8fafc;
      border: 1px solid #e2e8f0;
      border-radius: 6px;
      padding: 8px 9px;
      display: flex;
      flex-direction: column;
      gap: 6px;
    }
    .mb-row {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 6px;
      font-size: 9.6px;
      color: var(--body);
    }
    .mb-lbl { font-weight: 700; color: var(--ink); white-space: nowrap; }
    .pill-group { display: flex; flex-wrap: nowrap; gap: 3.5px; justify-content: flex-end; }
    .pill-sm { padding: 1.5px 5.5px; font-size: 8.8px; }

    .up-list {
      list-style: none;
      display: flex;
      flex-direction: column;
      gap: 6px;
      flex: 1;
      justify-content: space-between;
    }
    .up-item {
      display: flex;
      align-items: flex-start;
      gap: 8px;
      padding: 6.5px 8px;
      background: #fafcfe;
      border: 1px solid #e5edf5;
      border-radius: 6px;
    }
    .up-num {
      flex: 0 0 19px;
      height: 19px;
      border-radius: 50%;
      background: var(--navy);
      color: #ffffff;
      font-size: 10px;
      font-weight: 750;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      margin-top: 1px;
    }
    .up-text {
      font-size: 10.3px;
      line-height: 1.37;
      color: var(--body);
    }
    .up-text strong { color: #0f172a; }
    .up-text code {
      background: rgba(15, 23, 42, 0.06);
      padding: 0.5px 3px;
      border-radius: 3px;
      font-size: 9.2px;
      color: #0f172a;
      white-space: nowrap;
    }
    .speed-chip {
      display: inline-block;
      background: var(--emerald-bg);
      color: var(--emerald);
      border: 1px solid var(--emerald-border);
      border-radius: 4px;
      padding: 0 4px;
      font-weight: 750;
      font-size: 9.5px;
      white-space: nowrap;
    }
  `;

  const html = `
  <div id="figure">
    <div class="fig-header">
      <div class="kicker-row">
        <span class="kicker">Vendoring &amp; Upstream Findings</span>
        <span class="kicker-meta">Apache-2.0 · zero external Lake deps</span>
      </div>
      <div class="fig-title">Vendoring Rattle's x86-64 Model &amp; Upstream Findings</div>
      <div class="fig-subtitle">Repeatable sparse-clone sync into a self-contained Lake package, plus six concrete improvements for anthropics/rattle</div>
    </div>

    <div class="cols">
      <!-- LEFT CARD: Vendoring -->
      <div class="card">
        <div class="card-head navy">
          <div>
            <div class="ch-title">Repeatable Sparse-Clone Vendoring</div>
            <div class="ch-sub">scripts/sync-rattle-x86.sh</div>
          </div>
          <span class="pill pill-navy">Pinned SHA</span>
        </div>
        <div class="card-body">
          <div class="step-box">
            <div class="sb-tag">1 · Upstream Pin</div>
            <div class="sb-main">
              <code>anthropics/rattle</code> @ <code>3237c149</code><br/>
              151 MB monorepo · 43 relative XED symlinks
            </div>
          </div>
          <div class="down-arrow">▼</div>

          <div class="step-box navy">
            <div class="sb-tag">2 · Sparse Fetch &amp; Dereference</div>
            <div class="sb-main">
              Sparse <code>--no-cone</code> fetch (<strong>465</strong> git objects) + dereference symlinks → <code>vendor/x86/</code>
            </div>
          </div>
          <div class="down-arrow">▼</div>

          <div class="step-box em">
            <div class="sb-tag">3 · Self-Contained Lake Package</div>
            <div class="sb-main">
              Apache-2.0 + Intel XED <code>NOTICE</code> preserved<br/>
              Clean Lake target: <code>globs = ["X86"]</code>
            </div>
            <div class="stat-row">
              <div class="mini-stat"><div class="ms-v">415</div><div class="ms-k">Lean files</div></div>
              <div class="mini-stat"><div class="ms-v">~61k</div><div class="ms-k">60,964 LOC</div></div>
              <div class="mini-stat"><div class="ms-v">3.5 MB</div><div class="ms-k">package</div></div>
              <div class="mini-stat"><div class="ms-v">0</div><div class="ms-k">symlinks</div></div>
              <div class="mini-stat"><div class="ms-v">0</div><div class="ms-k">ext deps</div></div>
            </div>
          </div>

          <div class="meta-block">
            <div class="mb-row">
              <span class="mb-lbl">Builds cleanly on:</span>
              <div class="pill-group">
                <span class="pill pill-emerald pill-sm">v4.35.0</span>
                <span class="pill pill-emerald pill-sm">v4.36.0-rc2</span>
                <span class="pill pill-emerald pill-sm">v4.38.0-pre</span>
              </div>
            </div>
            <div class="mb-row" style="padding-top:5px;border-top:1px solid #e2e8f0;align-items:flex-start;">
              <span class="mb-lbl">Alongside in<br/>MachineChecked:</span>
              <div style="text-align:right;font-size:9.5px;line-height:1.4;color:var(--body);">
                <code>arm64-semantics</code> (Google DeepMind)<br/>
                <code>riscv-zkvm</code>
              </div>
            </div>
          </div>
        </div>
      </div>

      <!-- RIGHT CARD: 6 Upstream Improvements -->
      <div class="card">
        <div class="card-head">
          <div>
            <div class="ch-title">6 Upstream Improvements</div>
            <div class="ch-sub" style="color:var(--muted);">anthropics/rattle · Lean ≥ 4.36</div>
          </div>
          <span class="pill pill-emerald">0 semantic bugs</span>
        </div>
        <div class="card-body">
          <ol class="up-list">
            <li class="up-item">
              <span class="up-num">1</span>
              <div class="up-text"><strong>Lean ≥ 4.36 <code>Proved.lean</code> false positive:</strong> <code>*.ctorIdx</code> → <code>*.ctorIdx._impl</code> across <strong>91</strong> modules.</div>
            </li>
            <li class="up-item">
              <span class="up-num">2</span>
              <div class="up-text"><strong>Decoder bottlenecks:</strong> <code>linesByByte</code> (<code>List.getD</code>), <code>Head.withPrefix</code> allocs, <code>byTwoBits</code> / <code>decodeLenient</code> — external <code>FastDecode</code> hit <span class="speed-chip">58–63×</span>.</div>
            </li>
            <li class="up-item">
              <span class="up-num">3</span>
              <div class="up-text"><strong>Streaming parser helper:</strong> add <code>Parser.runPrefix</code> entrypoint (<code>Parser.lean:83–86</code>).</div>
            </li>
            <li class="up-item">
              <span class="up-num">4</span>
              <div class="up-text"><strong>Standalone Lake package:</strong> deref 43 XED symlinks; move <code>X86Example</code> out of <code>defaultTargets</code>.</div>
            </li>
            <li class="up-item">
              <span class="up-num">5</span>
              <div class="up-text"><strong>Debug printing instances:</strong> add <code>Repr</code> / <code>ToString</code> on <code>X86.Instr</code>.</div>
            </li>
            <li class="up-item">
              <span class="up-num">6</span>
              <div class="up-text"><strong>Toolchain warning cleanup:</strong> clear ~<strong>55</strong> Lean 4.35/4.36 deprecation warnings across <code>X86/Proofs/</code>.</div>
            </li>
          </ol>
        </div>
      </div>
    </div>

    <div class="fig-footer">
      <span class="cta">${LINK_ICON} Click image for scripts/sync-rattle-x86.sh &amp; vendoring setup</span>
      <span class="src">scripts/sync-rattle-x86.sh · vendor/x86/UPSTREAM_REV</span>
    </div>
  </div>`;

  return wrapDoc(css, html);
}

// ============================================================================
// FIGURE 6: lean-silicon-roadmap.png
// ============================================================================
function buildLeanSiliconRoadmap() {
  const css = `
    .fig-header {
      margin-bottom: 11px;
      padding-bottom: 9px;
    }
    .fig-title {
      font-size: 16.9px;
      letter-spacing: -0.022em;
    }
    .subtitle-row {
      margin-top: 4px;
      display: flex;
      align-items: center;
      gap: 7px;
      flex-wrap: nowrap;
    }
    .fig-subtitle {
      margin-top: 0;
      font-size: 10.8px;
      line-height: 1.35;
    }
    .status-dot {
      width: 6px;
      height: 6px;
      border-radius: 50%;
      background: #d97706;
      display: inline-block;
      flex: 0 0 auto;
    }

    .stage {
      position: relative;
      width: 100%;
    }
    #roadmap-arrows {
      position: absolute;
      inset: 0;
      width: 100%;
      height: 100%;
      pointer-events: none;
      overflow: visible;
      z-index: 3;
    }

    .arch-grid {
      display: grid;
      grid-template-columns: 140px 16px 144px 22px 260px 18px 150px;
      align-items: stretch;
      position: relative;
      z-index: 1;
    }
    #col-front { grid-column: 1; }
    #col-core  { grid-column: 3; }
    #col-isas  { grid-column: 5; }
    #col-gates { grid-column: 7; }

    .stage-col {
      border-radius: 8px;
      border: 1.25px solid var(--border);
      background: #fafcfe;
      display: flex;
      flex-direction: column;
      overflow: hidden;
    }
    .stage-col.col-navy {
      background: var(--navy-tint);
      border-color: var(--navy-border);
    }
    .stage-col.col-gate {
      background: var(--emerald-bg);
      border: 1.25px dashed var(--emerald);
    }

    .sc-head {
      padding: 7px 9px 6.5px;
      min-height: 50px;
      display: flex;
      flex-direction: column;
      justify-content: center;
      border-bottom: 1px solid rgba(23, 77, 128, 0.14);
      background: rgba(255, 255, 255, 0.58);
    }
    .stage-col.col-gate .sc-head {
      border-bottom-color: rgba(15, 118, 110, 0.22);
      background: rgba(255, 255, 255, 0.54);
    }
    .sc-kicker {
      font-size: 8px;
      font-weight: 750;
      letter-spacing: 0.065em;
      text-transform: uppercase;
      color: var(--navy);
      line-height: 1.2;
      white-space: nowrap;
    }
    .sc-kicker code {
      text-transform: none;
      letter-spacing: 0;
      font-size: 8.3px;
      font-weight: 700;
      background: rgba(23, 77, 128, 0.09);
      padding: 0 2.5px;
      border-radius: 2.5px;
      color: var(--navy);
    }
    .stage-col.col-gate .sc-kicker { color: var(--emerald); }
    .sc-title {
      font-size: 10.8px;
      font-weight: 750;
      color: #0f172a;
      line-height: 1.22;
      margin-top: 1.5px;
      white-space: nowrap;
    }
    .sc-title code {
      font-size: 10px;
      font-weight: 700;
    }
    .sc-sub {
      font-size: 8.5px;
      color: var(--muted);
      margin-top: 1.5px;
      line-height: 1.22;
      white-space: nowrap;
    }
    .sc-sub code {
      background: rgba(15, 23, 42, 0.06);
      padding: 0 2.5px;
      border-radius: 2.5px;
      font-size: 8.1px;
      color: #0f172a;
    }

    .sc-body {
      padding: 8px;
      display: flex;
      flex-direction: column;
      gap: 7px;
      flex: 1;
      justify-content: space-between;
    }
    .sc-body.stack-centered {
      justify-content: center;
      gap: 9px;
    }
    .sc-body.core-body {
      justify-content: center;
      gap: 6px;
    }

    .sub-box {
      background: #ffffff;
      border: 1px solid var(--navy-border);
      border-radius: 6px;
      padding: 7.5px 8px;
      display: flex;
      flex-direction: column;
      gap: 3.5px;
    }
    .sub-box.temp {
      border-style: dashed;
      border-color: #94a3b8;
      background: #ffffff;
    }
    .sb-h {
      font-size: 9.6px;
      font-weight: 750;
      color: #0f172a;
      line-height: 1.25;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 4px;
      white-space: nowrap;
    }
    .sb-h code {
      font-size: 8.7px;
      background: rgba(23, 77, 128, 0.08);
      color: var(--navy);
      padding: 0.5px 3px;
      border-radius: 3px;
      font-weight: 700;
      white-space: nowrap;
    }
    .sb-p {
      font-size: 8.8px;
      line-height: 1.37;
      color: var(--body);
    }
    .sb-p code {
      background: rgba(15, 23, 42, 0.06);
      padding: 0.5px 2.5px;
      border-radius: 2.5px;
      font-size: 8.2px;
      color: #0f172a;
      white-space: nowrap;
    }

    .front-sep {
      text-align: center;
      font-size: 8.2px;
      font-weight: 700;
      letter-spacing: 0.06em;
      text-transform: uppercase;
      color: #64748b;
      margin: -3px 0;
    }
    .core-down {
      text-align: center;
      color: var(--navy);
      font-size: 10px;
      font-weight: 800;
      line-height: 1;
      margin: -1px 0;
    }

    /* Phase stacked rows inside Col 3 */
    .phase-card {
      background: #ffffff;
      border-radius: 6px;
      border: 1px solid var(--border);
      overflow: hidden;
      display: flex;
      flex-direction: column;
    }
    .phase-card.ph-active {
      border: 1.35px solid #d97706;
      border-left: 3.5px solid #d97706;
      box-shadow: 0 1px 4px rgba(180, 83, 9, 0.08);
    }
    .phase-card.ph-planned {
      border: 1.15px dashed #b4c4d6;
      border-left: 3px solid #64748b;
    }
    .ph-head {
      padding: 4.5px 8px;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 6px;
      border-bottom: 1px solid #edf2f7;
      background: #f8fafc;
    }
    .phase-card.ph-active .ph-head {
      background: var(--amber-bg);
      border-bottom-color: var(--amber-border);
    }
    .ph-name {
      font-size: 9.7px;
      font-weight: 750;
      color: #0f172a;
      line-height: 1.2;
      white-space: nowrap;
    }
    .ph-name code {
      font-size: 8.9px;
      background: rgba(15, 23, 42, 0.07);
      padding: 0 2.5px;
      border-radius: 2.5px;
    }
    .pill-xs {
      padding: 1px 5.5px;
      font-size: 8.1px;
      font-weight: 700;
      line-height: 1.3;
    }
    .ph-body {
      padding: 5.5px 8px 6.5px;
      font-size: 8.9px;
      line-height: 1.38;
      color: var(--body);
    }
    .ph-body code {
      background: rgba(15, 23, 42, 0.06);
      padding: 0.5px 2.8px;
      border-radius: 2.5px;
      font-size: 8.3px;
      color: #0f172a;
      white-space: nowrap;
    }
    .phase-card.ph-active .ph-body code {
      background: rgba(180, 83, 9, 0.08);
      color: #78350f;
    }

    /* Verification gate stacked cards inside Col 4 */
    .gate-item {
      background: #ffffff;
      border: 1px solid var(--emerald-border);
      border-radius: 5.5px;
      padding: 5.5px 7.5px;
      display: flex;
      flex-direction: column;
      gap: 1.5px;
    }
    .gate-item.target {
      border: 1.15px dashed #0f766e;
      background: #f6fefb;
    }
    .gi-top {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 4px;
    }
    .gi-h {
      font-size: 9.3px;
      font-weight: 750;
      color: #064e3b;
      line-height: 1.22;
    }
    .gi-p {
      font-size: 8.6px;
      line-height: 1.32;
      color: var(--body);
    }
    .gi-p code {
      background: rgba(15, 118, 110, 0.09);
      color: #065f46;
      padding: 0.5px 2.5px;
      border-radius: 2.5px;
      font-size: 8.1px;
      white-space: nowrap;
    }

    /* Bottom callout bar (3 crisp badges) */
    .callout-bar {
      margin-top: 11px;
      display: grid;
      grid-template-columns: repeat(3, 1fr);
      gap: 10px;
      align-items: stretch;
    }
    .badge-card {
      background: #fafcfe;
      border: 1px solid var(--border);
      border-top: 2.5px solid var(--navy);
      border-radius: 6px;
      padding: 7.5px 10px 8px;
      display: flex;
      flex-direction: column;
      gap: 3px;
    }
    .badge-card.bc-em { border-top-color: var(--emerald); background: #f8fefa; }
    .badge-card.bc-am { border-top-color: #d97706; background: #fffdf7; }
    .bc-head {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 6px;
    }
    .bc-title {
      font-size: 10.2px;
      font-weight: 750;
      color: #0f172a;
      line-height: 1.2;
    }
    .bc-tag {
      font-size: 8px;
      font-weight: 700;
      text-transform: uppercase;
      letter-spacing: 0.06em;
      color: var(--navy);
      font-family: var(--mono);
    }
    .badge-card.bc-em .bc-tag { color: var(--emerald); }
    .badge-card.bc-am .bc-tag { color: var(--amber); }
    .bc-text {
      font-size: 9px;
      line-height: 1.36;
      color: var(--body);
    }
    .bc-text code {
      background: rgba(15, 23, 42, 0.06);
      padding: 0.5px 2.8px;
      border-radius: 2.5px;
      font-size: 8.3px;
      color: #0f172a;
      white-space: nowrap;
    }
  `;

  const html = `
  <div id="figure">
    <div class="fig-header">
      <div class="kicker-row">
        <span class="kicker">Compiler Roadmap · Formal ISA Native Backend</span>
        <span class="pill pill-amber"><span class="status-dot"></span>Architecture Plan · Phase 1 In Progress</span>
      </div>
      <div class="fig-title">Next Step: lean-silicon — Replacing Clang Incrementally with Formal ISA Backends</div>
      <div class="subtitle-row">
        <div class="fig-subtitle">Architecture Plan (Phase 1 In Progress) · Apache-2.0 · Upstream-Tracking Lean 4 · Verification-Gated</div>
      </div>
    </div>

    <div class="stage" id="roadmap-stage">
      <svg id="roadmap-arrows"></svg>

      <div class="arch-grid">
        <!-- COL 1: Frontends -->
        <div class="stage-col col-navy" id="col-front">
          <div class="sc-head">
            <div class="sc-kicker">1 · Frontends</div>
            <div class="sc-title">Zero <code>lean4</code> Patches</div>
            <div class="sc-sub">0 patches in Ph. 1</div>
          </div>
          <div class="sc-body stack-centered">
            <div class="sub-box" id="box-impure">
              <div class="sb-h"><code>LCNF.Decl .impure</code></div>
              <div class="sb-p">Reads <code>.ir</code> / <code>Environment</code> directly; <code>LeanCompat</code> isolates <code>lean4-stack-v4</code> tags.</div>
            </div>
            <div class="front-sep">+</div>
            <div class="sub-box temp" id="box-mini">
              <div class="sb-h"><span><code>Mini</code> Bridge</span><span class="pill pill-slate pill-xs">Temp</span></div>
              <div class="sb-p">External <code>uniml</code> tests only; no AGPL-3.0 code copied.</div>
            </div>
          </div>
        </div>

        <!-- COL 2: Shared Compiler Core -->
        <div class="stage-col col-navy" id="col-core">
          <div class="sc-head">
            <div class="sc-kicker">2 · Shared Core</div>
            <div class="sc-title">Shared Compiler Core</div>
            <div class="sc-sub">Clean Apache-2.0 IR</div>
          </div>
          <div class="sc-body core-body">
            <div class="sub-box" id="box-lowir">
              <div class="sb-h"><span>Typed SSA <code>LowIR</code></span></div>
              <div class="sb-p">Block-arg CFG (1:1 with <code>jp</code>/<code>jmp</code>); explicit <code>@[secret]</code> / DOIT check pre-codegen.</div>
            </div>
            <div class="core-down">▼</div>
            <div class="sub-box" id="box-regalloc">
              <div class="sb-h"><span><code>LinearScan</code> RegAlloc</span></div>
              <div class="sb-p">ABI-parameterized regs + stack slots + deterministic wipe epilogues.</div>
            </div>
          </div>
        </div>

        <!-- COL 3: Formal ISA Emitters + Native .o Writers -->
        <div class="stage-col" id="col-isas">
          <div class="sc-head">
            <div class="sc-kicker">3 · Formal ISA Emitters + Native <code>.o</code> Writers</div>
            <div class="sc-title">Phased Rollout (3 Stacked Backends)</div>
            <div class="sc-sub">Direct bytes via open formal CPU models</div>
          </div>
          <div class="sc-body">
            <div class="phase-card ph-active" id="box-ph1">
              <div class="ph-head">
                <span class="ph-name">Phase 1 — x86-64</span>
                <span class="pill pill-amber pill-xs">In Progress</span>
              </div>
              <div class="ph-body">
                Rattle <code>X86.encode</code> (zero hand-rolled assembler) → <strong class="nowrap">ELF64 <code>.o</code></strong> + whole-module Clang fallback.
              </div>
            </div>

            <div class="phase-card ph-planned" id="box-ph2">
              <div class="ph-head">
                <span class="ph-name">Phase 2 — ARM64</span>
                <span class="pill pill-slate pill-xs">Planned</span>
              </div>
              <div class="ph-body">
                DeepMind <code>arm64-semantics</code> → <strong class="nowrap">Mach-O 64-bit <code>.o</code></strong> (macOS/iOS/Simulator) + <strong class="nowrap">ELF64 <code>.o</code></strong> (Android/Linux/<code>silo-el2</code>) + Wave 2 <code>lean.h</code> runtime lowering.
              </div>
            </div>

            <div class="phase-card ph-planned" id="box-ph3">
              <div class="ph-head">
                <span class="ph-name">Phase 3 — RV64 &amp; <code>&lt;100ms</code> Loop</span>
                <span class="pill pill-slate pill-xs">Planned</span>
              </div>
              <div class="ph-body">
                <code>riscv-zkvm</code> / <code>Flapjack</code> → <strong class="nowrap">ELF64 <code>.o</code></strong> + warm <code>leand</code> daemon (per-decl LSP snapshots) + thin <code>EmitC</code> per-fn Clang fallback &amp; <code>@[extern_c]</code>.
              </div>
            </div>
          </div>
        </div>

        <!-- COL 4: Hybrid Verification Gates -->
        <div class="stage-col col-gate" id="col-gates">
          <div class="sc-head">
            <div class="sc-kicker">4 · Verification Gates</div>
            <div class="sc-title">Hybrid Gate Bar</div>
            <div class="sc-sub">Phase 1 acceptance targets</div>
          </div>
          <div class="sc-body">
            <div class="gate-item" id="box-g1">
              <div class="gi-h">In-Process Formal Sim</div>
              <div class="gi-p"><code>FastDecode</code> + Rattle <code>X86</code> sim vs Lean / <code>Mini.Run</code>.</div>
            </div>
            <div class="gate-item" id="box-g2">
              <div class="gi-h">CT &amp; Wipe Audit</div>
              <div class="gi-p"><code>lean-bincheck --strict</code> (DOIT + zeroization).</div>
            </div>
            <div class="gate-item" id="box-g3">
              <div class="gi-h">Real ELF64 Link / QEMU</div>
              <div class="gi-p">SysV ABI, relocs &amp; x86-64 exec tests.</div>
            </div>
            <div class="gate-item target" id="box-g4">
              <div class="gi-top">
                <span class="gi-h">Target Proof</span>
                <span class="pill pill-amber pill-xs">Planned</span>
              </div>
              <div class="gi-p">Mechanized <code>Secret.ctEq4</code> E2E proof (zero Clang in TCB).</div>
            </div>
          </div>
        </div>
      </div>
    </div>

    <!-- BOTTOM CALLOUT BAR: 3 CRISP BADGES -->
    <div class="callout-bar">
      <div class="badge-card">
        <div class="bc-head">
          <span class="bc-title">Upstream-First</span>
          <span class="bc-tag">Lean 4</span>
        </div>
        <div class="bc-text">
          Tracks stock Lean 4; <code>LeanCompat</code> isolates <code>lean4-stack-v4</code> metadata cleanly.
        </div>
      </div>

      <div class="badge-card bc-am">
        <div class="bc-head">
          <span class="bc-title">Clean Apache-2.0</span>
          <span class="bc-tag">License</span>
        </div>
        <div class="bc-text">
          Matches Lean 4 &amp; Rattle <code>vendor/x86</code>; <code>uniml</code> (AGPL-3.0) external test only.
        </div>
      </div>

      <div class="badge-card bc-em">
        <div class="bc-head">
          <span class="bc-title">Verification-Gated</span>
          <span class="bc-tag">AI-Welcoming</span>
        </div>
        <div class="bc-text">
          Welcomes AI-assisted PRs judged strictly by mechanized gates (kernel, 0 <code>sorry</code>, <code>@*</code>/<code>@[secret]</code>, <code>lean-bincheck</code>).
        </div>
      </div>
    </div>

    <div class="fig-footer">
      <span class="cta">${LINK_ICON} Click image for figure suite &amp; formal x86-64 verification sources</span>
      <span class="src">lean-silicon plan · Rattle X86 · arm64-semantics · riscv-zkvm</span>
    </div>
  </div>`;

  const script = `
    (function drawRoadmapArrows() {
      const stage = document.getElementById("roadmap-stage");
      const svg = document.getElementById("roadmap-arrows");
      const sr = stage.getBoundingClientRect();
      svg.setAttribute("viewBox", "0 0 " + sr.width + " " + sr.height);

      const NS = "http://www.w3.org/2000/svg";
      const el = (tag, attrs) => {
        const node = document.createElementNS(NS, tag);
        for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v);
        return node;
      };

      const defs = el("defs", {});
      const markers = [
        ["rm-navy",  "#174d80"],
        ["rm-amber", "#b45309"],
        ["rm-em",    "#0f766e"],
        ["rm-slate", "#64748b"],
      ];
      for (const [id, color] of markers) {
        const m = el("marker", {
          id, viewBox: "0 0 10 10", refX: "8.5", refY: "5",
          markerWidth: "5.5", markerHeight: "5.5", orient: "auto-start-reverse"
        });
        m.appendChild(el("path", { d: "M 0 1.2 L 9 5 L 0 8.8 z", fill: color }));
        defs.appendChild(m);
      }
      svg.appendChild(defs);

      const box = (id) => {
        const r = document.getElementById(id).getBoundingClientRect();
        return {
          l: r.left - sr.left,
          r: r.right - sr.left,
          t: r.top - sr.top,
          b: r.bottom - sr.top,
          cx: (r.left + r.right) / 2 - sr.left,
          cy: (r.top + r.bottom) / 2 - sr.top,
        };
      };

      const cFront = box("col-front");
      const cCore  = box("col-core");
      const cIsas  = box("col-isas");
      const cGates = box("col-gates");
      const bPh1   = box("box-ph1");
      const bPh2   = box("box-ph2");
      const bPh3   = box("box-ph3");
      const bReg   = box("box-regalloc");

      const addPath = (d, color, markerId, dashed = false, width = "1.65") => {
        const attrs = {
          d, fill: "none", stroke: color, "stroke-width": width,
          "stroke-linecap": "round", "stroke-linejoin": "round",
          "marker-end": "url(#" + markerId + ")"
        };
        if (dashed) attrs["stroke-dasharray"] = "3.5 2.8";
        svg.appendChild(el("path", attrs));
      };

      // 1. Frontends -> Shared Core (straight center connector)
      const y12 = cCore.cy;
      addPath(
        "M " + (cFront.r + 1) + " " + y12 + " L " + (cCore.l - 3) + " " + y12,
        "#174d80", "rm-navy"
      );

      // 2. Shared Core -> 3 ISA Phase rows (clean fan-out; planned dashed drawn first, active solid on top)
      const mid23 = cCore.r + 8.5;
      const startY = bReg.cy;
      const targets = [
        { y: bPh2.cy, color: "#64748b", marker: "rm-slate", dashed: true,  width: "1.4"  },
        { y: bPh3.cy, color: "#64748b", marker: "rm-slate", dashed: true,  width: "1.4"  },
        { y: bPh1.cy, color: "#b45309", marker: "rm-amber", dashed: false, width: "1.75" },
      ];
      for (const t of targets) {
        const dy = t.y - startY;
        const rad = Math.min(4.5, Math.abs(dy) / 2);
        const dir = dy >= 0 ? 1 : -1;
        if (Math.abs(dy) < 2) {
          addPath("M " + (cCore.r + 1) + " " + startY + " L " + (cIsas.l - 3) + " " + t.y, t.color, t.marker, t.dashed, t.width);
        } else {
          const d =
            "M " + (cCore.r + 1) + " " + startY +
            " L " + (mid23 - rad) + " " + startY +
            " Q " + mid23 + " " + startY + " " + mid23 + " " + (startY + dir * rad) +
            " L " + mid23 + " " + (t.y - dir * rad) +
            " Q " + mid23 + " " + t.y + " " + (mid23 + rad) + " " + t.y +
            " L " + (cIsas.l - 3) + " " + t.y;
          addPath(d, t.color, t.marker, t.dashed, t.width);
        }
      }

      // 3. ISA Emitters -> Hybrid Verification Gates
      // Solid emerald arrow from Phase 1 row, dashed subtle arrows from Phases 2-3 into Gates column
      addPath(
        "M " + (cIsas.r + 1) + " " + bPh1.cy + " L " + (cGates.l - 3) + " " + bPh1.cy,
        "#0f766e", "rm-em", false, "1.75"
      );
      addPath(
        "M " + (cIsas.r + 1) + " " + bPh2.cy + " L " + (cGates.l - 3) + " " + bPh2.cy,
        "#64748b", "rm-slate", true, "1.35"
      );
      addPath(
        "M " + (cIsas.r + 1) + " " + bPh3.cy + " L " + (cGates.l - 3) + " " + bPh3.cy,
        "#64748b", "rm-slate", true, "1.35"
      );
    })();
  `;

  return wrapDoc(css, html, script);
}

// ============================================================================
// Headless Chrome CDP Renderer
// ============================================================================
async function renderFigures(specs) {
  const chrome = findChrome();
  const userDataDir = fs.mkdtempSync(path.join(os.tmpdir(), "rattle-fig-chrome-"));

  const proc = spawn(
    chrome,
    [
      "--headless=new",
      "--disable-gpu",
      "--no-sandbox",
      "--hide-scrollbars",
      "--disable-dev-shm-usage",
      "--remote-debugging-port=0",
      `--user-data-dir=${userDataDir}`,
      "about:blank",
    ],
    { stdio: ["ignore", "pipe", "pipe"] }
  );

  const exitPromise = new Promise((resolve) => proc.once("exit", resolve));

  let ws;
  try {
    const browserWsUrl = await new Promise((resolve, reject) => {
      let buf = "";
      proc.stderr.on("data", (chunk) => {
        buf += chunk.toString();
        const m = buf.match(/DevTools listening on (ws:\/\/[^\s]+)/);
        if (m) resolve(m[1]);
      });
      proc.once("exit", (code) =>
        reject(new Error(`Chrome exited prematurely (${code}): ${buf}`))
      );
    });

    const baseHttp = browserWsUrl
      .replace(/^ws:/, "http:")
      .replace(/\/devtools\/browser\/.*$/, "");
    const targets = await (await fetch(`${baseHttp}/json/list`)).json();
    const pageTarget = targets.find((t) => t.type === "page");
    if (!pageTarget) throw new Error("No DevTools page target found");

    ws = new WebSocket(pageTarget.webSocketDebuggerUrl);
    let nextId = 0;
    const pending = new Map();
    ws.onmessage = (ev) => {
      const msg = JSON.parse(ev.data);
      if (msg.id && pending.has(msg.id)) {
        const { resolve, reject } = pending.get(msg.id);
        pending.delete(msg.id);
        if (msg.error) reject(new Error(msg.error.message));
        else resolve(msg.result);
      }
    };
    await new Promise((resolve, reject) => {
      ws.onopen = resolve;
      ws.onerror = reject;
    });

    const send = (method, params = {}) =>
      new Promise((resolve, reject) => {
        const id = ++nextId;
        pending.set(id, { resolve, reject });
        ws.send(JSON.stringify({ id, method, params }));
      });

    await send("Page.enable");
    await send("Runtime.enable");

    const results = [];
    for (const spec of specs) {
      await send("Emulation.setDeviceMetricsOverride", {
        width: LOGICAL_WIDTH,
        height: 1600,
        deviceScaleFactor: DPR,
        mobile: false,
      });

      const { frameTree } = await send("Page.getFrameTree");
      await send("Page.setDocumentContent", {
        frameId: frameTree.frame.id,
        html: spec.build(),
      });

      await send("Runtime.evaluate", {
        expression: `new Promise(r => document.fonts.ready.then(() => requestAnimationFrame(() => requestAnimationFrame(r))))`,
        awaitPromise: true,
      });

      const evalRect = await send("Runtime.evaluate", {
        expression: `JSON.stringify(document.getElementById("figure").getBoundingClientRect())`,
        returnByValue: true,
      });
      const rect = JSON.parse(evalRect.result.value);
      const exactHeight = Math.ceil(rect.height);

      await send("Emulation.setDeviceMetricsOverride", {
        width: LOGICAL_WIDTH,
        height: exactHeight,
        deviceScaleFactor: DPR,
        mobile: false,
      });

      const shot = await send("Page.captureScreenshot", {
        format: "png",
        clip: {
          x: 0,
          y: 0,
          width: LOGICAL_WIDTH,
          height: exactHeight,
          scale: 1,
        },
      });

      const png = Buffer.from(shot.data, "base64");
      const outPath = path.join(OUT_DIR, spec.file);
      fs.writeFileSync(outPath, png);

      const pxW = png.readUInt32BE(16);
      const pxH = png.readUInt32BE(20);
      results.push({ file: spec.file, path: outPath, width: pxW, height: pxH, bytes: png.length });
    }
    return results;
  } finally {
    if (ws && ws.readyState === WebSocket.OPEN) ws.close();
    proc.kill("SIGTERM");
    await Promise.race([
      exitPromise,
      new Promise((r) => setTimeout(() => { proc.kill("SIGKILL"); r(); }, 3000)),
    ]);
    fs.rmSync(userDataDir, { recursive: true, force: true });
  }
}

const FIGURES = [
  { file: "audit-bugs-matrix.png",      build: buildAuditBugsMatrix },
  { file: "decode-throughput.png",      build: buildDecodeThroughput },
  { file: "scope-and-trust-matrix.png", build: buildScopeAndTrustMatrix },
  { file: "pipeline-architecture.png",  build: buildPipelineArchitecture },
  { file: "vendoring-and-upstream.png", build: buildVendoringAndUpstream },
  { file: "lean-silicon-roadmap.png",   build: buildLeanSiliconRoadmap },
];

const filters = process.argv.slice(2);
const selected = filters.length
  ? FIGURES.filter((f) => filters.some((arg) => f.file === arg || f.file.includes(arg)))
  : FIGURES;
if (selected.length === 0) {
  throw new Error(`No figures matched filter(s): ${filters.join(", ")}`);
}

const results = await renderFigures(selected);
for (const r of results) {
  console.log(`${r.file.padEnd(28)} ${r.width}x${r.height} px  (${(r.bytes / 1024).toFixed(1)} KB)`);
}
