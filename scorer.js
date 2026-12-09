// Support Draft Advisor scorer: a direct port of recommend.py's Scorer.rank, run in the browser.
// Ranks support candidates for a draft state; enemies yet to pick are handled with the
// blindability math (chance an unseen enemy has a counter in a typical pool).
(function (root) {
  const PP = 25.0;
  const sig = x => 1 / (1 + Math.exp(-x));
  const lg = p => Math.log(p / (1 - p));
  const dot = (a, b) => { let s = 0; for (let i = 0; i < a.length; i++) s += a[i] * b[i]; return s; };

  class Scorer {
    constructor(M, opts = {}) {
      this.M = M;
      this.idx = {}; M.champions.forEach((c, i) => this.idx[c.name] = i);
      this.tier = opts.tier || "EMERALD"; this.region = opts.region || "NA1";
      this.ti = M.tiers.indexOf(this.tier); this.ri = M.regions.indexOf(this.region);
      this.poolSize = opts.poolSize ?? 7; this.rate = opts.counterpickRate ?? 0.5;
      this.thr = (opts.counterPp ?? 2.0) / PP; this.minPickRate = opts.minPickRate ?? 1.0;
      this.minGames = opts.minGames ?? 1000; this.calib = M.calibration;
      this.R = M.roles;
      this.roleTotals = [0, 1, 2, 3, 4].map(r => M.recentCounts.filter((_, t) => t % 5 === r).reduce((a, b) => a + b, 0));
    }
    tok(c, r) { return this.idx[c] * 5 + this.R.indexOf(r); }
    countOf(c, r) { return this.M.counts[this.tok(c, r)]; }
    pickRate(c, r) { return 100 * this.M.recentCounts[this.tok(c, r)] / Math.max(this.roleTotals[this.R.indexOf(r)], 1); }
    defaultPool(role = "UTILITY") {
      return this.M.champions.map(c => c.name).filter(c => this.countOf(c, role) >= this.minGames && this.pickRate(c, role) >= this.minPickRate);
    }
    lin(m, team) {  // team: array of 5 tokens or null
      let s = 0;
      team.forEach(t => {
        if (t == null) return;
        s += m.base[t];
        if (this.ti >= 0) s += m.tier[this.ti][t];
        if (this.ri >= 0) s += m.region[this.ri][t];
      });
      return s;
    }
    syn(m, team) {
      let s = 0;
      for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) {
        if (team[i] == null || team[j] == null || !this.M.synMask[i][j]) continue;
        s += dot(m.syn[team[i]], m.syn[team[j]]);
      }
      return s;
    }
    ctr(m, b, r) {
      let s = 0;
      for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) {
        if (b[i] == null || r[j] == null || !this.M.ctrMask[i][j]) continue;
        s += dot(m.ca[b[i]], m.cb[r[j]]) - dot(m.cb[b[i]], m.ca[r[j]]);
      }
      return s;
    }
    forward(m, b, r) { return m.side + this.lin(m, b) - this.lin(m, r) + this.syn(m, b) - this.syn(m, r) + this.ctr(m, b, r); }
    synergyWith(m, ct, cr, t, role) {
      const w = this.M.synMask[Math.min(cr, role)][Math.max(cr, role)];
      return w ? dot(m.syn[t], m.syn[ct]) : 0;
    }
    counterVs(m, ct, cr, t, role) {
      return this.M.ctrMask[cr][role] ? dot(m.cb[t], m.ca[ct]) - dot(m.ca[t], m.cb[ct]) : 0;
    }
    team(picks) { return this.R.map(r => picks[r] != null ? this.tok(picks[r], r) : null); }
    roleDist(role, exclude) {
      const champs = this.M.champions.map(c => c.name).filter(c => !exclude.has(c) && this.countOf(c, role) > 0);
      const toks = champs.map(c => this.tok(c, role));
      const w = toks.map(t => this.M.rates[t]); const s = w.reduce((a, b) => a + b, 0);
      return { champs, toks, w: w.map(x => x / s) };
    }
    rank(allies, enemies, bans = [], pool = null, myRole = "UTILITY", side = "blue") {
      const M = this.M, R = this.R, mr = R.indexOf(myRole);
      const used = new Set([...Object.values(allies), ...Object.values(enemies), ...bans]);
      pool = (pool && pool.length ? pool : this.defaultPool(myRole)).filter((c, i, a) => a.indexOf(c) === i && !used.has(c) && c in this.idx);
      const unseenEnemy = R.filter(r => !(r in enemies));
      const unseenAlly = R.filter(r => !(r in allies) && r !== myRole);
      const results = [];
      for (const cand of pool) {
        const ct = this.tok(cand, myRole);
        const mine = Object.assign({}, allies, { [myRole]: cand });
        const mt = this.team(mine), et = this.team(enemies);
        const ex = new Set([...used, cand]);
        const ed = unseenEnemy.map(r => [r, this.roleDist(r, ex)]);
        const ad = unseenAlly.map(r => [r, this.roleDist(r, ex)]);
        const adj = [], win = [], cntr = [], synK = [], muK = [], threats = [];
        for (const m of M.members) {
          const L = side === "blue" ? this.forward(m, mt, et) : -this.forward(m, et, mt);
          let synKnown = 0, muKnown = 0;
          for (const [r, c] of Object.entries(allies)) synKnown += this.synergyWith(m, ct, mr, this.tok(c, r), R.indexOf(r));
          for (const [r, c] of Object.entries(enemies)) muKnown += this.counterVs(m, ct, mr, this.tok(c, r), R.indexOf(r));
          let eRand = 0, eAdv = 0, pNone = 1, worst = [0, null];
          for (const [r, d] of ed) {
            const ri = R.indexOf(r);
            const e = d.toks.map(t => this.counterVs(m, ct, mr, t, ri));
            const mean = e.reduce((s, x, i) => s + x * d.w[i], 0);
            let pTail = 0, tailSum = 0;
            e.forEach((x, i) => { if (x - mean < -this.thr) { pTail += d.w[i]; tailSum += d.w[i] * x; } });
            const q = 1 - Math.pow(1 - pTail, this.poolSize);
            const tailMean = pTail > 0 ? tailSum / pTail : mean;
            eRand += mean; eAdv += this.rate * q * tailMean + (1 - this.rate * q) * mean; pNone *= 1 - q;
            let bi = -1, bv = 1e9;
            e.forEach((x, i) => { if (d.w[i] >= 0.01 && x - mean < bv) { bv = x - mean; bi = i; } });
            if (bi >= 0 && bv < worst[0]) worst = [bv, d.champs[bi]];
          }
          let sRand = 0;
          for (const [r, d] of ad) { const ri = R.indexOf(r); d.toks.forEach((t, i) => sRand += d.w[i] * this.synergyWith(m, ct, mr, t, ri)); }
          win.push(sig(L + eRand + sRand)); adj.push(sig(L + eAdv + sRand)); cntr.push(1 - pNone);
          synK.push(synKnown); muK.push(muKnown); threats.push(worst);
        }
        const mean = a => a.reduce((x, y) => x + y, 0) / a.length;
        const std = a => { const m0 = mean(a); return Math.sqrt(mean(a.map(x => (x - m0) ** 2))); };
        const names = threats.filter(t => t[1]).map(t => t[1]);
        let threat = "", threatPp = 0;
        if (names.length) {
          const cnt = {}; names.forEach(n => cnt[n] = (cnt[n] || 0) + 1);
          threat = Object.keys(cnt).sort((a, b) => cnt[b] - cnt[a])[0];
          threatPp = mean(threats.filter(t => t[1] === threat).map(t => t[0])) * PP * this.calib;
          if (threatPp > -1.0) threat = "";
        }
        results.push({ champ: cand, adj: mean(adj), sd: std(adj), win: mean(win), cntr: mean(cntr),
          syn: mean(synK) * PP * this.calib, mu: mean(muK) * PP * this.calib, games: this.countOf(cand, myRole),
          threat, threatPp: threat ? threatPp : 0 });
      }
      if (!results.length) return results;
      for (const key of ["adj", "win"]) {
        const center = results.reduce((s, r) => s + lg(r[key]), 0) / results.length;
        results.forEach(r => r[key] = sig(center + this.calib * (lg(r[key]) - center)));
      }
      results.forEach(r => r.sd *= this.calib);
      results.sort((a, b) => b.adj - a.adj);
      const top = results[0];
      results.forEach((r, i) => r.tie = i > 0 && top.adj - r.adj < Math.max(0.01, Math.hypot(top.sd, r.sd)));
      return results;
    }
  }
  if (typeof module !== "undefined") module.exports = { Scorer }; else root.Scorer = Scorer;
})(this);
