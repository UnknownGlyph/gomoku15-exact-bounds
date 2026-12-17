// ivsolve: independent FALSE-prover for 15x15 freestyle gomoku (black needs >=5 in a row).
// Written from scratch for the lower-bound verification; shares no code with the repo engines.
//
// Question for a position (B, W, side to move, h = plies left): can black force a five at one
// of its own moves within h plies?  The prover only ever answers PROVEN_FALSE (white can stop
// black) or UNKNOWN.  Every pruning rule used is listed in the comments and is sound:
//  R1 black to move with an immediate five      -> black wins (not FALSE).
//  R2 no line with 0 white and >= 5-k black stones (k = black moves left) -> FALSE.
//  R3 white to move with an immediate five       -> white wins, black did not -> FALSE.
//  R4 black to move, white has >=2 five-cells, black no five -> FALSE.
//     exactly 1 white five-cell -> black must take it (else white completes five).
//  R5 white to move, black has exactly 1 five-cell -> white must take it; >=2 -> not FALSE.
//  R6 black move m is refuted if after m black has no five-cell and white has a move x that
//     leaves white with >=2 empty five-cells (black blocks one, white completes the other).
//  R7 monotonicity: if (B u S, W, white to move, h-1) is FALSE then every black move m in S
//     is refuted (extra black stones never hurt black in freestyle).
// White moves are only *tried* (OR node), so restricting them is always sound.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

static const int N = 15, NC = 225;
static int NL = 0;
static int LC[600][5];
static vector<int> CL[NC];

static void init_lines() {
    int d[4][2] = {{1,0},{0,1},{1,1},{1,-1}};
    for (int y = 0; y < N; y++) for (int x = 0; x < N; x++) for (auto &dd : d) {
        int ex = x + 4*dd[0], ey = y + 4*dd[1];
        if (ex < 0 || ex >= N || ey < 0 || ey >= N) continue;
        for (int k = 0; k < 5; k++) { int q = (y + k*dd[1])*N + x + k*dd[0]; LC[NL][k] = q; CL[q].push_back(NL); }
        NL++;
    }
    if (NL != 572) { fprintf(stderr, "bad lines\n"); exit(1); }
}

struct Board {
    signed char c[NC];
    unsigned char nb[600], nw[600];
    u64 hb[4], hw[4];
    void clear() { memset(c,0,sizeof c); memset(nb,0,sizeof nb); memset(nw,0,sizeof nw); memset(hb,0,sizeof hb); memset(hw,0,sizeof hw); }
    void put(int q, int col) {
        c[q] = col;
        if (col == 1) { for (int l : CL[q]) nb[l]++; hb[q>>6] ^= 1ULL<<(q&63); }
        else { for (int l : CL[q]) nw[l]++; hw[q>>6] ^= 1ULL<<(q&63); }
    }
    void take(int q) {
        int col = c[q]; c[q] = 0;
        if (col == 1) { for (int l : CL[q]) nb[l]--; hb[q>>6] ^= 1ULL<<(q&63); }
        else { for (int l : CL[q]) nw[l]--; hw[q>>6] ^= 1ULL<<(q&63); }
    }
    bool five(int col) const {
        for (int l = 0; l < NL; l++) if ((col==1 ? nb[l] : nw[l]) == 5) return true;
        return false;
    }
    // distinct empty cells completing a five for col
    int five_cells(int col, int *out, int maxn) const {
        int n = 0;
        for (int l = 0; l < NL; l++) {
            int own = col==1 ? nb[l] : nw[l], opp = col==1 ? nw[l] : nb[l];
            if (own == 4 && opp == 0) {
                for (int k = 0; k < 5; k++) { int q = LC[l][k]; if (!c[q]) { bool dup=false; for(int i=0;i<n;i++) if(out[i]==q) dup=true; if(!dup && n<maxn) out[n++]=q; } }
            }
        }
        return n;
    }
    bool five_through(int q, int col) const { // does col have a five through q (q occupied by col)
        for (int l : CL[q]) if ((col==1?nb[l]:nw[l]) == 5) return true;
        return false;
    }
};

// ---------------------------------------------------------------- transposition table
struct Key { u64 b[4], w[4]; bool operator==(const Key &o) const { return !memcmp(this, &o, sizeof(Key)); } };
struct KeyH { size_t operator()(const Key &k) const { u64 h = 1469598103934665603ULL; for (int i=0;i<4;i++){ h ^= k.b[i]*0x9E3779B97F4A7C15ULL; h = (h<<27)|(h>>37); h ^= k.w[i]*0xC2B2AE3D27D4EB4FULL; h *= 0x100000001B3ULL;} return h; } };
struct TTE { signed char false_h = -1; signed char true_h = 127; };

struct Solver {
    Board bd;
    unordered_map<Key, TTE, KeyH> tt[2];
    long long nodes = 0, budget = 0;
    int wbreadth = 10;
    int indiv_max = 12, nind_def = 8, nobatch_h = 3;
    bool out_of_budget = false;

    Key key() const { Key k; memcpy(k.b, bd.hb, 32); memcpy(k.w, bd.hw, 32); return k; }

    // white has a move x giving >=2 distinct empty five-cells (after the current board)
    bool white_fork_exists() {
        static thread_local int cand[NC]; int nc = 0;
        static thread_local unsigned char mark[NC]; memset(mark,0,NC);
        for (int l = 0; l < NL; l++) if (bd.nw[l] == 3 && bd.nb[l] == 0)
            for (int k=0;k<5;k++){int q=LC[l][k]; if(!bd.c[q] && !mark[q]){mark[q]=1;cand[nc++]=q;}}
        for (int i = 0; i < nc; i++) {
            int x = cand[i];
            bd.put(x, 2);
            int fc[8]; int n = bd.five_cells(2, fc, 8);
            bd.take(x);
            if (n >= 2) return true;
        }
        return false;
    }

    int score_white(int x) {
        static const int att[6] = {1, 4, 18, 120, 5000, 0};
        static const int def[6] = {1, 6, 30, 250, 8000, 0};
        int s = 0;
        for (int l : CL[x]) {
            if (bd.nb[l] == 0) s += att[bd.nw[l]];
            if (bd.nw[l] == 0) s += def[bd.nb[l]];
        }
        return s;
    }
    int score_black(int x) {
        static const int att[6] = {1, 6, 30, 250, 8000, 0};
        static const int def[6] = {1, 4, 18, 120, 5000, 0};
        int s = 0;
        for (int l : CL[x]) {
            if (bd.nw[l] == 0) s += att[bd.nb[l]];
            if (bd.nb[l] == 0) s += def[bd.nw[l]];
        }
        return s;
    }

    bool any_viable(int k) { // R2
        int need = 5 - k;
        for (int l = 0; l < NL; l++) if (bd.nw[l] == 0 && bd.nb[l] >= need) return true;
        return false;
    }

    // returns true iff proven FALSE
    bool black(int h) {
        if (out_of_budget) return false;
        if (h <= 0) return true;
        if (++nodes > budget) { out_of_budget = true; return false; }
        int fc[16];
        if (bd.five_cells(1, fc, 16) > 0) return false;           // R1
        int k = (h + 1) / 2;
        if (!any_viable(k)) return true;                           // R2
        Key K = key();
        { auto it = tt[0].find(K); if (it != tt[0].end()) { if (it->second.false_h >= h) return true; if (it->second.true_h <= h) return false; } }
        bool res = black_body(h);
        if (!out_of_budget || res) {
            TTE &e = tt[0][K];
            if (res) { if (e.false_h < h) e.false_h = h; }
        }
        return res;
    }

    bool black_body(int h) {
        int wf[16]; int nwf = bd.five_cells(2, wf, 16);
        if (nwf >= 2) return true;                                 // R4
        vector<int> cands;
        if (nwf == 1) cands.push_back(wf[0]);
        else for (int q = 0; q < NC; q++) if (!bd.c[q]) cands.push_back(q);
        // R6 filter
        vector<int> live;
        bool fork_now = white_fork_exists();
        for (int m : cands) {
            if (nwf == 1) { live.push_back(m); break; }
            bd.put(m, 1);
            bool refuted = false;
            if (fork_now) {
                int bf[4];
                if (bd.five_cells(1, bf, 4) == 0 && white_fork_exists()) refuted = true;
            }
            bd.take(m);
            if (!refuted) live.push_back(m);
        }
        if (live.empty()) return true;
        // order: strong moves first individually, weak moves in M9 batches (R7)
        vector<pair<int,int>> sc;
        for (int m : live) sc.push_back({-score_black(m), m});
        sort(sc.begin(), sc.end());
        int nind = (int)live.size() <= indiv_max ? (int)live.size() : nind_def;
        if (h <= nobatch_h) nind = live.size();       // small horizons: no batching needed
        // weak tail first (cheap if it works)
        vector<int> tail;
        for (size_t i = nind; i < sc.size(); i++) tail.push_back(sc[i].second);
        if (!tail.empty() && !refute_batch(tail, 0, tail.size(), h)) return false;
        for (int i = 0; i < nind; i++) {
            int m = sc[i].second;
            bd.put(m, 1);
            bool r = bd.five_through(m, 1) ? false : white(h - 1);
            bd.take(m);
            if (!r) return false;
        }
        return true;
    }

    // refute black moves tail[lo..hi) with superset batches, splitting on failure
    bool refute_batch(vector<int> &tail, int lo, int hi, int h) {
        if (out_of_budget) return false;
        int n = hi - lo;
        if (n <= 0) return true;
        if (n == 1) {
            int m = tail[lo];
            bd.put(m, 1);
            bool r = bd.five_through(m, 1) ? false : white(h - 1);
            bd.take(m);
            return r;
        }
        // build batch of at most 16 stones, chunks
        if (n > 16) {
            int mid = lo + 16;
            return refute_batch(tail, lo, mid, h) && refute_batch(tail, mid, hi, h);
        }
        for (int i = lo; i < hi; i++) bd.put(tail[i], 1);
        bool ok = !bd.five(1);
        bool r = false;
        if (ok) {
            long long saved = nodes;
            long long sub_budget_end = min(budget, nodes + max(20000LL, (budget - nodes) / 8));
            long long real_budget = budget; budget = sub_budget_end;
            r = white(h - 1);
            if (out_of_budget && nodes >= sub_budget_end && sub_budget_end < real_budget) out_of_budget = false; // local cap only
            budget = real_budget;
            (void)saved;
        }
        for (int i = lo; i < hi; i++) bd.take(tail[i]);
        if (r) return true;
        int mid = lo + n / 2;
        return refute_batch(tail, lo, mid, h) && refute_batch(tail, mid, hi, h);
    }

    bool white(int h) {
        if (out_of_budget) return false;
        if (h <= 0) return true;
        if (++nodes > budget) { out_of_budget = true; return false; }
        int wf[16];
        if (bd.five_cells(2, wf, 16) > 0) return true;           // R3
        int k = h / 2;                                             // black moves after this white move
        if (k == 0) return true;
        int bf[16]; int nbf = bd.five_cells(1, bf, 16);
        if (nbf >= 2) return false;                                // R5
        if (!any_viable(k)) return true;                           // R2
        Key K = key();
        { auto it = tt[1].find(K); if (it != tt[1].end()) { if (it->second.false_h >= h) return true; if (it->second.true_h <= h) return false; } }
        vector<int> cands;
        if (nbf == 1) cands.push_back(bf[0]);
        else {
            vector<pair<int,int>> sc;
            for (int q = 0; q < NC; q++) if (!bd.c[q]) {
                // only cells touching a black-viable line or a white-only line with >=2 stones
                bool rel = false;
                for (int l : CL[q]) { if (bd.nw[l]==0 && bd.nb[l] >= 5-k) { rel = true; break; } if (bd.nb[l]==0 && bd.nw[l] >= 2) { rel = true; break; } }
                if (rel) sc.push_back({-score_white(q), q});
            }
            sort(sc.begin(), sc.end());
            int lim = min((int)sc.size(), wbreadth);
            for (int i = 0; i < lim; i++) cands.push_back(sc[i].second);
        }
        bool res = false;
        for (int x : cands) {
            bd.put(x, 2);
            bool r = black(h - 1);
            bd.take(x);
            if (r) { res = true; break; }
            if (out_of_budget) break;
        }
        if (res) { TTE &e = tt[1][K]; if (e.false_h < h) e.false_h = h; }
        return res;
    }
};

// ---------------------------------------------------------------- brute force (validation)
// exact minimax: returns true iff black can force a five within h plies.
static bool bf_black_wins(Board &bd, int turn, int h) {
    if (h <= 0) return false;
    bool anymove = false;
    if (turn == 1) {
        for (int q = 0; q < NC; q++) if (!bd.c[q]) {
            anymove = true;
            bd.put(q, 1);
            bool w = bd.five_through(q, 1) || bf_black_wins(bd, 2, h - 1);
            bd.take(q);
            if (w) return true;
        }
        return false;
    } else {
        for (int q = 0; q < NC; q++) if (!bd.c[q]) {
            anymove = true;
            bd.put(q, 2);
            bool w = bd.five_through(q, 2) ? false : bf_black_wins(bd, 1, h - 1);
            bd.take(q);
            if (!w) return false;
        }
        return !anymove ? false : true;
    }
}

static int parse_sq(const string &s) { int x = s[0]-'A'; int y = atoi(s.c_str()+1)-1; if (x<0||x>=N||y<0||y>=N) { fprintf(stderr,"bad sq %s\n", s.c_str()); exit(2);} return y*N+x; }

int main(int argc, char **argv) {
    init_lines();
    if (argc >= 2 && string(argv[1]) == "gen") {
        // emit random positions with exact brute-force truth, for differential tests of other engines
        // line: truth h turn B:.. W:..   (truth 1 = black can force five within h plies)
        int trials = argc >= 3 ? atoi(argv[2]) : 1000; unsigned seed = argc >= 4 ? atoi(argv[3]) : 1;
        int emin = argc >= 5 ? atoi(argv[4]) : 10, emax = argc >= 6 ? atoi(argv[5]) : 16;
        int hmax = argc >= 7 ? atoi(argv[6]) : 7; double cap = argc >= 8 ? atof(argv[7]) : 3e8;
        mt19937_64 rng(seed);
        auto nm = [](int q){ string s; s += char('A' + q%N); s += to_string(q/N + 1); return s; };
        for (int t = 0; t < trials; t++) {
            Board bd; bd.clear();
            int empties = emin + rng() % (emax - emin + 1);
            int R = 2 + rng()%3;
            int cx = R + rng()%(N-2*R), cy = R + rng()%(N-2*R);
            vector<int> near;
            for (int q = 0; q < NC; q++) { int x=q%N,y=q/N; if (abs(x-cx)<=R+1 && abs(y-cy)<=R+1) near.push_back(q);}
            shuffle(near.begin(), near.end(), rng);
            if ((int)near.size() < empties) { t--; continue; }
            set<int> E(near.begin(), near.begin()+empties);
            int pb = 30 + rng()%41; bool okb = true;
            for (int q = 0; q < NC && okb; q++) if (!E.count(q)) {
                int col = ((int)(rng()%100) < pb) ? 1 : 2;
                auto bad4 = [&](int cc){ for (int l : CL[q]) { int own = cc==1?bd.nb[l]:bd.nw[l], opp = cc==1?bd.nw[l]:bd.nb[l]; if (own==5) return 2; } for (int l : CL[q]) { int own = cc==1?bd.nb[l]:bd.nw[l], opp = cc==1?bd.nw[l]:bd.nb[l]; if (own==4 && opp==0 && (rng()%100) < 70) return 1; } return 0; };
                bd.put(q, col);
                if (bad4(col)) { bd.take(q); bd.put(q, 3-col); if (bad4(3-col) == 2) okb = false; }
            }
            if (!okb) { t--; continue; }
            int turn = 1 + rng()%2; int h = 3 + rng()%(hmax-2); if (h > empties) h = empties;
            while (h > 3 && pow((double)empties, h) > cap) h--;
            bool truth = bf_black_wins(bd, turn, h);
            string B, W;
            for (int q = 0; q < NC; q++) { if (bd.c[q]==1) { if (!B.empty()) B += ','; B += nm(q);} else if (bd.c[q]==2) { if (!W.empty()) W += ','; W += nm(q);} }
            printf("%d %d %d B:%s W:%s\n", truth ? 1 : 0, h, turn, B.c_str(), W.c_str());
        }
        return 0;
    }
    if (argc >= 2 && string(argv[1]) == "selftest") {
        // random dense boards with few empty cells: compare against brute force
        int trials = argc >= 3 ? atoi(argv[2]) : 2000;
        mt19937_64 rng(12345);
        int agree = 0, unknown = 0, bad = 0, falses = 0, truths = 0, trivial = 0;
        for (int t = 0; t < trials; t++) {
            Solver S; S.budget = 2000000; S.wbreadth = 3 + rng()%6; if (rng()%2) { S.indiv_max = 1; S.nind_def = rng()%3; S.nobatch_h = 0; }
            Board &bd = S.bd; bd.clear();
            int empties = 8 + rng() % 5;
            vector<int> cells(NC); iota(cells.begin(), cells.end(), 0); shuffle(cells.begin(), cells.end(), rng);
            // keep empties in a cluster region to make lines matter: choose empties near center
            vector<int> emp;
            int cx = 3 + rng()%9, cy = 3 + rng()%9;
            vector<int> near;
            for (int q = 0; q < NC; q++) { int x=q%N,y=q/N; if (abs(x-cx)<=3 && abs(y-cy)<=3) near.push_back(q);}
            shuffle(near.begin(), near.end(), rng);
            set<int> E(near.begin(), near.begin()+empties);
            bool okb = true;
            for (int q = 0; q < NC && okb; q++) if (!E.count(q)) {
                int col = (rng()%100 < 50) ? 1 : 2;
                auto bad4 = [&](int cc){ for (int l : CL[q]) { int own = cc==1?bd.nb[l]:bd.nw[l], opp = cc==1?bd.nw[l]:bd.nb[l]; if (own==5) return 2; } for (int l : CL[q]) { int own = cc==1?bd.nb[l]:bd.nw[l], opp = cc==1?bd.nw[l]:bd.nb[l]; if (own==4 && opp==0 && (rng()%100) < 85) return 1; } return 0; };
                bd.put(q, col);
                if (bad4(col)) { bd.take(q); bd.put(q, 3-col); if (bad4(3-col) == 2) okb = false; }
            }
            if (!okb) { t--; continue; }
            int turn = 1 + rng()%2; int h = 3 + rng()%5; if (h > empties) h = empties;
            bool truth_black = bf_black_wins(bd, turn, h); truths += truth_black; { int kk = turn==1 ? (h+1)/2 : h/2; if (!S.any_viable(kk)) trivial++; }
            bool pf = (turn == 1) ? S.black(h) : S.white(h);
            if (pf) { falses++; if (truth_black) { bad++; fprintf(stderr, "UNSOUND trial %d turn %d h %d\n", t, turn, h); } else agree++; }
            else unknown++;
        }
        printf("selftest black_wins=%d trivial_noviable=%d trials=%d proven_false=%d (all correct=%s) unknown=%d bad=%d\n", truths, trivial, trials, falses, bad?"NO":"yes", unknown, bad);
        return bad ? 1 : 0;
    }
    // batch mode: read lines "turn h budget wbreadth B1,B2,... W1,W2,..." ; output "id result nodes"
    long long defbudget = argc >= 2 ? atoll(argv[1]) : 2000000;
    string line;
    while (getline(cin, line)) {
        if (line.empty()) continue;
        istringstream is(line);
        string id, bs, ws; int turn, h; long long budget; int wb;
        is >> id >> turn >> h >> budget >> wb >> bs >> ws;
        if (budget <= 0) budget = defbudget;
        Solver S; S.bd.clear(); S.budget = budget; S.wbreadth = wb;
        auto add = [&](const string &s, int col) { if (s == "-") return; string t; stringstream ss(s); while (getline(ss, t, ',')) { int q = parse_sq(t); if (S.bd.c[q]) { fprintf(stderr,"dup %s\n", t.c_str()); exit(3);} S.bd.put(q, col);} };
        add(bs, 1); add(ws, 2);
        const char *res;
        if (S.bd.five(1)) res = "BLACK_HAS_FIVE";
        else {
            auto t0 = chrono::steady_clock::now();
            bool pf = (turn == 1) ? S.black(h) : S.white(h);
            double dt = chrono::duration<double>(chrono::steady_clock::now()-t0).count();
            res = pf ? "FALSE" : (S.out_of_budget ? "UNKNOWN_BUDGET" : "UNKNOWN");
            printf("%s %s %lld %.2f\n", id.c_str(), res, S.nodes, dt);
            fflush(stdout);
            continue;
        }
        printf("%s %s 0 0\n", id.c_str(), res); fflush(stdout);
    }
}
