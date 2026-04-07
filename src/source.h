#include <bits/stdc++.h>

using namespace std;

const int N = 1e4 + 10;
const int mul = 233, Mod = 998244353;

int query(int x, int y, int z);

int A[N];

struct Element {
    int val, id;
    bool operator<(const Element& o) const {
        return val < o.val;
    }
};

int guess(int n, int Taskid) {
    memset(A, 0, sizeof A);

    int q_res[6][6][6];
    for(int i=1; i<=3; ++i) {
        for(int j=i+1; j<=4; ++j) {
            for(int k=j+1; k<=5; ++k) {
                q_res[i][j][k] = query(i, j, k);
                q_res[i][k][j] = q_res[j][i][k] = q_res[j][k][i] = q_res[k][i][j] = q_res[k][j][i] = q_res[i][j][k];
            }
        }
    }

    int u = -1, v = -1, S15 = -1;
    for(int i=1; i<=4; ++i) {
        for(int j=i+1; j<=5; ++j) {
            vector<int> vals;
            for(int k=1; k<=5; ++k) {
                if(k != i && k != j) vals.push_back(q_res[i][j][k]);
            }
            if(vals[0] == vals[1] && vals[1] == vals[2]) {
                u = i; v = j; S15 = vals[0];
                break;
            }
        }
        if(u != -1) break;
    }

    vector<int> R;
    for(int i=1; i<=5; ++i) {
        if(i != u && i != v) R.push_back(i);
    }

    auto process = [&](int node, int &idx_unique, int &S_unique, int &S_repeated, bool &is_x1) {
        int v0 = q_res[node][R[0]][R[1]];
        int v1 = q_res[node][R[0]][R[2]];
        int v2 = q_res[node][R[1]][R[2]];
        if(v0 == v1) {
            S_repeated = v0; S_unique = v2;
            idx_unique = R[0];
        } else if(v0 == v2) {
            S_repeated = v0; S_unique = v1;
            idx_unique = R[1];
        } else {
            S_repeated = v1; S_unique = v0;
            idx_unique = R[2];
        }
        is_x1 = (S_unique < S_repeated);
    };

    int idx_u_missing, S_u_uniq, S_u_rep; bool u_is_x1;
    process(u, idx_u_missing, S_u_uniq, S_u_rep, u_is_x1);

    int idx_v_missing, S_v_uniq, S_v_rep; bool v_is_x1;
    process(v, idx_v_missing, S_v_uniq, S_v_rep, v_is_x1);

    int idx1, idx5, S13, S35, S14, S25, idx2, idx4;
    if(u_is_x1) {
        idx1 = u; idx5 = v;
        S13 = S_u_uniq; S14 = S_u_rep; idx4 = idx_u_missing;
        S35 = S_v_uniq; S25 = S_v_rep; idx2 = idx_v_missing;
    } else {
        idx1 = v; idx5 = u;
        S13 = S_v_uniq; S14 = S_v_rep; idx4 = idx_v_missing;
        S35 = S_u_uniq; S25 = S_u_rep; idx2 = idx_u_missing;
    }

    int idx3 = -1;
    for(int x : R) {
        if(x != idx2 && x != idx4) idx3 = x;
    }

    int x3 = (S13 + S35 - S15) / 2;
    int x1 = S13 - x3;
    int x5 = S35 - x3;
    int x4 = S14 - x1;
    int x2 = S25 - x5;

    A[idx1] = x1;
    A[idx2] = x2;
    A[idx3] = x3;
    A[idx4] = x4;
    A[idx5] = x5;

    set<Element> known;
    set<pair<int, int>> diffs;

    for(int i=1; i<=5; ++i) known.insert({A[i], i});
    auto it = known.begin();
    auto next_it = it; ++next_it;
    while(next_it != known.end()) {
        diffs.insert({next_it->val - it->val, it->val});
        it = next_it;
        ++next_it;
    }

    for(int k=6; k<=n; ++k) {
        auto min_diff_it = diffs.begin();
        int u_val = min_diff_it->second;
        
        auto it_u = known.lower_bound({u_val, 0});
        auto it_v = it_u; ++it_v;
        
        int u_id = it_u->id;
        int v_id = it_v->id;
        int v_val = it_v->val;
        
        int Q = query(u_id, v_id, k);
        int Ak = -1;
        if(Q < u_val + v_val) {
            Ak = Q - v_val;
        } else if(Q > u_val + v_val) {
            Ak = Q - u_val;
        } else {
            if(it_u != known.begin()) {
                auto it_w = known.begin();
                int w_id = it_w->id;
                int w_val = it_w->val;
                int Q2 = query(w_id, u_id, k);
                Ak = Q2 - w_val;
            } else {
                auto it_w = known.end(); --it_w;
                int w_id = it_w->id;
                int w_val = it_w->val;
                int Q2 = query(v_id, w_id, k);
                Ak = Q2 - w_val;
            }
        }
        A[k] = Ak;
        
        Element ek = {Ak, k};
        auto res = known.insert(ek);
        auto it_k = res.first;
        
        auto it_prev = it_k; 
        bool has_prev = (it_k != known.begin());
        if(has_prev) --it_prev;
        
        auto it_next = it_k; ++it_next;
        bool has_next = (it_next != known.end());
        
        if(has_prev && has_next) {
            diffs.erase({it_next->val - it_prev->val, it_prev->val});
        }
        if(has_prev) {
            diffs.insert({it_k->val - it_prev->val, it_prev->val});
        }
        if(has_next) {
            diffs.insert({it_next->val - it_k->val, it_k->val});
        }
    }

    int ret = 0;
    for (int i = n; i; i--) ret = 1ll * (ret + A[i]) * mul % Mod;
    return ret;
}