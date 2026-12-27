// Independent check with a coarser cosine table and adaptive subdivision.
#ifdef NDEBUG
#error assertions required
#endif
#include <bits/stdc++.h>
using namespace std;
using I = long long;
using W = uint64_t;
constexpr I S = 1000000;
int cost[36001];
// Integer Taylor arithmetic on [0, pi/2], rounded to the nearest millionth.
int cosine(int i) {
  if (i > 18000)
    return cosine(36000 - i);
  if (i > 9000)
    return -cosine(18000 - i);
  constexpr I P = 1000000000000000LL;
  using Z = __int128;
  I x = Z(3141592653589793LL) * i / 18000;
  I q = Z(x) * x / P, r = P;
  for (int j = 12; j >= 1; j--)
    r = P - Z(r) * q / (P * 2 * j * (2 * j - 1));
  return (r + 500000000) / 1000000000;
}
int co(int i) {
  assert(abs(i) <= 36000);
  return cost[abs(i)];
}
int si(int i) {
  return co(i - 9000);
}
int gap(int i, int j) {
  return min(abs(i - j), 36000 - abs(i - j));
}
struct Box {
  int x, y, w, h;
}; // [x,x+w] from south, [y,y+h] longitude
int cmp(Box a, Box b) {
  int d = gap(a.y + a.h / 2, b.y + b.h / 2), e = (a.h + 1) / 2 + (b.h + 1) / 2;
  int u = co(min(18000, d + e)), v = co(max(0, d - e));
  I l = 2 * S * S * S, h = -l;
  for (int i : {a.x, a.x + a.w})
    for (int j : {b.x, b.x + b.w}) {
      I A = I(co(i)) * co(j) * S, B = I(si(i)) * si(j);
      l = min(l, A + B * u);
      h = max(h, A + B * v);
    }
  I error = 6 * S * S + I(40000000000LL) * (a.w * a.w + b.w * b.w);
  l -= error;
  h += error;
  return int(l <= S * S * S / 2 && S * S * S / 2 <= h) + 2 * int(l <= 206200 * S * S);
}
const int M = 45000;
Box boxes[M];
int N;
vector<vector<unsigned char>> table;
struct Bits {
  vector<W> x;
  Bits(int n = 0) : x((n + 63) / 64) {}
  void set(int i) {
    x[i / 64] |= 1ULL << (i % 64);
  }
  void drop(int i) {
    x[i / 64] &= ~(1ULL << (i % 64));
  }
  int head(int k = 0) const {
    while (k < int(x.size()) && !x[k])
      k++;
    return k == int(x.size()) ? -1 : k * 64 + __builtin_ctzll(x[k]);
  }
  void intersect(const Bits &b) {
    for (int i = 0; i < x.size(); i++)
      x[i] &= b.x[i];
  }
};
int p[M], K, ids[12];
vector<Bits> E;
long calls, leaves, bad;
using Graph = array<int, 12>;
Graph model[2];
int pop(int i) {
  return __builtin_popcount(i);
}
void init() {
  int idx = 0;
  for (bool hcp : {false, true}) {
    vector<array<int, 3>> v = {{3, 0, 0},  {0, 3, 0},  {-3, 3, 0},
                               {-3, 0, 0}, {0, -3, 0}, {3, -3, 0}};
    for (int s : {1, -1}) {
      int u = hcp ? 1 : s;
      v.push_back({u, u, s});
      v.push_back({-2 * u, u, s});
      v.push_back({u, -2 * u, s});
    }
    for (int i = 0; i < 12; i++)
      for (int j = 0; j < 12; j++) {
        int a = v[i][0] - v[j][0], b = v[i][1] - v[j][1], c = v[i][2] - v[j][2];
        if (a * a + b * b + a * b + 6 * c * c == 9)
          model[idx][i] |= 1 << j;
      }
    idx++;
  }
}
bool iso(Graph &g, Graph &a, int i, int used, int *m) {
  if (i == 12)
    return true;
  for (int k = 0; k < 12; k++)
    if (!(used >> k & 1)) {
      int j = 0;
      while (j < i && ((g[i] >> j & 1) == (a[k] >> m[j] & 1)))
        j++;
      if (j == i) {
        m[i] = k;
        if (iso(g, a, i + 1, used | 1 << k, m))
          return true;
      }
    }
  return false;
}
map<Graph, int> known;
int T[12][12];
long total[2], splits;
bool impossible(array<Box, 12> &b, int d) {
  for (int i = 0; i < 12; i++)
    for (int j = 0; j < i; j++)
      if (!cmp(b[i], b[j]))
        return true;
  if (d == 0)
    return false;
  int k = 0;
  for (int i = 1; i < 12; i++)
    if (max(b[i].w, b[i].h) > max(b[k].w, b[k].h))
      k = i;
  auto t = b;
  if (b[k].w > b[k].h) {
    b[k].w /= 2;
    t[k].x += b[k].w;
    t[k].w -= b[k].w;
  } else {
    b[k].h /= 2;
    t[k].y += b[k].h;
    t[k].h -= b[k].h;
  }
  return impossible(b, d - 1) && impossible(t, d - 1);
}
void test() {
  leaves++;
  Graph g{};
  for (int i = 0; i < 12; i++)
    for (int j = 0; j < i; j++) {
      assert(T[i][j]);
      if (T[i][j] == 1) {
        g[i] |= 1 << j;
        g[j] |= 1 << i;
      }
    }
  auto [it, fresh] = known.emplace(g, -1);
  if (fresh) {
    int m[12];
    for (int k = 0; k < 2; k++)
      if (iso(g, model[k], 0, 0, m))
        it->second = k;
  }
  if (it->second < 0) {
    array<Box, 12> b;
    for (int i = 0; i < 12; i++)
      b[i] = boxes[p[ids[i]]];
    assert(impossible(b, 48));
    splits++;
    bad++;
  } else
    total[it->second]++;
}
void search(Bits &s, int l) {
  calls++;
  if (l == 12) {
    test();
    return;
  }
  Bits rest = s;
  // Greedily partition into independent sets. Branch only on the last colors.
  for (int col = 0; col < 11 - l; col++) {
    int i = rest.head();
    if (i < 0)
      return;
    Bits t = rest;
    while (i >= 0) {
      rest.drop(i);
      for (int k = i / 64; k < t.x.size(); k++)
        t.x[k] &= ~E[i].x[k];
      t.drop(i);
      i = t.head(i / 64);
    }
  }
  for (int i = rest.head(); i >= 0; i = rest.head(i / 64)) {
    ids[l] = i;
    for (int k = 0; k < l; k++) {
      int a = p[i], b = p[ids[k]];
      if (a < b)
        swap(a, b);
      T[l][k] = T[k][l] = table[a][b];
    }
    s.drop(i);
    rest.drop(i);
    Bits t = s;
    t.intersect(E[i]);
    search(t, l + 1);
  }
}
void check(vector<Box> ring) {
  K = 5;
  for (int i = 0; i < 5; i++) {
    boxes[i] = ring[i];
    p[i] = ids[i] = i;
  }
  for (int i = 5; i < N; i++) {
    bool ok = 1;
    for (int j = 1; j < 5; j++)
      if (!cmp(boxes[j], boxes[i])) {
        ok = 0;
        break;
      }
    if (ok)
      p[K++] = i;
  }
  for (int i = 1; i < K; i++)
    for (int j = 0; j < min(i, 5); j++) {
      int a = p[i], b = p[j];
      table[a][b] = cmp(boxes[a], boxes[b]);
      if (i < 5)
        T[i][j] = T[j][i] = table[a][b];
    }
  Bits s(K);
  E.assign(K, Bits(K));
  for (int i = 5; i < K; i++) {
    s.set(i);
    for (int j = 5; j < i; j++)
      if (table[p[i]][p[j]]) {
        E[i].set(j);
        E[j].set(i);
      }
  }
  calls = leaves = bad = 0;
  search(s, 5);
  cout << K << " " << calls << " " << leaves << " " << bad << endl;
}
int main() {
  init();
  int w = 200, h = 150;
  for (int i = 0; i <= 36000; i++)
    cost[i] = cosine(i);
  N = 5;
  for (int i = 0; i < 10200; i += w) {
    int step = i < 1500 ? 4 * w : i < 3000 ? 2 * w : w;
    for (int j = 0; j < 36000; j += step)
      boxes[N++] = {i, j, min(w, 10200 - i), step};
  }
  assert(N <= M);
  table.resize(N);
  for (int i = 0; i < N; i++) {
    table[i].resize(i);
    for (int j = 5; j < i; j++)
      table[i][j] = cmp(boxes[i], boxes[j]);
  }
  cout << "size " << N << endl;
  vector<Box> base{{18000, 0, 0, 0}, {12000, 0, 0, 0}, {12000, 7052, 0, 1}};
  auto run = [&](int a, int w, int b, int h) {
    auto r = base;
    r.push_back({12000, a, 0, w});
    r.push_back({12000, b, 0, h});
    check(r);
  };
  run(14105, 1, 21158, 1);
  run(16386, 480, 25719, 947);
  run(16866, 466, 26200, 466);
  for (int i = 16386; i <= 18000; i += h) {
    cout << i << " alt ";
    run(i, h, i + 7052, h + 1);
    cout << i << " adj ";
    run(14105, 1, i + 7052, h + 1);
  }
  cout << "FCC " << total[0] << " HCP " << total[1] << " refined " << splits << endl;
}
