// C++17. Section 4 algorithms with strict SELECT deadlines.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Word = uint64_t;

struct Random {
    Word seed;
    Word next() {
        Word x = (seed += 0x9e3779b97f4a7c15ULL);
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
    int pick(int n) {
        assert(n>0);
        Word x,bound=n;
        do x=next(); while (x < -bound % bound);
        return int(x % bound);
    }
};

struct Graph {
    int n;
    bool directed,full;
    Random &rng;
    vector<vector<int>> adj;
    vector<unsigned char> edge;
    vector<int> degree;
    Graph(int n,bool directed,int size,Random &rng) :
            n(n),directed(directed),full(size<0),rng(rng),adj(n),
            edge(n*n,full),degree(n,full?n-1:0) {
        for (int u=0;u<n;++u) edge[u*n+u]=0;
        for (int left=size;left>0;) {
            int u=rng.pick(n), v=rng.pick(n);
            if (u==v || edge[u*n+v]) continue;
            insert(u,v);
            if (!directed) insert(v,u);
            --left;
        }
    }
    void insert(int u,int v) {
        adj[u].push_back(v); edge[u*n+v]=1; ++degree[u];
    }
    int select(int u) {
        if (!degree[u]) return -1;
        int v;
        do {
            if (full) v=rng.pick(n);
            else {
                auto &a=adj[u];
                int i=rng.pick(int(a.size()));
                v=a[i]; a[i]=a.back(); a.pop_back();
            }
        } while (edge[u*n+v]!=1);
        edge[u*n+v]=2; --degree[u];
        if (!directed) { edge[v*n+u]=2; --degree[v]; }
        return v;
    }
    bool deleted(int u,int v) const { return edge[u*n+v]==2; }
};

// A positive return counts calls through success, a negative return counts
// calls through exhaustion. Zero means unfinished at the largest deadline.
int matching(Graph &g,int limit) {
    vector<int> mate(g.n,-1);
    int u=0;
    for (int h=1;h<=limit;++h) {
        int v=g.select(u);
        if (v<0) return -h;
        int w=mate[v];
        mate[u]=v; mate[v]=u;
        if (w<0) {
            for (u=0;u<g.n && mate[u]>=0;++u) {}
            if (u==g.n) {
                for (int x=0;x<g.n;++x)
                    assert(mate[mate[x]]==x && g.deleted(x,mate[x]));
                return h;
            }
        } else { u=w; mate[u]=-1; }
    }
    return 0;
}

int tour(Graph &g,int limit,int t) {
    vector<int> path{0},cycle;
    vector<bool> seen(g.n);
    seen[0]=true;
    for (int h=0;;++h) {
        int u=path.back();
        if (int(path.size())==g.n-(t!=0) && g.deleted(u,t)) {
            vector<int> check(g.n);
            if (t) ++check[t];
            for (int i=0;i<int(path.size());++i) {
                assert(++check[path[i]]==1);
                assert(g.deleted(path[i],i+1<int(path.size())?path[i+1]:t));
            }
            return h;
        }
        if (h==limit) return 0;
        int v=g.select(u);
        if (v<0) return -h-1;
        if (v==t) continue;
        if (!seen[v]) {
            seen[v]=true; path.push_back(v);
        } else if (!g.directed) {
            auto it=find(path.begin(),path.end(),v);
            assert(it!=path.end());
            reverse(it+1,path.end());
        } else if (cycle.empty()) {
            auto it=find(path.begin(),path.end(),v);
            if (v && 2*(path.end()-it)>=g.n) {
                cycle.assign(it,path.end());
                path.erase(it,path.end());
            }
        } else {
            auto it=find(cycle.begin(),cycle.end(),v);
            if (it!=cycle.end()) {
                path.insert(path.end(),it,cycle.end());
                path.insert(path.end(),cycle.begin(),it);
                cycle.clear();
            }
        }
    }
}

int main() {
    const int runs=1000;
    Random rng{0x41b214de777e4b97ULL};
    cout<<"n,search,c,edges,runs,M,success,exhausted,unfinished\n";
    for (int n : {256,1024})
      for (int mode=0;mode<5;++mode)
        for (int c : {1,2,4,8,16,-1}) {
            bool directed=mode>=3;
            int N=c<0 ? -1 : int(ceil(c*n*log(n)));
            int cap=n*(n-1)/(directed?1:2);
            assert(N<=cap);
            array<int,3> limit{},ok{},dry{};
            array<double,3> M{};
            for (int j=0;j<3;++j) {
                M[j]=(mode ? 1. : .5) + .25*j;
                limit[j]=int(ceil(M[j]*n*log(n)))-1;
            }
            for (int i=0;i<runs;++i) {
                Graph g(n,directed,N,rng);
                int h=mode ? tour(g,limit[2],(mode+1)%2) : matching(g,limit[2]);
                for (int j=0;j<3;++j) {
                    ok[j]+=h>0 && h<=limit[j];
                    dry[j]+=h<0 && -h<=limit[j];
                }
            }
            const char* names[]={"PM","UHC-cycle","UHC-path","DHC-cycle","DHC-path"};
            for (int j=0;j<3;++j)
                cout<<n<<','<<names[mode]<<','<<c<<','<<(N<0 ? cap : N)<<','<<runs
                    <<','<<M[j]<<','<<ok[j]<<','<<dry[j]<<','<<runs-ok[j]-dry[j]<<'\n';
            cout.flush();
        }
}
