#include<cassert>
#include<bits/stdc++.h>
using namespace std;
const int n=36,m=630;
using L=long long;
using Q=bitset<m>;
int A[m],B[m]; L W[m],T[m]; Q C[m],unit[m];
struct Node{Q q;int e,l,r;array<L,n> p;};
vector<Node> out;
struct Step{int e,l,r;};
vector<Step> inp;
int parse(){
 string s;int e;cin>>s>>e;
 if(s=="X")return ~e;
 int l;if(s=="D"){cin>>l;l=~l;}else l=parse();
 int r=parse();inp.push_back({e,l,r});return inp.size()-1;
}
using D=array<L,n>;
D d[n];
void add(int i,int j,L w){
 if(w>=d[i][j])return;
 D u=d[i],v=d[j];
 for(int a=0;a<n;a++){
 if(u[a]+w>=v[a]&&v[a]+w>=u[a])continue;
 for(int b=0;b<n;b++)d[a][b]=min({d[a][b],u[a]+w+v[b],v[a]+w+u[b]});
 }
}
vector<int> leaves;
// g marks unavailable edges. Restore irrelevant deletions greedily.
int leaf(Q g,int t){
 for(int i:leaves)if((out[i].q&~g).none())return i;
 int a=A[t],b=B[t];
 for(int i=0;i<n;i++){d[i].fill(100000000000000000);d[i][i]=0;}
 for(int i=0;i<m;i++)if(!g[i])d[A[i]][B[i]]=d[B[i]][A[i]]=W[i];
 for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i][j]=min(d[i][j],d[i][k]+d[k][j]);
 assert(d[a][b]>=T[t]);
 Q q;
 for(int i=0;i<m;i++)if(g[i]){
 int x=A[i],y=B[i];
 if(min(d[a][x]+d[b][y],d[b][x]+d[a][y])+W[i]>=T[t])add(x,y,W[i]);else q[i]=1;
 }
 D p=d[a];for(auto &x:p)x=min(x,T[t]);
 for(int i=0;i<m;i++)assert(q[i]==(abs(p[A[i]]-p[B[i]])>W[i]));
 leaves.push_back(out.size());out.push_back({q,t,-1,-1,p});return out.size()-1;
}
map<Q,int,decltype([](Q a,Q b){Q c=a^b;return c.any()&&b[c._Find_first()];})> cache;
// Return an OR of edges within g, required by any putative solution.
int solve(int k,Q g){
 if(k<0)return leaf(g,~k);
 auto [e,l,r]=inp[k];
 int y=solve(r,g|unit[e]);
 if(!out[y].q[e])return y;
 int x=solve(l,g|C[e]);
 if((out[x].q&C[e]).none())return x;
 Q q=(out[y].q&~unit[e])|(out[x].q&~C[e]);
 if(cache.count(q))return cache[q];
 int t=out.size();cache[q]=t;out.push_back({q,e,x,y,{}});return t;
}
set<int> used;
void mark(int i){if(i<0||!used.insert(i).second)return;mark(out[i].l);mark(out[i].r);}
int main(){
 for(int i=0;i<m;i++){cin>>A[i]>>B[i]>>W[i]>>T[i]>>C[i];unit[i][i]=1;}
 int z=solve(parse(),{});assert(out[z].q.none());mark(z);
 int cnt=0,sz=0;
 for(int i:used){auto &[q,e,l,r,p]=out[i];cout<<i<<" "<<e<<" "<<l<<" "<<r<<" "<<q;
 if(l<0){cnt++;sz+=q.count();for(L v:p)cout<<" "<<v;}cout<<"\n";}
 cerr<<out.size()<<" used "<<used.size()<<" leaves "<<cnt<<" sizes "<<sz<<endl;
}
