// Independent verifier of discrete polygon layouts. Uses output of finite_input.py.
// For each box try a convex combination of two routes on each of its triangles.
// Use only sufficient inequalities. Recurse on the lattice if inconclusive.
#include <iostream>
#include <fstream>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <utility>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr int N=714285, M=22;
constexpr I K=1000000000000LL, pi=3141592653590LL, Q=10000000000LL;
I lut[500002];
void ensure(bool b){if(!b){cerr<<"validation error\n";exit(2);}}
struct Layout{
    int m,f[M];
    I x[M+1];
    vector<pair<int,int>> E;
} L[6];
struct Choice{int id=-1; int x[M+1]{};};
Choice changes[N+1];
void readfiles(){
    ifstream in("finite.in");
    for(auto& l:L){
        int e;
        in>>l.m>>e;ensure(in&&l.m>=3&&l.m<=M&&e>0&&e<100);
        for(int i=0;i<l.m;i++){in>>l.f[i];ensure(in&&l.f[i]>=0&&l.f[i]<l.m);}
        for(int i=0;i<=l.m;i++){in>>l.x[i];ensure(in&&0<=l.x[i]&&l.x[i]<=Q);}
        while(e--){int u,v;in>>u>>v;ensure(in&&u>=0&&v<l.m&&u<v);l.E.push_back({u,v});}
    }
    for(int i=0;i<3732;i++){
        int n,t;in>>n>>t;ensure(in&&n>=3&&n<=N&&t>=0&&t<6&&changes[n].id==-1);
        changes[n].id=t;
        for(int j=0;j<=L[t].m;j++){
            in>>changes[n].x[j];ensure(in&&changes[n].x[j]>=0&&changes[n].x[j]<=n);
        }
    }
    string more;ensure(!(in>>more));
    ifstream f("sines.bin",ios::binary);
    f.read(reinterpret_cast<char*>(lut),sizeof(I)*500001);ensure(f.good());
    for(int i=0;i<=500000;i++)ensure(lut[i]>=0&&lut[i]<=K);
    lut[500001]=K;
}
struct Totals{I boxes=0,blends=0,leaves=0,merges=0;};
struct End{int x;I w[3];};
struct Row{I s[3];};
// Want one row A or a mixture A+t*B, t>0, nonpositive at all three vertices.
bool certified(Row *r){
    int mask[9];
    for(int i=0;i<9;i++){
        auto p=r[i].s;
        mask[i]=(p[0]>0)+2*(p[1]>0)+4*(p[2]>0);
        if(!mask[i])return true;
    }
    for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(!(mask[i]&mask[j])){
        I a=0,b=1,c=1,d=0;
        bool ok=true;
        for(int k=0;k<3;k++){
            I u=r[i].s[k],v=r[j].s[k];
            if(u>0){
                if(v>=0){ok=false;break;}
                if(W(u)*b>W(a)*(-v))a=u,b=-v;
            }else if(v>0 && W(-u)*d<W(c)*v)c=-u,d=v;
        }
        if(ok && W(a)*d<=W(b)*c)return true;
    }
    return false;
}
struct Check{
    int n,m,t;
    const Layout& l;
    int X[M+1],pos[M][3];
    I h[M][M],middle[3][3];
    Totals stat;
    Check(int nn,int goal=14451,bool ignore=false):n(nn),t(goal),l(L[(ignore||changes[n].id<0)?0:changes[n].id]){
        m=l.m;
        for(int i=0;i<=m;i++)X[i]=(ignore||changes[n].id<0)?(l.x[i]*n+Q/2)/Q:changes[n].x[i];
    }
    // Linear interpolation of lower samples, floor after weighting.
    I lower(int x)const{
        I k=1000000LL*min(x,n-x);
        int a=k/n,b=k-I(a)*n;
        return ((n-b)*lut[a]+b*lut[a+1])/n;
    }
    I arc(int x)const{return (pi*x+n-1)/n;}
    End point(int s,int x)const{
        return {x,{arc(x-X[s]),arc(X[s+1]-x),lower(abs(x-X[l.f[s]]))+5}};
    }
    I error(I dx)const{
        if(dx<2)return 0; // Lattice points then lie at the two endpoints.
        I den=4LL*n*n;
        return I((W(5)*K*dx*dx+den-1)/den);
    }
    bool box(int i,int j,const End& a,const End& b,const End& c,const End& d){
        stat.boxes++;
        if(20*(d.x-a.x)<=9*n||20*(n-c.x+b.x)<=9*n)return true;
        I p=lower(c.x-a.x)*t/10000,q=lower(d.x-b.x)*t/10000;
        I r=lower(c.x-b.x)*t/10000,s=lower(d.x-a.x)*t/10000;
        I e=error(b.x-a.x),f=error(d.x-c.x);
        Row left[9],right[9];
        for(int u=0;u<3;u++)for(int v=0;v<3;v++){
            int k=3*u+v;
            I w=middle[u][v]+(u==2?e:0)+(v==2?f:0);
            I l1=w+a.w[u]+c.w[v]-p,l2=w+b.w[u]+d.w[v]-q;
            I l3=w+b.w[u]+c.w[v]-r,l4=w+a.w[u]+d.w[v]-s;
            if(max(max(l1,l2),max(l3,l4))<=0)return true;
            left[k]={{l1,l2,l3}};right[k]={{l1,l2,l4}};
        }
        if(certified(left)&&certified(right)){stat.blends++;return true;}
        if(a.x==b.x&&c.x==d.x)return false;
        if(b.x-a.x>=d.x-c.x){
            int z=(a.x+b.x)/2;
            return box(i,j,a,point(i,z),c,d)&&box(i,j,point(i,z+1),b,c,d);
        }
        int z=(c.x+d.x)/2;
        return box(i,j,a,b,c,point(j,z))&&box(i,j,a,b,point(j,z+1),d);
    }
    bool run(){
        if(X[0]||X[m]!=n)return false;
        for(int i=0;i<m;i++){
            if(X[i]>X[i+1]||20*(X[i+1]-X[i])>9*n)return false;
            stat.merges+=X[i]==X[i+1];
            fill(h[i],h[i]+m,8*K);h[i][i]=0;
            pos[i][0]=i;pos[i][1]=(i+1)%m;pos[i][2]=l.f[i];
        }
        for(auto [i,j]:l.E)h[i][j]=h[j][i]=lower(X[j]-X[i])+5;
        for(int i=0;i<m;i++){
            int j=(i+1)%m;
            h[i][j]=h[j][i]=min(h[i][j],arc(X[i+1]-X[i]));
        }
        // Symmetric min-plus elimination.
        for(int k=0;k<m;k++)for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)
            if(h[i][k]+h[k][j]<h[i][j])h[i][j]=h[j][i]=h[i][k]+h[k][j];
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
            if(20*(X[j+1]-X[i])<=9*n||20*(n-X[j]+X[i+1])<=9*n)continue;
            for(int u=0;u<3;u++)for(int v=0;v<3;v++)middle[u][v]=h[pos[i][u]][pos[j][v]];
            if(!box(i,j,point(i,X[i]),point(i,X[i+1]),point(j,X[j]),point(j,X[j+1])))return false;
        }
        return true;
    }
};
int main(){
    readfiles();
    constexpr int end=N;
    ensure(end>=3&&end<=N);
    ensure(!Check(4,14000).run());
    int neg=0;
    for(int n=3;n<=1000;n++)if(changes[n].id>=0&&!Check(n,14451,true).run()){neg=n;break;}
    ensure(neg);
    cout<<"REJECT below square optimum, REJECT omitted override n="<<neg<<endl;
    I total=0,tried=0,bad=0,over=0,blends=0,merges=0;
    vector<int> pass(end+1,0);
    for(int start=3;start<=end;start+=40000){
        int stop=min(start+39999,end);
        #pragma omp parallel for schedule(dynamic,64) reduction(+:total,tried,bad,over,blends,merges)
        for(int n=start;n<=stop;n++){
            Check w(n);bool ok=w.run();
            pass[n]=ok?1:-1;bad+=!ok;tried++;over+=changes[n].id>=0;
            total+=w.stat.boxes;blends+=w.stat.blends;merges+=w.stat.merges;
        }
        cout<<"through "<<stop<<" tested "<<tried<<" overrides "<<over<<" unresolved "<<bad<<" boxes "<<total<<" triangle tests passed "<<blends<<" collapsed sectors "<<merges<<endl;
    }
    for(int n=3;n<=end;n++)if(pass[n]!=1)cout<<"unresolved "<<n<<'\n';
    ensure(bad==0&&tried==end-2&&(end<N||over==3732));
    cout<<(end==N?"FULL PASS":"PARTIAL PASS")<<" 14451/10000"<<endl;
}
