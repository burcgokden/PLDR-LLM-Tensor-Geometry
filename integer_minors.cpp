// Modular elimination for the maximal minors in Appendix C.
// integer_minors.py supplies primes below 2^25 and checks the reconstruction bound.
// Input is a row-major array of signed bytes in {-1,0,1}. Feed one prime per line on stdin.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <fstream>
#include <vector>
using namespace std;
using Z = int64_t;
Z inv(Z a, Z p) {
    Z y=1;
    for(Z k=p-2; k; k/=2) { if(k&1) y=y*a%p; a=a*a%p; }
    return y;
}
// All updates are exact. Each entry is initially 0 or ±1, then receives
// at most 2187 products of factors of absolute value less than 2^25.
void check(int n, int m, const vector<int8_t>& bits, Z p){
    vector<vector<Z>> a;
    for(int i=0;i<n;i++)
        a.emplace_back(bits.data()+i*m, bits.data()+(i+1)*m);
    Z d=1;
    constexpr int B=64;
    for(int start=0;start<n-1;start+=B){
        int end=min(start+B,n-1);
        for(int i=start;i<end;i++){
            int k=i;
            while(k<n && a[k][i]%p==0) ++k;
            if(k==n) { d=0; break; }
            if(k!=i){ swap(a[k],a[i]); d=-d; }
            Z *r=a[i].data();
            Z v=r[i]%p;
            d=d*v%p;
            Z w=inv(v,p);
            // Apply pending row operations to the rest of this pivot row.
            for(int j=start;j<i;j++){
                Z f=r[j];
                if(f) for(int h=end;h<m;h++) r[h]-=f*a[j][h];
            }
            for(int j=i+1;j<m;j++) r[j]=r[j]%p*w%p;
            for(int l=i+1;l<n;l++){
                Z *b=a[l].data();
                Z f=b[i]%=p;
                if(f) for(int j=i+1;j<end;j++) b[j]-=f*r[j];
            }
        }
        if(!d) break;
        // Apply the deferred operations in cache-sized panels.
        for(int h=end;h<m;h+=192)
          for(int i=end;i<n;i++){
            Z *b=a[i].data();
            for(int l=start;l<end;l++){
                Z f=b[l];
                Z *r=a[l].data();
                if(f) for(int j=h;j<min(m,h+192);j++) b[j]-=f*r[j];
            }
          }
    }
    cout << p;
    for(int j=n-1;j<m;j++)
        cout << " " << ((d*(a[n-1][j]%p)%p+p)%p);
    cout << '\n';
}
int main(int argc,char **argv){
    if(argc!=3) return 1;
    int n=stoi(argv[1]);
    if(n!=2187 && n!=729 && n!=625 && n!=1296 && n!=2048) return 2;
    ifstream in(argv[2],ios::binary|ios::ate);
    if(!in) return 3;
    Z size=in.tellg();
    if(size<n*n || size>n*2300 || size%n!=0) return 4;
    vector<int8_t> data(size);
    in.seekg(0);
    if(!in.read((char*)data.data(),size)) return 5;
    if (any_of(data.begin(),data.end(),[](int8_t x){return x>1 || x< -1;})) return 7;
    for(Z p;cin>>p;) {
        if(p<2 || p>=(1<<25)) return 6;
        check(n,size/n,data,p);
    }
}
