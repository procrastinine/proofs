// Covariance of the charge transferred through two cuts in the classical
// circuit on lines in C^d (rank-one projections), for the comparison with
// stationary KPZ in the manuscript.
//
// Build, one binary for each number of colours d:
//   c++ -O3 -ffast-math -march=native -std=c++20 -pthread -DCOLOURS=3 colour_circuit.cpp -o lines3
// Run:
//   lines3 lambda cells minPeriods maxPeriods samples firstSeed workers run.tsv
//
// Sample i uses the seed firstSeed+i and is independent of all others. For
// every dyadic number of periods n between minPeriods and maxPeriods one row
// is written per sample, containing the seed, n, the width
// W = ((d+1) lambda^2 n^2)^(1/3)/2 and, for k = 0..96, the average over cuts j
// and over the maxPeriods/n blocks of n periods of
//   Tr(J_j J_{j+m}) / (2 (1-1/d) W),
// where m is the integer nearest to k W/12 and J_j is the traceless matrix
// transferred through the boundary after cell j during one block.
// The program refuses a ring on which two cones of dependence could meet.
//
// Compiled with -DMOMENTS, the program records instead, for every n, the
// averages over cuts, blocks and the d(d-1) off-diagonal components c of the
// transferred matrix of c^2 and c^4 (columns m2 and m4). Each off-diagonal
// component is the transfer of a charge with eigenvalues (1,-1,0,...)/sqrt2,
// and by SU(d) invariance all of them have the same law. The excess kurtosis
// of the transfer through one cut is m4/m2^2-3 for the pooled averages.
//
// A run can be interrupted at any time. Every finished sample is appended to
// the output file at once. Starting the same command again keeps the samples
// that are complete in the file, removes a partly written one, and computes
// only the missing seeds. More samples are added by a further run with
// different seeds and its own output file.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstring>
#include <cstdio>
#include <fstream>
#include <mutex>
#include <sstream>
#include <string>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numbers>
#include <random>
#include <stdexcept>
#include <thread>
#include <vector>

#ifndef COLOURS
#define COLOURS 3
#endif
constexpr int d=COLOURS, lags=96;
#ifdef MOMENTS
constexpr bool moments=true;
#else
constexpr bool moments=false;
#endif
// Fields per output row: seed, n, W and the recorded values.
constexpr int row_fields=moments ? 5 : lags+4;
static_assert(d>=2);
#include <cstdlib>
// Stagger the start of each array so that parallel streams do not share cache sets.
template<class T> struct Staggered {
    using value_type=T;
    Staggered()=default;
    template<class U> Staggered(const Staggered<U>&) {}
    T* allocate(std::size_t n) {
        static std::atomic<unsigned> counter{0};
        std::size_t shift=64*(1+(counter++*37u)%251u);
        char* raw=static_cast<char*>(std::malloc(n*sizeof(T)+shift+64));
        if (!raw) throw std::bad_alloc();
        char* p=raw+shift;
        std::memcpy(p-sizeof(char*),&raw,sizeof(char*));
        return reinterpret_cast<T*>(p);
    }
    void deallocate(T* p,std::size_t) {
        char* raw;
        std::memcpy(&raw,reinterpret_cast<char*>(p)-sizeof(char*),sizeof(char*));
        std::free(raw);
    }
    template<class U> bool operator==(const Staggered<U>&) const {return true;}
};
using Array=std::vector<double,Staggered<double>>;
using Sample=std::vector<Array>;
template<int components> struct Field {
    std::array<Array,components> part;
    explicit Field(int n) { for (auto& p:part) p.resize(n); }
    int size() const { return int(part[0].size()); }
    double* operator[](int k) {return part[k].data();}
    const double* operator[](int k) const {return part[k].data();}
};

using Frame=Field<2*d>;
using Charge=Field<d*d>;

static void start(Frame& x,std::mt19937_64& engine) {
    std::normal_distribution<double> gaussian;
    for(int i=0;i<x.size();++i) {
        double norm=0;
        for (int k=0;k<2*d;++k) {
            x[k][i]=gaussian(engine);
            norm+=x[k][i]*x[k][i];
        }
        norm=1./std::sqrt(norm);
        for (int k=0;k<2*d;++k) x[k][i]*=norm;
    }
}

static double error(const Frame& x) {
    double err=0;
    for(int i=0;i<x.size();++i) {
        double norm=0;
        for(int k=0;k<2*d;++k) norm+=x[k][i]*x[k][i];
        err=std::max(err,std::abs(norm-1.));
    }
    return err;
}

// For unit columns a and b, c=a*b denotes the Hermitian inner product.
// The outgoing pair is (i c a + l b, l a + i conj(c) b)/sqrt(l^2+|c|^2).
// At a cell boundary accumulate the matrix aa* - a'a'* in an orthonormal
// Hermitian basis, so a dot product is the unnormalized matrix trace.
template<class V> static inline V load(const double* p) {
    V v;
    std::memcpy(&v,p,sizeof(V));
    return v;
}
template<class V> static inline void put(double* p,V v) {
    std::memcpy(p,&v,sizeof(V));
}
template<class V> static inline void add(double* p,V v) {
    put(p,load<V>(p)+v);
}
static inline double invnorm(double x) {return 1./std::sqrt(x);}
// Several neighbouring bonds are updated together in one SIMD vector.
#ifndef VEC
#define VEC 2
#endif
#if (defined(__clang__) || defined(__GNUC__)) && !defined(SCALAR_ONLY)
#define HAVE_PACK 1
typedef double Pack __attribute__((vector_size(8*VEC)));
static inline Pack invnorm(Pack x) {
    Pack r;
    for(int i=0;i<VEC;++i) r[i]=1./std::sqrt(x[i]);
    return r;
}
#endif

template<bool record,class V> static inline void update(Frame& a,Frame& b,Charge& j,
                                                        double l,int i,int z) {
    std::array<V,d> x,y,u,v,X,Y;
    V c{},e{};
    for(int k=0;k<d;++k) {
        x[k]=load<V>(&a[2*k][i]); y[k]=load<V>(&a[2*k+1][i]);
        u[k]=load<V>(&b[2*k][z]); v[k]=load<V>(&b[2*k+1][z]);
        c+=x[k]*u[k]+y[k]*v[k]; e+=x[k]*v[k]-y[k]*u[k];
    }
    V norm=invnorm(l*l+c*c+e*e);
    for(int k=0;k<d;++k) {
        X[k]=norm*(l*u[k]-e*x[k]-c*y[k]);
        Y[k]=norm*(l*v[k]-e*y[k]+c*x[k]);
        put(&a[2*k][i],X[k]);
        put(&a[2*k+1][i],Y[k]);
        put(&b[2*k][z],norm*(l*x[k]+e*u[k]-c*v[k]));
        put(&b[2*k+1][z],norm*(l*y[k]+e*v[k]+c*u[k]));
    }
    if constexpr(record) {
        int h=0;
        for(int k=0;k<d;++k) {
            add(&j[h++][i],x[k]*x[k]+y[k]*y[k]-X[k]*X[k]-Y[k]*Y[k]);
            for(int m=0;m<k;++m) {
                add(&j[h++][i],std::numbers::sqrt2*(x[k]*x[m]+y[k]*y[m]-X[k]*X[m]-Y[k]*Y[m]));
                add(&j[h++][i],std::numbers::sqrt2*(y[k]*x[m]-x[k]*y[m]-Y[k]*X[m]+X[k]*Y[m]));
            }
        }
    }
}
template<bool record> static void collide(Frame& a,Frame& b,Charge& j,double l,
                                         int n,int first,int other) {
    int i=0;
#ifdef HAVE_PACK
    for(;i+VEC<=n;i+=VEC) update<record,Pack>(a,b,j,l,first+i,other+i);
#endif
    for(;i<n;++i) update<record,double>(a,b,j,l,first+i,other+i);
}

static void period(Frame& a,Frame& b,Charge& j,double l) {
    int n=a.size();
    collide<false>(a,b,j,l,n,0,0);
    collide<true>(b,a,j,l,n-1,0,1);
    collide<true>(b,a,j,l,1,n-1,0);
}
static double cov(const Charge& j,int lag) {
    int n=j.size();
    double total=0;
    for(const auto& p:j.part) {
        double a=0,b=0;
        for (int i=lag;i<n;++i) a+=p[i]*p[i-lag];
        for (int i=0;i<lag;++i) b+=p[i]*p[i+n-lag];
        total+=a+b;
    }
    return total;
}

static void merge(Charge& a,Charge& b) {
    for (int k=0;k<d*d;++k) {
        for (int i=0;i<b.size();++i) {
            a[k][i]+=b[k][i]; b[k][i]=0;
        }
    }
}
double width(double l,int t) {return .5*std::cbrt((d+1)*l*l*t*t);}
int lag(double w,int j) {return int(std::round(w*(j/12.)));}

static Sample simulate(int n,double l,int tmin,int tmax,uint64_t seed) {
    std::mt19937_64 engine(seed);
    Frame a(n),b(n);
    start(a,engine); start(b,engine);
    int levels=std::bit_width((unsigned)(tmax/tmin));
    Sample result(levels,Array(moments ? 2 : lags+1));
    std::vector<Charge> curr(levels,Charge(n));
    for (int block=1;block<=tmax/tmin;++block) {
        for (int step=0;step<tmin;++step) period(a,b,curr[0],l);
        for (int level=0;level<=std::countr_zero((unsigned)block);++level) {
            int t=tmin<<level;
            if constexpr(moments) {
                double norm=1./(double(n)*(tmax/t)*d*(d-1));
                double s2=0,s4=0;
                for (int k=1;k<d;++k) for (int m=0;m<k;++m) for (int r=1;r<=2;++r) {
                    const double* p=curr[level][k*k+2*m+r];
                    for (int i=0;i<n;++i) { double c=p[i]*p[i]; s2+=c; s4+=c*c; }
                }
                result[level][0]+=norm*s2; result[level][1]+=norm*s4;
            } else {
                double w=width(l,t);
                double scale=0.5*d/((d-1)*double(n)*(tmax/t)*w);
                for (int j=0;j<=lags;++j)
                    result[level][j]+=scale*cov(curr[level],lag(w,j));
            }
            if (level+1<levels) merge(curr[level+1],curr[level]);
        }
    }
    if (error(a)>1e-8 || error(b)>1e-8) throw std::runtime_error("spin length drift");
    return result;
}

// Read the samples already present in the output file. A sample counts when
// all its rows are there, in order and complete. Anything else is dropped,
// and the file is rewritten without it.
static std::vector<char> resume(const std::string& path,const std::string& header,
                                const std::string& columns,int samples,uint64_t base,
                                int tmin,int levels) {
    std::vector<char> done(samples,0);
    std::ifstream in(path);
    if (!in) {
        std::ofstream out(path);
        out<<header<<'\n'<<columns<<'\n';
        if (!out.flush()) throw std::runtime_error("cannot write "+path);
        return done;
    }
    std::string line;
    if (!std::getline(in,line) || line!=header)
        throw std::runtime_error(path+" belongs to a different run");
    std::getline(in,line);
    std::string kept,block;
    bool dirty=false;
    int rows=0;
    long long current=-1;
    while (std::getline(in,line)) {
        bool whole=!in.eof();
        std::istringstream fields(line);
        double seed=-1,t=-1,x;
        int count=0;
        if (fields>>seed>>t) for(count=2;fields>>x;) ++count;
        long long index=(long long)seed-(long long)base;
        bool good=whole && count==row_fields && index>=0 && index<samples && !done[index]
                  && t==double(tmin)*double(1<<std::min(rows,30));
        if (good && rows>0 && index!=current) good=false;
        if (!good) {
            dirty=true; block.clear(); rows=0;
            // The row may still be the first one of the next sample.
            good=whole && count==row_fields && index>=0 && index<samples && !done[index] && t==tmin;
            if (!good) continue;
        }
        current=index; block+=line; block+='\n';
        if (++rows==levels) {
            done[index]=1; kept+=block; block.clear(); rows=0;
        }
    }
    if (rows) dirty=true;
    in.close();
    if (dirty) {
        std::string tmp=path+".tmp";
        std::ofstream out(tmp);
        out<<header<<'\n'<<columns<<'\n'<<kept;
        if (!out.flush()) throw std::runtime_error("cannot write "+tmp);
        out.close();
        if (std::rename(tmp.c_str(),path.c_str())) throw std::runtime_error("cannot replace "+path);
    }
    return done;
}

int main(int argc, char**argv) {
    if (argc!=9) throw std::invalid_argument("expected lambda cells tmin tmax samples seed workers output");
    double l=std::stod(argv[1]);
    int n=std::stoi(argv[2]),tmin=std::stoi(argv[3]),tmax=std::stoi(argv[4]);
    int samples=std::stoi(argv[5]),workers=std::stoi(argv[7]);
    uint64_t base=std::stoull(argv[6]);
    std::string path=argv[8];
    if (l==0 || samples<=0 || workers<=0 || tmax<tmin || tmin<=0 ||
            !std::has_single_bit((unsigned)tmax) || !std::has_single_bit((unsigned)tmin))
        throw std::invalid_argument("nonzero lambda, positive counts and dyadic times required");
    if (n<=2*tmax+(moments ? 2 : lag(width(l,tmax),lags)))
        throw std::invalid_argument("periodic causal cones can wrap at this size");
    int levels=std::bit_width((unsigned)(tmax/tmin));
    std::ostringstream h;
    h<<"# lambda="<<std::setprecision(17)<<l<<" d="<<d<<" cells="<<n<<" min="<<tmin<<" max="<<tmax
     <<" samples="<<samples<<" seed="<<base;
    std::vector<char> done=resume(path,h.str(),
                                  moments ? "# seed t width m2 m4" : "# seed t width covariances[0..96]",
                                  samples,base,tmin,levels);
    int finished=int(std::count(done.begin(),done.end(),1)),present=finished;
    std::cerr<<present<<" / "<<samples<<" already in "<<path<<"\n";
    auto start=std::chrono::steady_clock::now();
    std::atomic<int> next{0};
    std::mutex lock;
    std::ofstream out(path,std::ios::app);
    auto body=[&]() {
        for (;;) {
            int i=next++;
            if (i>=samples) break;
            if (done[i]) continue;
            Sample result=simulate(n,l,tmin,tmax,base+i);
            std::ostringstream text;
            int t=tmin;
            for(auto &row:result) {
                text<<base+i<<'\t'<<t<<'\t'<<std::setprecision(17)<<width(l,t)<<std::setprecision(10);
                for(auto z:row) text<<'\t'<<z;
                text<<'\n';
                t*=2;
            }
            std::lock_guard<std::mutex> guard(lock);
            out<<text.str();
            if (!out.flush()) throw std::runtime_error("cannot append to "+path);
            ++finished;
            double elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
            std::cerr<<finished<<" / "<<samples<<" at "<<elapsed<<" s, "
                <<(2.e-9*n*tmax*(finished-present)/elapsed)<<" G updates/s\n";
        }
    };
    std::vector<std::thread> threads;
    for(int i=1;i<workers;++i) threads.emplace_back(body);
    body();
    for (auto& r:threads) r.join();
}
