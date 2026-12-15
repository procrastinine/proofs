// Interval bounds for stationary KPZ and the limiting colour profile.
// Build with c++ -O3 -std=c++17 stationary_kpz.cpp -lgmpxx -lgmp -o stationary_kpz
// No input tables. Integer arithmetic with directed rounding throughout.
#include <algorithm>
#include <array>
#include <iostream>
#include <iterator>
#include <fstream>
#include <string>
#include <stdexcept>
#include <utility>
#include <vector>
#include <gmpxx.h>

namespace {
using Z = mpz_class;
constexpr int high = 1792, low = 768;
constexpr int degree = 144, order = 1040, grid = 512, panels = 8;
constexpr int sub = grid / panels;
static_assert(sub * panels == grid);
static_assert(sizeof(long) >= 8 && order % 2 == 0);

void check(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}
Z down(const Z& a, long b) {
    check(b>0, "denominator");
    Z r;
    mpz_fdiv_q_ui(r.get_mpz_t(),a.get_mpz_t(),b);
    return r;
}
Z up(const Z& a, long b) { return -down(-a,b); }
Z root(const Z& a) {
    check(a>=0,"square root");
    Z r;
    mpz_sqrt(r.get_mpz_t(),a.get_mpz_t());
    return r;
}
template<int B> struct I {
    Z l,h;
    I(long n=0) : l(Z(n)<<B),h(l) {}
    I(Z a,Z b) : l(std::move(a)),h(std::move(b)) {}
    static Z unit() { return Z(1)<<B; }
    static I ball(const Z& v) { return I(-v,v); }
    Z mag() const { return std::max(Z(-l),h); }
    I symmetric() const { return ball(mag()); }
    I operator-() const { return {-h,-l}; }
    I& operator+=(const I& a) { l+=a.l; h+=a.h; return *this; }
    friend I operator+(const I& a,const I& b) { return {a.l+b.l,a.h+b.h}; }
    friend I operator-(const I& a,const I& b) { return {a.l-b.h,a.h-b.l}; }
    friend I operator*(const I& a,long n) {
        return n>=0 ? I(a.l*n,a.h*n) : I(a.h*n,a.l*n);
    }
    friend I operator*(long n,const I& a) { return a*n; }
    friend I operator/(const I& a,long n) { return {down(a.l,n),up(a.h,n)}; }
    friend I operator*(const I& x,const I& y) {
        const Z &a=x.l,&b=x.h,&c=y.l,&d=y.h;
        Z l,h;
        if (a>=0) {
            l=c>=0 ? a*c : b*c; h=d>=0 ? b*d : a*d;
        } else if (b<=0) {
            l=d>=0 ? a*d : b*d; h=c>=0 ? b*c : a*c;
        } else if (c>=0) {
            l=a*d; h=b*d;
        } else if (d<=0) {
            l=b*c; h=a*c;
        } else {
            l=std::min(Z(a*d),Z(b*c)); h=std::max(Z(a*c),Z(b*d));
        }
        return {l>>B,-((-h)>>B)};
    }
    I sqrt() const { return {root(l<<B),root(h<<B)+1}; }
    I inv() const {
        check(l>0,"reciprocal");
        return {(unit()<<B)/h,(unit()<<B)/l+1};
    }
    void report(const char* name,long factor) const {
        std::cout << name << " times " << factor << " in ["
                  << Z((l*factor)>>B) << ", " << Z(-((-h*factor)>>B)) << "]\n";
    }
};
using H=I<high>;
using L=I<low>;
L rounded(const H& v) {
    return {v.l>>(high-low),-((-v.h)>>(high-low))};
}

H arctan_inv(long n) {
    H x=H(1)/n, a=x, p;
    for (int i=0;i<420;++i) {
        p+=a/(2*i+1);
        a=-a/(n*n);
    }
    return p+a.symmetric()/841;
}
H airy_factor(int v) {
    // v=2 or 4 represents six times the order of the Bessel function.
    H p, a(1);
    for (long j=0;j<680;++j) {
        p+=a;
        a=-a*((6*j+3-v)*(6*j+3+v))/((j+1)*12*2048);
    }
    return p+a.symmetric();
}
using State=std::array<H,5>; // q, q', integral of q^2, F_GUE, a(s,0)^2
State initial() {
    H pi=16*arctan_inv(5)-4*arctan_inv(239);
    H c=H(1), t;
    for (long j=1;j<=360;++j) {
        t+=c;
        c=-c/(3*j);
    }
    t+=c.symmetric();
    for (int j=0;j<10;++j) t=t*t;
    H lead=t*(32*pi).sqrt().inv();
    H err=H::ball(Z(1)<<(high-1400));
    H q=lead*airy_factor(2)+err, p=-8*lead*airy_factor(4)+err;
    H tail=(4*t*t).symmetric();
    return {q,p,tail,H(1)+tail,H(1)+(4*t).symmetric()};
}

using Poly=std::vector<H>;
H coeff(const Poly& v,int i) {
    return (i>=0 && i<int(v.size())) ? v[i] : H(0);
}
H convolution(const Poly& a,const Poly& b,int n) {
    H c;
    int l=std::max(0,n-int(b.size())+1),r=std::min(n,int(a.size())-1);
    for (int j=l;j<=r;++j) c+=a[j]*b[n-j];
    return c;
}
Z norm(const Poly& v) {
    Z t;
    for (const H& a:v) t+=a.mag();
    return t;
}
H value(const Poly& v,int i) {
    H z=v.back();
    if (!i) return v.front();
    if (i==sub) {
        for (int j=int(v.size())-2;j>=0;--j) z+=v[j];
    } else {
        for (int j=int(v.size())-2;j>=0;--j) z=v[j]+(z*i)/sub;
    }
    return z;
}

// Taylor interval for the solution at s-r/8 with 0 <= r <= 1.
struct Panel {
    Poly q,p,h,f,a;
    H err;
    Panel(int k, const State& z) :
        q{z[0]},p{z[1]},h{z[2]},f{z[3]},a{z[4]} {
        H s=H(k)/panels;
        Poly q2;
        for (int j=0;j<degree;++j) {
            q2.push_back(convolution(q,q,j));
            long d=(j+1)*panels;
            H nq=-p[j]/d;
            H np=-(s*q[j]-coeff(q,j-1)/panels+2*convolution(q2,q,j))/d;
            H nh=q2.back()/d;
            H nf=-convolution(h,f,j)/d;
            H na=-2*convolution(q,a,j)/d;
            q.push_back(nq); p.push_back(np); h.push_back(nh);
            f.push_back(nf); a.push_back(na);
        }
        // Only the terms of degree >= degree can contribute to the defect.
        // Coefficients below that order agree by the recurrences.
        for (int j=degree;j<=2*degree;++j) q2.push_back(convolution(q,q,j));
        Z residual=p.back().mag();
        for (int j=degree;j<=3*degree;++j) {
            H e=s*coeff(q,j)-coeff(q,j-1)/panels+2*convolution(q2,q,j);
            residual+=e.mag();
            if (j<=2*degree) {
                residual+=q2[j].mag()+convolution(h,f,j).mag()
                           +2*convolution(q,a,j).mag();
            }
        }
        // The norm weights the second coordinate by 1/8. On the
        // validated tube the weighted Lipschitz constant is <= 36/8.
        err=H::ball(up(100*residual,panels));
        Z one=H::unit();
        check(err.mag()<(one>>20),"large Taylor error");
        check(norm(q)+err.mag()<3*one && norm(p)+8*err.mag()<2*one &&
              norm(h)+err.mag()<32*one && norm(f)+err.mag()<2*one &&
              norm(a)+err.mag()<2*one,"Taylor bounds");
    }
    State at(int i) const {
        return {value(q,i)+err,value(p,i)+8*err,value(h,i)+err,
                value(f,i)+err,value(a,i)+err};
    }
};

using Weights=std::array<L,order/2+1>;

// Coefficients in powers of (y/3)^2. At each abscissa add the
// product F(s) G(s,y), or G(s,y) alone, with twice its trapezoid weight.
void contribute(Weights& out, const State& z, int j, int weight, bool colour) {
    L q=rounded(z[0]), p=rounded(z[1]), A=L(j)/grid+2*q*q;
    L P=weight*(colour ? L(1):rounded(z[3]))*rounded(z[4]), R=-2*P;
    L lastR, lastT;
    out[0]+=A*P+p*R;
    for (int n=2;n<=order;n+=2) {
        L T=(3*A*R-27*lastR+12*p*P)/(n-1);
        L newP=(-3*p*T+9*q*R)/n;
        L newR=(3*A*T-27*lastT+36*q*P)/n;
        out[n/2]+=A*newP-9*P+p*newR-3*q*T;
        lastT=std::move(T);
        lastR=std::move(R);
        R=std::move(newR);
        P=std::move(newP);
    }
}

Weights integrate(bool colour) {
    State z=initial();
    Weights out{};
    for (int k=64*panels;k> -10*panels;--k) {
        Panel w(k,z);
        if (k<=36*panels) {
            for (int i=0;i<sub;++i)
                contribute(out,w.at(i),k*sub-i,(k==36*panels && i==0) ? 1:2,colour);
        }
        z=w.at(sub);
    }
    check(z[2].l>10*H::unit() && Z(z[3].h*Z("100000000000000000000000000000000000"))<H::unit(),
          "left endpoint");
    check(z[0].l>2*H::unit() && z[4].h*100000000000L<H::unit(), "left colour endpoint");
    contribute(out,z,-10*grid,1,colour);

    for (L& x:out) x=x/(2*grid);
    // Euler--Maclaurin at the two ends and subtraction of (36-y^2)^2/2.
    out[0]=out[0]-L(1)/(12*grid*grid)-648;
    out[1]+=324;
    out[2]=out[2]-L(81)/2;
    return out;
}
L error() { return L::ball(up(L::unit(),1000000000000L)); }

L half_height(const Weights& w,L y,bool colour=false) {
    L t=y*y/9, g;
    for (int j=order/2;j>=0;--j) g=g*t+w[j];
    return g+(colour ? 10*error() : error());
}

// Integrate against cos(ky) on [0,3]. The discarded Taylor remainder
// and the error in the half height together cost at most 10^-9
// in the Fourier transform. Monotonicity controls the remaining tail.
L wave(const Weights& w, L k=L(5), bool colour=false) {
    L c=1, acc;
    for (int n=0;n<=180;n+=2) {
        L row=-L(3)/(n+2);
        for (int j=0;j<=order/2;++j) row+=w[j]/(n+2*j+1);
        acc+=row*c;
        c=-9*k*k*c/((n+1)*(n+2));
    }
    L tail=(half_height(w,L(3),colour)-3).symmetric();
    return L(1)-3*k*k*acc+(colour ? 1000:100)*error()+2*k*tail;
}

// The polynomial b is expressed in powers of y/3 on [0,3].
// First check the Fourier transform of b'' on a grid, then use
// integration by parts six times to control all larger frequencies.
using Series = std::vector<L>;
Series derivative(const Series& w) {
    Series v;
    for (long j=1;j<long(w.size());++j) v.push_back(j*w[j]/3);
    return v;
}
L at_three(const Series& p) {
    L v;
    for (const L& a:p) v+=a;
    return v;
}
L integral_square(const Series& p) {
    L r;
    for (int i=0;i<int(p.size());++i)
        if (p[i].mag()!=0)
            for (int j=0;j<int(p.size());++j)
                if (p[j].mag()!=0) r+=3*p[i]*p[j]/(i+j+1);
    return r;
}
// For adjacent intervals interpolate B(2y) by its chord. A lower
// bound for B(y) is the smaller of the two extended central chords.
// It suffices to test both outer endpoints of each interval.
void adjacent(const Weights& w, const Weights& w0) {
    constexpr int knots[] = {0,2335,5541,7048,7668,7909,8001,8037,
                             8058,8079,8123,8238,8552,9446,12000};
    const L b=half_height(w,0), u=L(2335)/10000;
    L bound=(half_height(w,2*u)-b)*(2*u).inv();
    const L h=L(1)/10000;
    for (size_t j=2;j<std::size(knots);++j) {
        L a=L(knots[j-1])/10000, z=L(knots[j])/10000;
        L c=(a+z)/2, m=half_height(w,c);
        L left=(m-half_height(w,c-h))*10000;
        L right=(half_height(w,c+h)-m)*10000;
        for (int side=0;side<2;++side) {
            L y=side?z:a, slope=side?left:right;
            L value=(half_height(w,2*y)+b-2*(m+(y-c)*slope))*(2*y).inv();
            bound=L(std::max(value.l,bound.l),std::max(value.h,bound.h));
        }
    }
    bound.report("adjacent stationary upper test",1000000000L);
    check(bound.h*1000000000L<245726596L*L::unit(),"adjacent upper bound");
    L y=L(1611)/2000;
    L point=(half_height(w,2*y)-2*half_height(w,y)+b)*(2*y).inv();
    point.report("adjacent stationary lower test",1000000000L);
    check(point.l*1000000000L>245726154L*L::unit(),"adjacent lower bound");
    y=L(7)/8;
    L s=half_height(w0,y,true), t=half_height(w0,2*y,true);
    L colour=(t-2*s+half_height(w0,0,true))*(2*y).inv();
    colour.report("adjacent colour",1000000000L);
    check(colour.l*10000000L>2472063L*L::unit() &&
          colour.h*10000000L<2472064L*L::unit(),"adjacent colour value");
    check(2*s.h*100<L::unit()*195 && 2*t.h*100<L::unit()*352,
          "adjacent colour heights");
}

void global_lower(const Weights& w) {
    Series p(order+1);
    for (int j=0;j<=order/2;++j) p[2*j]=w[j];
    p=derivative(p);
    L mass=at_three(p);
    // The derivative at the point used for the two-height comparison.
    const L y=L(805276134781629L)/1000000000000000L;
    L slope;
    for (auto it=p.rbegin();it!=p.rend();++it) slope=slope*y/3+*it;
    slope.report("stationary slope polynomial",10000000000L);
    check(slope.l*10000000000L>7329351472L*L::unit() &&
          slope.h*10000000000L<7329351475L*L::unit(), "stationary slope");
    mass.report("truncated mass polynomial",1000000000L);
    check(mass.l*1000000000L>999997764L*L::unit(),"truncated mass");
    p=derivative(p);
    const int last=120;
    std::vector<L> moments(last+1);
    for (int i=0;i<=last;++i)
        for (int j=0;j<int(p.size());j+=2)
            moments[i]+=3*p[j]/(2*i+j+1);
    const int scale=512, limit=16;
    Z min_l=L::unit(),min_h=L::unit();
    int at=0;
    for (int k=0;k<=limit*scale;++k) {
        L arg=-L(9)*k*k/(scale*scale), value=moments[last];
        for (int j=last;j>0;--j)
            value=moments[j-1]+value*arg/((2*j)*(2*j-1));
        if (value.l<min_l) { min_l=value.l; at=k; }
        min_h=std::min(min_h,value.h);
    }
    std::cout<<"Smallest lower bound on the grid at "<<at<<'/'<<scale<<"\n";
    check(at==2449 && min_l*1000000000L>(-1202151)*L::unit() &&
          min_h*1000000000L<(-1202150)*L::unit(),"grid minimum");
    L(min_l,min_h).report("grid minimum",1000000000L);
    L edge, factor=1;
    for (int j=0;j<6;++j) {
        factor=factor/limit;
        L v=at_three(p);
        edge+=factor*v.symmetric();
        p=derivative(p);
    }
    L q=integral_square(p);
    L bound=edge+factor*(3*q).sqrt();
    bound.report("high frequency bound",1000000000L);
    check(bound.h*1000000000L<8402*L::unit(),"high frequencies");
}
} // namespace

void bounds(std::ostream& os, const L& x) {
    // The table records outward-rounded multiples of 10^(-10).
    constexpr long scale=10000000000L;
    os << ',' << Z((x.l*scale)>>low) << ',' << Z(-((-x.h*scale)>>low));
}

// Print the two integer polynomials used in WaveReferenceValues.lean.
// Since 0 <= (y/3)^2 <= 1, the sum of the coefficient errors bounds
// the additional error uniformly on the entire integration interval.
void polynomial(std::ostream& os, const Weights& w, const char* name) {
    const Z scale("1000000000000000000");
    Z err=0;
    os << "def " << name << " : List ℤ := [\n  ";
    int width=2;
    for (int i=0; i<=order/2; ++i) {
        const Z m=i<=64 ? Z(((w[i].l+w[i].h)*scale)>>(low+1)) : Z(0);
        const Z delta=m*L::unit();
        const Z left=delta-w[i].l*scale, right=w[i].h*scale-delta;
        err+=std::max(left,right);
        if (i>64) continue;
        const std::string value=m.get_str();
        if (width+value.size()>94) { os << ",\n  "; width=2; }
        else if (i) { os << ", "; width+=2; }
        os << value;
        width+=int(value.size());
    }
    check(err < 100*L::unit(),"rounding and truncating the reference polynomial");
    os << "]\n";
}

int main(int argc,char** argv) {
    const bool lean=argc==3 && std::string(argv[1])=="--lean";
    check(argc==1 || lean || (argc==3 && std::string(argv[1])=="--table"),
          "usage: stationary_kpz [--table output.csv | --lean coefficients.txt]");
    Weights w0=integrate(true);
    L a0=half_height(w0,L(0),true),y0=7*a0/5;
    check(y0.l>0 && y0.h<3*L::unit(),"colour argument");
    L ratio0=(half_height(w0,y0,true)-y0)*a0.inv();
    a0.report("B0(0)",1000000000000L);
    ratio0.report("colour covariance ratio",1000000000000L);
    check(a0.l*1000000000L>622385469*L::unit() &&
          a0.h*1000000000L<622385470*L::unit(), "colour height at zero");
    check(ratio0.l*1000000000L>157275765*L::unit() &&
          ratio0.h*1000000000L<157275766*L::unit(), "colour covariance ratio");


    L opposite=wave(w0,L(104)/25,true);
    opposite.report("colour transform at 52/25",1000000000L);
    check(opposite.l*1000000L>(-3654)*L::unit() &&
          opposite.h*1000000L<(-3641)*L::unit(),"colour dip");

    Weights w=integrate(false);
    global_lower(w);
    adjacent(w,w0);
    L a=half_height(w,L(0)), endpoint=half_height(w,L(3));
    L y=7*a/5;
    check(y.l>0 && y.h<3*L::unit(), "height argument");
    L ratio=(half_height(w,y)-y)*a.inv();
    check(4*a.h<3*L::unit(),"outer argument");
    L outer=(half_height(w,4*a)-4*a)*a.inv();
    L dip=wave(w);

    a.report("g(0)/2",1000000000000L);
    endpoint.report("g(3)/2",1000000000000L);
    ratio.report("covariance ratio",1000000000000L);
    outer.report("covariance at four widths",1000000000000L);
    dip.report("Fourier transform at 5",1000000000L);
    check(a.l*10000000000L>5751972391L*L::unit() &&
          a.h*10000000000L<5751972392L*L::unit(), "height at zero");
    check(ratio.l*1000000000L>159887609*L::unit() &&
          ratio.h*1000000000L<159887610*L::unit(), "covariance ratio");
    check(outer.h*1000000L<144*L::unit(), "covariance at four widths");
    check(dip.l*1000000L>(-1069)*L::unit() &&
          dip.h*1000000L<(-1063)*L::unit(), "Fourier dip");
    if (lean) {
        std::ofstream os(argv[2]);
        polynomial(os,w0,"colour");
        os << "\n";
        polynomial(os,w,"kpz");
        check(bool(os),"coefficient output");
    } else if (argc==3) {
        std::ofstream os(argv[2]);
        os << "u_times_20,kpz_lower,kpz_upper,colour_lower,colour_upper\n";
        for (int j=0;j<=90;++j) {
            const L u=L(j)/20;
            check((a*u).h<=3*L::unit() && (a0*u).h<=3*L::unit(),"plot range");
            os << j;
            bounds(os,half_height(w,a*u)*a.inv()-u);
            bounds(os,half_height(w0,a0*u,true)*a0.inv()-u);
            os << '\n';
        }
        check(bool(os),"table output");
    }
}

