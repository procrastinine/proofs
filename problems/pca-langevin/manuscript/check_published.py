"""Floating-point spot checks for an earlier version of the arguments of the manuscript's part:tq.  Plain Python 3, no packages.
  python3 check_published.py            # inequality spot checks + constants of the examples
  python3 check_published.py runaway    # noise-free single oscillator: energy runaway
No proof uses this script; it guards against algebra slips and evaluates the explicit constants."""
import math, random, sys

V = lambda q: (q*q-1)**2
dV = lambda q: 4*q*(q*q-1)
PSI = 4096.0
RB = math.sqrt(7)/8

def lam(g): return min(g/2, 21/(8*g))
def alpha(g): return 7*lam(g)/34
def Cfun(N, F, g, lP):
    return (lP*(4+lP*g)**2/8 + 216*N**4/lP**3 + 0.75*(4*N+lP*F)**(4/3)*(2*lP)**(-1/3)
            + 2*F*F/g + 2*lP*lP*N*N/g)

def spot_checks(rng, n=200000):
    worst = {}
    def rec(name, slack):
        worst[name] = min(worst.get(name, 1e9), slack)
    for _ in range(n):
        g = math.exp(rng.uniform(math.log(0.02), math.log(50)))
        # (L2) strip Lyapunov function
        l = lam(g); a = alpha(g)
        x = rng.uniform(-0.25, 0.25); q = 1+x; u = rng.uniform(-3, 3)*rng.random()
        N = rng.random()*0.3; F = rng.random()*0.3
        eta = rng.uniform(-N, N); f = rng.uniform(-F, F)
        L = u*u/2 + V(q) + l*u*x
        rec("L lower", L - (u*u/4 + 1.75*x*x)); rec("L upper", 0.75*u*u + 51/8*x*x - L)
        E = u*u/2 + V(q); rec("L>=E/2", L - E/2); rec("L<=3E/2", 1.5*E - L)
        Ld = u*(-dV(q)-g*u+f) + dV(q)*(u+eta) + l*((-dV(q)-g*u+f)*x + u*(u+eta))
        rec("Ldot", -2*a*L + (3*F+11*N)*math.sqrt(max(L, 0)) - Ld)
        # (L3) global Lyapunov function
        lP = min(g, 1)/8*rng.uniform(0.2, 1)
        q = rng.uniform(-1, 1)*10**rng.uniform(-1, 1.5); u = rng.uniform(-1, 1)*10**rng.uniform(-1, 3)
        N = 10**rng.uniform(-4, 2); F = 10**rng.uniform(-4, 2)
        eta = rng.uniform(-N, N); f = rng.uniform(-F, F)
        G = u*u/2 + V(q) + lP*u*q
        rec("G lower", G - (u*u/4 + q**4/2 - 1.0314)); rec("G upper", 0.75*u*u + q**4 + 1 - G)
        Gd = u*(-dV(q)-g*u+f) + dV(q)*(u+eta) + lP*((-dV(q)-g*u+f)*q + u*(u+eta))
        rec("Gdot (relative)", (-lP*(G-1) + Cfun(N, F, g, lP) - Gd)/(1+abs(G)))
        z = rng.uniform(-1, 1)*10**rng.uniform(-3, 1)
        G2 = (u+z)**2/2 + V(q) + lP*(u+z)*q
        rec("G jump (relative)", (1.1*G + 0.105 + 11*z*z - G2)/(1+abs(G)))
        rec("p bound", lP*abs(q) + math.sqrt(lP*lP*q*q + 2*G) - abs(u) if lP*lP*q*q+2*G >= 0 else 1)
        # kernels of the move stage, gamma_2 >= 2 sqrt(kappa)
        kap = 10**rng.uniform(-6, -0.61)
        g2 = 2*math.sqrt(kap)*(1 + 10**rng.uniform(-3, 2))
        D = math.sqrt(g2*g2-4*kap); lm = 2*kap/(g2+D); lp = (g2+D)/2
        t = 10**rng.uniform(-2, 1.5)/lm
        b = (math.exp(-lm*t)-math.exp(-lp*t))/(lp-lm)
        bp = (lp*math.exp(-lp*t)-lm*math.exp(-lm*t))/(lp-lm)
        aa = bp + g2*b
        th = (1+lm*t)*math.exp(-lm*t)
        rec("a<=theta", th-aa); rec("a>=0", aa); rec("b<=theta/lm", th/lm-b); rec("|b'|<=theta", th-abs(bp))
        rec("b<=1/g2", 1/g2-b); rec("kappa b<=lp theta", lp*th-kap*b)
        # target
        X = rng.uniform(1, 1.5); r = rng.uniform(0, 0.05)
        bb = 1+rng.uniform(-r, r); cc = 1+rng.uniform(-r, r); a3 = rng.uniform(-X, X)
        M = (a3+bb+cc-a3*bb*cc)/2
        rec("target", r*(1+X*(1+r/2)) - abs(M-1))
    return worst

def majority_extremes():
    # max |M| and max |d_1 M| over the cube [-X,X]^3 are attained at vertices (multilinear)
    out = []
    for X in (1.0, 1.125, 1.5):
        vs = [(a, b, c) for a in (-X, X) for b in (-X, X) for c in (-X, X)]
        out.append((X, max(abs((a+b+c-a*b*c)/2) for a, b, c in vs), (X+X**3)/2,
                    max(abs((1-b*c)/2) for a, b, c in vs), (1+X*X)/2))
    return out

def constants(kappa, g1, g2, g3, L=1.0, X=9/8, gbar=None, lc=2, show=True):
    Mb = (X+X**3)/2; Db = (1+X*X)/2
    a1 = alpha(g1); a3 = alpha(g3)
    rs = 1/(20*L*(1+41*X/40)); RH = math.sqrt(7)/2*rs; eG = 2*RH*RH/3
    N0 = min(a1*RH/22, kappa/(80*g2), a3*math.sqrt(eG)/44)
    gs = min(kappa/40, a3*math.sqrt(eG)/12)
    if gbar is None: gbar = gs
    lP = min(g1, g3, 1)/8
    C3 = Cfun(N0, gbar, g3, lP)
    Gs = 20/19*(1.205 + 11*N0*N0 + 1.155*C3/lP)
    qb = lambda G: (2*(G+1.04))**0.25
    pb = lambda G: lP*qb(G) + math.sqrt(lP*lP*qb(G)**2 + 2*G)
    Qs = qb(Gs) + pb(Gs)/g2 + Mb + 3/80
    lhs = 3*kappa*Db*L*(Qs+Mb) + gbar; rhs = a1*RH/2
    D = math.sqrt(max(g2*g2-4*kappa, 0.0)); lm = 2*kappa/(g2+D); lp = (g2+D)/2
    Gc = Gs*PSI**(lc-1)
    Sc = 1 + qb(Gc) + pb(Gc)/lm
    vs = min(1/80, 1/(10*lp))
    lo, hi = 0.0, 1e12
    th = lambda t: (1+lm*t)*math.exp(-lm*t) if lm*t < 700 else 0.0
    for _ in range(300):
        mid = (lo+hi)/2
        if th(mid) <= vs/Sc: hi = mid
        else: lo = mid
    tauM = hi
    BX = 0.75*(Mb/2+1/8)**2 + (Mb+1/20)**4
    Qsh = qb(Gs*PSI) + pb(Gs*PSI)/g2 + Mb + 3/80
    Fsh = 3*kappa*Db*L*(Qsh+Mb) + gbar
    C1 = Cfun(N0, Fsh, g1, lP)
    tauR_D2 = math.log(4*RB/math.sqrt(eG))/a3
    tauR_D3 = max(0.0, math.log(20*max(C1, lP*BX)/C3)/lP)
    tot_D4 = math.log(22*PSI)/lP
    cN = N0*N0/(2*math.e**2)
    if show:
        print("  kappa=%.3e  gammas=(%.4g, %.4g, %.4g)  L=%.3f X=%.3f  gbar=%.3e  l_c=%d" % (kappa, g1, g2, g3, L, X, gbar, lc))
        print("  alpha_1=%.4f alpha_3=%.4f r_*=%.5f R_H=%.5f e_G=%.3e N_0=%.3e gbar_*=%.3e" % (a1, a3, rs, RH, eG, N0, gs))
        print("  lambda_P=%.4f C_3=%.4f Gamma_*=%.3f q_*=%.3f p_*=%.3f Q_*=%.3f" % (lP, C3, Gs, qb(Gs), pb(Gs), Qs))
        print("  (C0): %.4e <= %.4e : %s" % (lhs, rhs, lhs <= rhs))
        print("  (D1) tau_M >= %.4g ; (D2) tau_R >= %.4g ; (D3) tau_R >= %.4g ; (D4) tau_M+tau_R >= %.4g" % (tauM, tauR_D2, tauR_D3, tot_D4))
        print("  c_N=%.3e ; eps_N <= 896 exp(-%.3e/T) ; p_cat <= exp(-%.3e/T)" % (cN, cN/56, cN*64**(lc-1)/2))
    return lhs <= rhs

def c0(g1, g2f, g3, **kw):
    lo, hi = 1e-18, 0.25
    for _ in range(200):
        mid = math.sqrt(lo*hi)
        g2 = g2f(mid)
        if g2*g2 >= 4*mid*(1-1e-12) and constants(mid, g1, g2, g3, gbar=0.0, show=False, **kw): lo = mid
        else: hi = mid
    return lo

def runaway(tau=0.3, energies=(3e3, 1e4, 1e5, 1e6)):
    kap = 0.25; gM = 1.0; gR = 4*math.sqrt(2)
    def rk(f, x, dt):
        k1 = f(x); k2 = f([x[i]+0.5*dt*k1[i] for i in (0, 1)]); k3 = f([x[i]+0.5*dt*k2[i] for i in (0, 1)])
        k4 = f([x[i]+dt*k3[i] for i in (0, 1)])
        return [x[i]+dt*(k1[i]+2*k2[i]+2*k3[i]+k4[i])/6 for i in (0, 1)]
    pin = lambda g: (lambda x: [x[1], -dV(x[0])-g*x[1]])
    harm = lambda x: [x[1], -kap*(x[0]-1.0)-gM*x[1]]
    def flow(f, x, T):
        t = 0.0
        while t < T:
            w = math.sqrt(12*x[0]**2+5+abs(x[1]))
            dt = min(0.05/w, T-t); x = rk(f, x, dt); t += dt
        return x
    E = lambda x: 0.5*x[1]**2+V(x[0])
    for E0 in energies:
        x = [1.0, math.sqrt(2*E0)]; hist = []
        for n in range(8):
            x = flow(harm, x, tau); x = flow(pin(gR), x, tau); x = flow(pin(gM), x, tau); x = flow(pin(gR), x, tau)
            hist.append(E(x))
            if E(x) > 1e13: break
        print("  E0=%.1e -> energy after each period: %s" % (E0, " ".join("%.2e" % e for e in hist)))


# ---------- capped pin: V_c = V on [-Qc,Qc], force between two linear bounds beyond ----------
def capped_params(Qc, km, kp, g1, g3):
    k = min(km, 4*(Qc*Qc-1)); K = max(4.0, 4*(Qc*Qc-1), kp); ck = k/2 + k*k/16
    lc = min(min(g1, g3)/8, k/(4*max(g1, g3))); mu = 16/17*lc*k/K
    return k, K, ck, lc, mu
def Ccap(N, F, g, k, K, lc):
    return lc*(4+k)**2/16 + 2*K*K*N*N/(lc*k) + 2*F*F*(1/g + lc/k) + 2*lc*lc*N*N/g

def spot_checks_capped(rng, n=100000):
    worst = {}
    def rec(name, slack): worst[name] = min(worst.get(name, 1e9), slack)
    for _ in range(n):
        Qc = rng.uniform(1.25, 4); km = 10**rng.uniform(-1, 2); kp = km*10**rng.uniform(0, 1)
        kc = math.exp(rng.uniform(math.log(km), math.log(kp)))      # V_c' = sgn(q)(V'(Qc)+kc(|q|-Qc)) beyond Qc
        g = math.exp(rng.uniform(math.log(0.02), math.log(50)))
        k, K, ck, lc, mu = capped_params(Qc, km, kp, g, g)
        lc *= rng.uniform(0.2, 1); mu = 16/17*lc*k/K
        q = rng.uniform(-1, 1)*10**rng.uniform(-1, 2); u = rng.uniform(-1, 1)*10**rng.uniform(-1, 3)
        aq = abs(q)
        if aq <= Qc: Vc = V(q); dVc = dV(q)
        else:
            Vc = V(Qc) + dV(Qc)*(aq-Qc) + kc/2*(aq-Qc)**2; dVc = math.copysign(dV(Qc)+kc*(aq-Qc), q)
        N = 10**rng.uniform(-4, 2); F = 10**rng.uniform(-4, 2)
        eta = rng.uniform(-N, N); f = rng.uniform(-F, F)
        G = u*u/2 + Vc + lc*u*q
        sc = 1+abs(G)
        rec("cap: qV' >= k q^2 - (4+k)^2/16", (q*dVc - k*q*q + (4+k)**2/16)/sc)
        rec("cap: |V'| <= K|q|", (K*aq - abs(dVc))/sc)
        rec("cap: V <= 1+K q^2/2", (1 + K*q*q/2 - Vc)/sc); rec("cap: V >= k q^2/2 - c_k", (Vc - k*q*q/2 + ck)/sc)
        rec("cap: G lower", (G - (u*u/4 + k*q*q/4 - ck))/sc); rec("cap: G upper", (0.75*u*u + 17*K/32*q*q + 1 - G)/sc)
        Gd = u*(-dVc-g*u+f) + dVc*(u+eta) + lc*((-dVc-g*u+f)*q + u*(u+eta))
        rec("cap: Gdot", (-mu*(G-1) + Ccap(N, F, g, k, K, lc) - Gd)/sc)
        z = rng.uniform(-1, 1)*10**rng.uniform(-3, 1)
        G2 = (u+z)**2/2 + Vc + lc*(u+z)*q
        rec("cap: G jump", (1.1*G + 0.1*ck + 11*z*z - G2)/sc)
        rec("cap: p bound", lc*aq + math.sqrt(max(lc*lc*q*q + 2*G, 0)) - abs(u))
        rec("cap: q bound", 2*math.sqrt(max(G+ck, 0)/k) - aq)
        rec("cap: G <= 25E/16 + c_k/16", (25/16*(u*u/2+Vc) + ck/16 - G)/sc)
    return worst

def constants_capped(kappa, g1, g2, g3, Qc, km, kp, L=1.0, X=9/8, gbar=None, show=True):
    Mb = (X+X**3)/2; Db = (1+X*X)/2
    a1 = alpha(g1); a3 = alpha(g3)
    rs = 1/(20*L*(1+41*X/40)); RH = math.sqrt(7)/2*rs; eG = 2*RH*RH/3
    N0 = min(a1*RH/22, kappa/(80*g2), a3*math.sqrt(eG)/44)
    gs = min(kappa/40, a3*math.sqrt(eG)/12)
    if gbar is None: gbar = gs
    k, K, ck, lc, mu = capped_params(Qc, km, kp, g1, g3)
    C3 = Ccap(N0, gbar, g3, k, K, lc)
    Gs = 20/19*(1.1 + 0.1*ck + 11*N0*N0 + 1.155*C3/mu)
    qb = lambda G: 2*math.sqrt((G+ck)/k)
    pb = lambda G: lc*qb(G) + math.sqrt(lc*lc*qb(G)**2 + 2*G)
    Qs = qb(Gs) + pb(Gs)/g2 + Mb + 3/80
    lhs = 3*kappa*Db*L*(Qs+Mb) + gbar; rhs = a1*RH/2
    D = math.sqrt(max(g2*g2-4*kappa, 0.0)); lm = 2*kappa/(g2+D); lp = (g2+D)/2
    vs = min(1/80, 1/(10*lp))
    Xs = qb(64*Gs) + pb(64*Gs)/lm
    th = lambda t: (1+lm*t)*math.exp(-lm*t) if lm*t < 700 else 0.0
    def solve(target):
        lo, hi = 0.0, 1e13
        for _ in range(300):
            mid = (lo+hi)/2
            if th(mid) <= target: hi = mid
            else: lo = mid
        return hi
    tauM1 = solve(vs/(1 + qb(Gs) + pb(Gs)/lm))
    tauM5 = solve(math.sqrt(Gs/(22*Xs*Xs*(1.5*lp*lp + 17*K/16))))
    Bc = 1.5*(Mb/2+1/40)**2 + 17*K/16*(Mb+3/80)**2
    Qsh = qb(64*Gs) + pb(64*Gs)/g2 + Mb + 3/80
    Fsh = 3*kappa*Db*L*(Qsh+Mb) + gbar
    C1 = Ccap(N0, Fsh, g1, k, K, lc)
    tauR2 = math.log(4*RB/math.sqrt(eG))/a3
    tauR3 = max(0.0, math.log(20*max(C1, mu*Bc)/C3)/mu)
    tot4 = math.log(22*64)/mu
    cN = N0*N0/(2*math.e**2)
    assert 25/8 + ck/16 <= Gs and C3/mu >= 17/4      # initial condition E_c <= 2 gives G_c <= Gamma_*^c
    if show:
        print("  capped pin: Q_c=%.4g k_-=%.4g k_+=%.4g -> k=%.4g K=%.4g c_k=%.4g lambda_c=%.4g mu=%.4g" % (Qc, km, kp, k, K, ck, lc, mu))
        print("  kappa=%.3e gammas=(%.4g, %.4g, %.4g) L=%.3f X=%.3f gbar=%.3e N_0=%.3e c_N=%.3e" % (kappa, g1, g2, g3, L, X, gbar, N0, cN))
        print("  Gamma_*^c=%.3f q_*^c=%.3f p_*^c=%.3f Q_*^c=%.4g ; (C0c): %.4e <= %.4e : %s" % (Gs, qb(Gs), pb(Gs), Qs, lhs, rhs, lhs <= rhs))
        print("  (D1c) tau_M >= %.4g ; (D5c) tau_M >= %.4g ; (D2) tau_R >= %.4g ; (D3c) tau_R >= %.4g ; (D4c) tau_M+tau_R >= %.4g" % (tauM1, tauM5, tauR2, tauR3, tot4))
    return lhs <= rhs

def c0_capped(g1, g2f, g3, Qc, km, kp, **kw):
    lo, hi = 1e-18, 0.25
    for _ in range(200):
        mid = math.sqrt(lo*hi); g2 = g2f(mid)
        if g2*g2 >= 4*mid*(1-1e-12) and constants_capped(mid, g1, g2, g3, Qc, km, kp, gbar=0.0, show=False, **kw): lo = mid
        else: hi = mid
    return lo

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "runaway":
        print("noise-free single oscillator, v_pin=1, kappa=1/4, gamma=(1,1,4sqrt2), tau_M=tau_R=0.3, target +1:")
        runaway(); sys.exit()
    w = spot_checks(random.Random(1))
    print("spot checks (minimum slack over samples; all must be >= -1e-9):")
    for k, v in w.items(): print("  %-22s %.3e %s" % (k, v, "" if v >= -1e-9 else "  <-- FAIL"))
    print("extremes of M and d_1 M on the cube:", majority_extremes())
    s2 = 4*math.sqrt(2)
    for name, g1, g2f, g3 in [("one friction 4 sqrt2 for all", s2, lambda k: s2, s2),
                              ("one friction 1 for all", 1.0, lambda k: 1.0, 1.0),
                              ("memory and relax 4 sqrt2, active critical 2 sqrt(kappa)", s2, lambda k: 2*math.sqrt(k), s2)]:
        for (L, X) in [(1.0, 9/8), (math.pi/2, 1.0)]:
            k = c0(g1, g2f, g3, L=L, X=X)
            print("== %s ; chi with L=%.3f, X=%.3f : largest kappa with (C0) at gbar=0: %.3e" % (name, L, X, k))
            constants(k/2, g1, g2f(k/2), g3, L=L, X=X, lc=3)
    w = spot_checks_capped(random.Random(2))
    print("spot checks for the capped pin (minimum slack, relative; all must be >= -1e-9):")
    for k, v in w.items(): print("  %-34s %.3e %s" % (k, v, "" if v >= -1e-9 else "  <-- FAIL"))
    for name, g1, g2f, g3 in [("memory and relax 4 sqrt2, active critical 2 sqrt(kappa)", s2, lambda k: 2*math.sqrt(k), s2),
                              ("one friction 4 sqrt2 for all", s2, lambda k: s2, s2)]:
        for Qc in (1.5, 2.0, 4.0):
            kc = 4*(Qc*Qc-1)           # tangent parabola: force -kc q beyond Q_c
            k = c0_capped(g1, g2f, g3, Qc, kc, kc)
            print("== capped, %s ; tangent parabola beyond Q_c=%.2f : largest kappa with (C0c) at gbar=0: %.3e" % (name, Qc, k))
            constants_capped(k/2, g1, g2f(k/2), g3, Qc, kc, kc)
