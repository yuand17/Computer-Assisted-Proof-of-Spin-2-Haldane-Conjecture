//! Self-contained recheck of the scalar implication for spin 2.
//! Input assumptions: the four bounds in PLAIN (1), and the two spectral
//! ordering lemmas. This program does not establish matrix bounds.
//! Compile with rustc -O -C overflow-checks=yes check_rate.rs
//! No floating point. Only nonnegative intervals are needed.
use std::ops::{Add, Div, Mul, Sub};
type U = u128;
const S: U = 10_000_000_000_000_000;
const CAP: U = 6200;
#[derive(Copy, Clone, Debug)]
struct B(U, U);
fn unit(x: U) -> B {
    B(x, x)
}
fn n(x: U) -> B {
    unit(x * S)
}
fn r(a: U, b: U) -> B {
    B(a * S / b, (a * S).div_ceil(b))
}
impl Add for B {
    type Output = B;
    fn add(self, b: B) -> B {
        B(self.0 + b.0, self.1 + b.1)
    }
}
impl Sub for B {
    type Output = B;
    fn sub(self, b: B) -> B {
        assert!(self.0 >= b.1);
        B(self.0 - b.1, self.1 - b.0)
    }
}
impl Mul for B {
    type Output = B;
    fn mul(self, b: B) -> B {
        B(self.0 * b.0 / S, (self.1 * b.1).div_ceil(S))
    }
}
impl Div for B {
    type Output = B;
    fn div(self, b: B) -> B {
        assert!(b.0 > 0);
        B(self.0 * S / b.1, (self.1 * S).div_ceil(b.0))
    }
}
impl B {
    fn lo(self) -> B {
        unit(self.0)
    }
    fn hi(self) -> B {
        unit(self.1)
    }
    fn sq(self) -> B {
        self * self
    }
    fn sqrt(self) -> B {
        B((self.0 * S).isqrt(), (self.1 * S).isqrt() + 1)
    }
    // Positive exponent a/b. Use its binary expansion, enclosing the
    // remaining product between 1 and the last square root.
    fn pow(self, a: U, b: U) -> B {
        assert!(self.0 > 0 && b > 0 && a <= 3 * b);
        let mut acc = n(1);
        for _ in 0..a / b {
            acc = acc * self;
        }
        let mut x = self;
        let mut rem = a % b;
        for _ in 0..58 {
            if rem == 0 {
                return acc;
            }
            x = x.sqrt();
            rem *= 2;
            if rem >= b {
                rem -= b;
                acc = acc * x;
            }
        }
        acc * B(S.min(x.0), S.max(x.1))
    }
}
// With argument in [0,1], the tail after order 23 is below term 23.
fn exp(x: B) -> B {
    if x.1 > S {
        return exp(x / n(2)).sq();
    }
    let (mut sum, mut term) = (n(1), n(1));
    for k in 1..=23 {
        term = term * x / n(k);
        sum = sum + term;
    }
    B(sum.0, sum.1 + term.1)
}
fn decay(x: B) -> B {
    if x.1 > S {
        decay(x / n(2)).sq()
    } else {
        n(1) / exp(x)
    }
}
fn purity(q: B) -> B {
    (n(1) + q.sq() / n(3)) / (n(1) + q).sq()
}

// Given purity >= p, the upper envelope at inverse head 1+q is
// (1+q*g)/(1+q)^2. Use min(q/3, cap). For q<=3 the multiplicity
// branch requires p>1/4, which is tested whenever that branch is used.
fn invert(p: B, cap: B) -> (B, B) {
    assert!(p.0 > 0 && p.0 < S && cap.1 <= S);
    let pair = |i: U| {
        let q = unit(i);
        let g = if p.0 > S / 4 && i <= 3 * cap.1 {
            q / n(3)
        } else {
            cap.hi()
        };
        (q, g)
    };
    let valid = |i: U| {
        let (q, g) = pair(i);
        (n(1) + q * g).1 <= (p.lo() * (n(1) + q).sq()).0
    };
    let (mut l, mut u) = (0, 10 * S);
    assert!(valid(u));
    while u - l > 1 {
        let mid = (u + l) / 2;
        if valid(mid) {
            u = mid
        } else {
            l = mid
        }
    }
    assert!(valid(u));
    pair(u)
}
// Return lower bounds on the purity of the powered list and the
// j-th power sum of the normalized squared list, j=a/b.
fn step(p: B, cap: B, a: U, b: U) -> (B, B) {
    assert!(b < a && a <= 2 * b);
    let (q, g) = invert(p, cap);
    let num = n(1) + q * g.pow(2 * a - b, b);
    let proj = num / (n(1) + q * g.pow(a - b, b)).sq();
    let cross = num / (n(1) + q * g).pow(a, b);
    (proj.lo(), cross.lo())
}

fn cover(n0: U, time: U, first: U, p0: B, s0: B) {
    assert!(n0 < first && first <= 2 * n0 && first % 2 == 0 && first < CAP);
    let (mut s, c) = step(s0, n(1), first, n0);
    let mut p = (p0.pow(first, n0) * c).lo();
    let z = r(time, first);
    let goal = purity(r(1, 1000)).1;
    let mut w = first;
    let mut narrowest = 10 * S;
    let mut count = 0;
    loop {
        let t = z * n(w);
        if w >= 2000 && s.0.min(p.0) >= goal {
            assert!(t.1 < 7 * CAP * S);
            println!("start={n0} terminal w={w} steps={count} T<{} min crossing slack >= {narrowest}/{S}", t.1/S+1);
            return;
        }
        assert!(count < 650);
        let v = 2 * ((101 * w + 100) / 200);
        let (_, cs) = step(s, n(1), v, w);
        let (_, cp) = step(p, decay(z), v, w);
        let x = (p.pow(v, w) * cs).lo();
        let y = (s.pow(v, w) * cp).lo();
        // Uniform in every even length [2w,2v] at the old time t.
        if v >= CAP {
            let crit = purity(n(3) * decay(t / n(CAP)));
            assert!(x.0 > crit.1);
            narrowest = narrowest.min(x.0 - crit.1);
        }
        p = step(x, decay(t / n(v)), v, w).0;
        s = step(y, n(1), v, w).0;
        w = v;
        count += 1;
    }
}

fn main() {
    // Warm trace bound, a224 and a312 from the finite certificates.
    let x = r(132, 100000);
    let init =
        exp(n(448) * x) * (n(1) + (r(673, 10) * decay(n(8) * x) - n(1)) * decay(r(440, 112)));
    let f = init.pow(312, 224) * decay(n(448) * r(261, 1000000));
    assert!(f.1 < (n(1) + n(96) * decay(r(896, 312))).0);
    // Phi(.001)>7 for the analytic tail.
    let q = r(1, 1000);
    assert!((q * exp(r(8001, 1000) + q.pow(3, 4) / n(2))).1 < n(3).0);
    let mut size = 312;
    let mut deficit = 261;
    let mut coeff = n(96);
    let mut since = 448;
    // decreasing coefficient budgets; d in millionths, p and s in thousandths
    for (d, tau, time, first, v, pl, sl) in [
        (392, 966, 1210, 452, 2411, 445, 387),
        (210, 1528, 2184, 838, 1065, 572, 399),
        (100, 2596, 4114, 1632, 612, 664, 438),
    ] {
        assert!(since <= tau && tau <= time && d <= 2 * deficit);
        let drop = r(d, 1000000);
        let m = exp(n(tau) * drop) * (n(1) + coeff * decay(r(2 * tau, size))).sq() - n(1);
        let vnew = r(v, 100);
        assert!((m * exp(r(tau, size))).1 < vnew.0);
        let p = n(1) / (n(1) + m * decay(r(time - tau, size))).sq();
        let s = decay(n(2 * time) * drop) / (n(1) + coeff * decay(r(4 * time, size))).sq();
        assert!(p.0 > r(pl, 1000).1 && s.0 > r(sl, 1000).1);
        cover(size, time, first, r(pl, 1000), r(sl, 1000));
        size *= 2;
        deficit = 2 * deficit - d;
        coeff = vnew;
        since = tau;
    }
    assert_eq!((size, deficit), (2496, 0)); // a2496 >= 0 rules out continuation
    println!("PASS scalar implication for all even rings, conditional on the four physical inputs and analytic lemmas.");
}
