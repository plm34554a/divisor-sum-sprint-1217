import os
import sys
from math import gcd, isqrt

# Primes up to 100 and their product.  One gcd against the primorial
# strips every small prime factor at once (the gcd itself is C code),
# which disposes of smooth numbers and small factors before the
# more expensive primality test / Pollard rho stages.
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
         53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
PRIMORIAL = 1
for _p in SMALL:
    PRIMORIAL *= _p


def is_prime(n):
    """Deterministic Miller-Rabin for n < 2**64.

    The caller has already removed prime factors <= 100, so n is
    coprime to them.  Small n use cheaper known base sets; the
    seven-base set is exact for every n below 2**64, which covers
    strong pseudoprimes to any set of small prime bases.
    """
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    if n < 4759123141:
        bases = (2, 7, 61)
    elif n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    for a in bases:
        if a >= n:
            a %= n
            if a == 0:
                continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard(n):
    """Return a proper factor of composite n (Brent's rho).

    Differences are accumulated into one product and a single gcd
    is taken per batch of 64 steps.  The inner loops are unrolled
    eightfold to cut interpreter loop overhead, which dominates
    the cost of the 62-bit modular multiplications.  The polynomial
    constant is derived from n, so the classic x*x+1 failure cases
    are not hit systematically; if a run still collapses to the
    trivial factor, the next constant is tried.
    """
    c = ((n >> 16) ^ n) % 100000 + 1
    while True:
        y = 2
        r = 1
        q = 1
        g = 1
        x = y
        ys = y
        while g == 1:
            x = y
            i = r
            while i >= 8:
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                i -= 8
            while i:
                y = (y * y + c) % n
                i -= 1
            k = 0
            while k < r and g == 1:
                ys = y
                batch = r - k
                if batch > 64:
                    batch = 64
                k += batch
                while batch >= 8:
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    batch -= 8
                while batch:
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                    batch -= 1
                g = gcd(q, n)
            r <<= 1
            if r > 1 << 22:
                break
        if g == n:
            # Backtrack through the last batch one step at a time
            # to isolate a single prime factor.
            while True:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
                if g > 1:
                    break
        if 1 < g < n:
            return g
        c += 1


def factor_into(n, fac, mult, stripped=False):
    """Add the prime factorisation of n to fac, exponents x mult.

    Recursive calls pass stripped=True: a square root or a Pollard
    factor of an already-stripped number cannot regain a prime
    factor <= 100, so the primorial gcd is skipped for them.
    """
    if n == 1:
        return
    # Strip prime factors <= 100 via one primorial gcd.  g holds
    # each such prime once; whatever remains of g after the small
    # primes are divided out is itself prime.
    g = 1 if stripped else gcd(n, PRIMORIAL % n)
    if g > 1:
        for p in SMALL:
            if p * p > g:
                break
            if g % p == 0:
                e = 0
                while n % p == 0:
                    n //= p
                    e += 1
                fac[p] = fac.get(p, 0) + e * mult
                g //= p
                if g == 1:
                    break
        if g > 1:
            e = 0
            while n % g == 0:
                n //= g
                e += 1
            fac[g] = fac.get(g, 0) + e * mult
        if n == 1:
            return
    # No prime factor <= 100 remains, so a remainder up to 100**2
    # must be prime.
    if n <= 10000:
        fac[n] = fac.get(n, 0) + mult
        return
    # Perfect squares (squares of large primes are common in the
    # tests) are split by one isqrt instead of a long rho search
    # for the repeated factor.
    r = isqrt(n)
    if r * r == n:
        factor_into(r, fac, mult * 2, True)
        return
    if is_prime(n):
        fac[n] = fac.get(n, 0) + mult
        return
    d = pollard(n)
    factor_into(d, fac, mult, True)
    factor_into(n // d, fac, mult, True)


def sigma(n):
    fac = {}
    factor_into(n, fac, 1)
    total = 1
    for p, e in fac.items():
        total *= (pow(p, e + 1) - 1) // (p - 1)
    return total


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    try:
        names = os.listdir(in_dir)
    except OSError:
        names = []
    name = None
    for cand in names:
        if cand.endswith(".in"):
            name = cand
            break
    if name is not None:
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read()
    elif names:
        name = names[0]
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read()
    else:
        data = sys.stdin.buffer.read()
    nums = list(map(int, data.split()))
    if not nums:
        return
    count = nums[0]
    cache = {}
    out = []
    sigma_local = sigma
    for x in nums[1:1 + count]:
        ans = cache.get(x)
        if ans is None:
            ans = sigma_local(x)
            cache[x] = ans
        out.append(str(ans))
    text = "\n".join(out) + "\n"
    if name is not None:
        if name.endswith(".in"):
            out_name = name[:-3] + ".out"
        else:
            out_name = name + ".out"
        os.makedirs(out_dir, exist_ok=True)
        with open(os.path.join(out_dir, out_name), "w") as fh:
            fh.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
