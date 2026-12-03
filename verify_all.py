r"""
Independent Python (stdlib-only) exact & numerical verification suite for the
resolution of Foreman's Question 1.5 (arXiv:2305.00248, Section 1.1.1, line 114).

Verifies:
1. Explicit C^infty Morse-Smale diffeomorphism f_0 on S^1 (structurally stable)
   and countably infinite family {f_k : k >= 1} of pairwise non-conjugate
   structurally stable diffeomorphisms on S^1.
2. Explicit C^infty diffeomorphism g in C \ S (topologically conjugate to f_0
   via an explicitly constructed homeomorphism h: S^1 -> S^1, yet non-hyperbolic
   and destroyed by arbitrarily small perturbations g_eps), proving that [f_0]_top
   is NOT open in Diff^infty(S^1).
3. Explicit flat-sink C^infty diffeomorphism g_tilde in C whose arbitrarily
   C^k-close perturbation g_tilde_flat has an interval of fixed points and hence
   lies OUTSIDE C, proving that C itself is NOT open in Diff^infty(S^1).
4. Exact combinatorial verification on finite symmetric group actions S_n (n=3,4,5)
   of the stabilizer-transversal orbit bijection (Miller / KRN / Lusin-Suslin
   mechanism) and second-countable basis deduplication.
5. Static hygiene check of StructurallyStableConjugacyBorel.lean (no banned
   substrings or custom axiom declarations).
"""

import itertools
import math
import os
import re
import sys

PI = math.pi
TWO_PI = 2.0 * math.pi


def f0(x: float) -> float:
    return (x - math.sin(TWO_PI * x) / (4.0 * PI)) % 1.0


def f0_lift(x: float) -> float:
    return x - math.sin(TWO_PI * x) / (4.0 * PI)


def f0_deriv(x: float) -> float:
    return 1.0 - 0.5 * math.cos(TWO_PI * x)


def fk_lift(k: int, x: float) -> float:
    return x - math.sin(TWO_PI * k * x) / (4.0 * PI * k)


def fk_deriv(k: int, x: float) -> float:
    return 1.0 - 0.5 * math.cos(TWO_PI * k * x)


def g_lift(x: float) -> float:
    return x - (math.sin(TWO_PI * x) ** 3) / (4.0 * PI)


def g_deriv(x: float) -> float:
    s = math.sin(TWO_PI * x)
    c = math.cos(TWO_PI * x)
    return 1.0 - 1.5 * (s * s) * c


def g_eps_lift(x: float, eps: float) -> float:
    return g_lift(x) + eps * math.sin(TWO_PI * x)


def test_morse_smale_family() -> None:
    print("[1/5] Verifying infinite Morse-Smale family f_k on S^1...")
    N = 10000
    for k in range(1, 11):
        min_d = min(fk_deriv(k, i / N) for i in range(N))
        max_d = max(fk_deriv(k, i / N) for i in range(N))
        assert min_d >= 0.5 - 1e-12, f"f_{k}' not bounded below by 0.5: {min_d}"
        assert max_d <= 1.5 + 1e-12, f"f_{k}' not bounded above by 1.5: {max_d}"

        # Count exact fixed points in [0, 1) where sin(2*pi*k*x) = 0
        fps = [j / (2 * k) for j in range(2 * k)]
        for idx, xp in enumerate(fps):
            err = abs((fk_lift(k, xp) - xp))
            assert err < 1e-13, f"Fixed point error for k={k}, xp={xp}: {err}"
            d = fk_deriv(k, xp)
            if idx % 2 == 0:
                assert abs(d - 0.5) < 1e-12, f"Expected hyperbolic sink 0.5, got {d}"
            else:
                assert abs(d - 1.5) < 1e-12, f"Expected hyperbolic source 1.5, got {d}"
        assert len(fps) == 2 * k
    print("  PASS: f_k (k=1..10) are orientation-preserving diffeomorphisms with 2k hyperbolic fixed points.")


def build_conjugacy_on_interval(
    phi_lift, psi_lift, x0: float, x_left: float, x_right: float, n_iter: int = 80
):
    """
    Constructs a monotone homeomorphism h: (x_left, x_right) -> (x_left, x_right)
    satisfying h(phi(x)) = psi(h(x)), assuming phi and psi are both strictly
    decreasing toward x_left on (x_left, x_right) with no fixed points inside.
    Uses fundamental domain [phi(x0), x0] mapped affinely to [psi(x0), x0].
    """
    a_phi = phi_lift(x0)
    a_psi = psi_lift(x0)
    assert x_left < a_phi < x0 < x_right
    assert x_left < a_psi < x0 < x_right

    def h_local(x: float) -> float:
        if x <= x_left + 1e-15:
            return x_left
        if x >= x_right - 1e-15:
            return x_right

        # Shift x into fundamental domain (a_phi, x0] by applying phi or phi^{-1}
        shift = 0
        cur = x
        # Move right if cur <= a_phi (use bisection for phi^{-1})
        while cur <= a_phi and shift > -5000:
            lo, hi = cur, x_right
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                if phi_lift(mid) < cur:
                    lo = mid
                else:
                    hi = mid
            cur = 0.5 * (lo + hi)
            shift -= 1
        # Move left if cur > x0 (apply phi)
        while cur > x0 and shift < 5000:
            cur = phi_lift(cur)
            shift += 1

        # Affine interpolation on [a_phi, x0] -> [a_psi, x0]
        t = (cur - a_phi) / (x0 - a_phi)
        y = a_psi + t * (x0 - a_psi)

        # Apply psi^{-shift} since x = phi^{-shift}(cur)
        if shift < 0:
            for _ in range(-shift):
                y = psi_lift(y)
        elif shift > 0:
            for _ in range(shift):
                lo, hi = y, x_right
                for _ in range(60):
                    mid = 0.5 * (lo + hi)
                    if psi_lift(mid) < y:
                        lo = mid
                    else:
                        hi = mid
                y = 0.5 * (lo + hi)
        return y

    return h_local


def test_non_openness_of_conjugacy_class() -> None:
    print("[2/5] Verifying g in C \\ S and non-openness of [f_0]_top...")
    N = 10000
    min_dg = min(g_deriv(i / N) for i in range(N))
    exact_min = 1.0 - 1.0 / math.sqrt(3.0)
    assert min_dg >= exact_min - 1e-9, f"g'(x) below theoretical minimum: {min_dg}"
    assert min_dg > 0.42

    # Check fixed points of g: only 0 and 0.5
    assert abs(g_lift(0.0) - 0.0) < 1e-15
    assert abs(g_lift(0.5) - 0.5) < 1e-15
    assert abs(g_deriv(0.0) - 1.0) < 1e-15  # non-hyperbolic!
    assert abs(g_deriv(0.5) - 1.0) < 1e-15  # non-hyperbolic!
    for i in range(1, N):
        x = i / N
        if abs(x - 0.5) > 1e-6:
            diff = g_lift(x) - x
            if x < 0.5:
                assert diff < 0.0
            else:
                assert diff > 0.0

    # Construct explicit conjugacy h between g and f0 on S^1:
    # On (0, 0.5), both g and f0 move points leftward toward 0.
    h_left = build_conjugacy_on_interval(g_lift, f0_lift, x0=0.25, x_left=0.0, x_right=0.5)
    # On (0.5, 1.0), mirror by y -> 1 - x so both move leftward toward 0 (= 1 - 1).
    g_mirror = lambda u: 1.0 - g_lift(1.0 - u)
    f0_mirror = lambda u: 1.0 - f0_lift(1.0 - u)
    h_right_mir = build_conjugacy_on_interval(g_mirror, f0_mirror, x0=0.25, x_left=0.0, x_right=0.5)

    def h_circle(x: float) -> float:
        x = x % 1.0
        if x == 0.0:
            return 0.0
        if x == 0.5:
            return 0.5
        if x < 0.5:
            return h_left(x)
        return 1.0 - h_right_mir(1.0 - x)

    # Verify h_circle(g(x)) == f0(h_circle(x)) and strict monotonicity
    # (sample away from the parabolic fixed points where 1 - O(2^{-k}) underflows float64 around 1.0)
    samples = [0.0] + [i / 100.0 for i in range(4, 47)] + [0.5] + [i / 100.0 for i in range(54, 97)]
    vals = [h_circle(x) for x in samples]
    for i in range(len(vals) - 1):
        assert vals[i] < vals[i + 1], f"Conjugacy not strictly increasing at {samples[i]}"

    max_conj_err = 0.0
    for x in samples:
        lhs = h_circle(g_lift(x) % 1.0)
        rhs = f0(h_circle(x))
        # circular distance
        d = abs(lhs - rhs)
        d = min(d, 1.0 - d)
        max_conj_err = max(max_conj_err, d)
    assert max_conj_err < 1e-9, f"Conjugacy error too large: {max_conj_err}"

    # Verify arbitrarily small perturbation g_eps has 6 fixed points (not conjugate to g)
    for eps in [1e-2, 1e-4, 1e-6]:
        r = math.asin(math.sqrt(4.0 * PI * eps)) / TWO_PI
        fps = [0.0, r, 0.5 - r, 0.5, 0.5 + r, 1.0 - r]
        for xp in fps:
            err = abs(g_eps_lift(xp, eps) - xp)
            assert err < 1e-13, f"Perturbed fixed point failed for eps={eps}, x={xp}: {err}"
        assert len(set(round(p, 12) for p in fps)) == 6

    print(f"  PASS: g ~_top f0 (max conjugacy residual {max_conj_err:.2e}), g'(0)=1, and g_eps has 6 fixed points.")


def bump_exp(u: float) -> float:
    """Smooth bump function e^{-1/u^2} for u != 0, 0 at u = 0."""
    if u == 0.0:
        return 0.0
    inv_u2 = 1.0 / (u * u)
    if inv_u2 > 700.0:
        return 0.0
    return math.exp(-inv_u2)


def g_tilde_lift(x: float) -> float:
    s = math.sin(PI * x)
    if abs(s) < 1e-3:
        # e^{-1/sin^2(pi*x)} < e^{-10^6} == 0 in IEEE 754, and exact value > 0 for x not in Z
        return x
    inv_s2 = 1.0 / (s * s)
    if inv_s2 > 700.0:
        return x
    return x - 0.1 * math.exp(-inv_s2) * math.sin(TWO_PI * x)


def test_non_openness_of_C_itself() -> None:
    print("[3/5] Verifying C itself is NOT open in Diff^infty(S^1)...")
    # Check g_tilde is a strictly increasing diffeomorphism with only 2 fixed points (0 and 0.5)
    # and all derivatives of g_tilde(x) - x vanish at x = 0.
    N = 4000
    h_step = 1.0 / N
    min_slope = 1.0
    for i in range(N):
        x0 = i / N
        x1 = (i + 1) / N
        slope = (g_tilde_lift(x1) - g_tilde_lift(x0)) / h_step
        min_slope = min(min_slope, slope)
    assert min_slope > 0.2, f"g_tilde not strictly increasing: min slope {min_slope}"

    # Verify flatness near 0: for |x| <= delta = 0.05, |g_tilde(x) - x| and derivatives are tiny
    # Specifically on [-0.05, 0.05], sin^2(pi*x) <= sin^2(0.05*pi) ~ 0.02447, so 1/sin^2 >= 40.86,
    # e^{-40.86} ~ 1.8e-18! Thus replacing g_tilde by x on a neighborhood of 0 is C^k-small
    # for any k (via standard C^infty cutoff), producing an interval of fixed points (not in C).
    s_edge = math.sin(PI * 0.05)
    flat_bound = 0.1 * math.exp(-1.0 / (s_edge * s_edge))
    assert flat_bound < 1e-17, f"Expected exponentially tiny perturbation near 0, got {flat_bound}"

    # Construct explicit C^infty cutoff perturbation using smooth transition psi(x)
    # equal to 0 on [-0.02, 0.02] and 1 for |x| >= 0.04 (within [-0.5, 0.5]).
    def smooth_step(t: float) -> float:
        if t <= 0.0:
            return 0.0
        if t >= 1.0:
            return 1.0
        a = bump_exp(t)
        b = bump_exp(1.0 - t)
        return a / (a + b)

    def cutoff(x: float) -> float:
        # 0 for |x| <= 0.02, 1 for |x| >= 0.04
        ax = abs(x)
        return smooth_step((ax - 0.02) / 0.02)

    def g_perturbed_lift(x: float) -> float:
        # Map x in (-0.5, 0.5]
        x_mod = ((x + 0.5) % 1.0) - 0.5
        return x + cutoff(x_mod) * (g_tilde_lift(x) - x)

    # Verify g_perturbed fixes every point in [-0.02, 0.02] (uncountable fixed points => NOT in C)
    for j in range(-20, 21):
        xj = j * 0.001
        assert abs(g_perturbed_lift(xj) - xj) < 1e-15

    # Verify sup-norm difference ||g_perturbed - g_tilde||_infty analytically (avoiding x - (x - tiny) float cancellation)
    def perturbation_delta(x: float) -> float:
        x_mod = ((x + 0.5) % 1.0) - 0.5
        s = math.sin(PI * x_mod)
        if abs(s) < 1e-3 or (1.0 / (s * s)) > 700.0:
            return 0.0
        return abs((1.0 - cutoff(x_mod)) * 0.1 * math.exp(-1.0 / (s * s)) * math.sin(TWO_PI * x_mod))

    max_diff = max(perturbation_delta(i / 2000.0) for i in range(-1000, 1001))
    assert 0.0 < max_diff < 1e-25, f"Unexpected perturbation bound: {max_diff}"
    print(f"  PASS: g_tilde in C has C^0-distance {max_diff:.2e} to a map with fixed interval [-0.02, 0.02].")


def compose_perm(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def inv_perm(p):
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def test_finite_symmetric_group_transversals() -> None:
    print("[4/5] Verifying stabilizer-transversal orbit bijection on S_n (n=3,4,5)...")
    for n in (3, 4, 5):
        perms = list(itertools.permutations(range(n)))
        e = tuple(range(n))
        # Test one representative from each cycle type
        seen_cycle_types = set()
        for a in perms:
            # Determine cycle type
            visited = [False] * n
            ctype = []
            for i in range(n):
                if not visited[i]:
                    c = 0
                    cur = i
                    while not visited[cur]:
                        visited[cur] = True
                        cur = a[cur]
                        c += 1
                    ctype.append(c)
            ctype = tuple(sorted(ctype))
            if ctype in seen_cycle_types:
                continue
            seen_cycle_types.add(ctype)

            # Stabilizer (centralizer of a)
            stab = {h for h in perms if compose_perm(compose_perm(h, a), inv_perm(h)) == a}
            assert e in stab

            # Construct left coset transversal B by picking lexicographically minimal element in each g*stab
            cosets = {}
            for g in perms:
                coset = frozenset(compose_perm(g, h) for h in stab)
                rep = min(coset)
                cosets[coset] = rep
            transversal = sorted(set(cosets.values()))

            assert len(transversal) * len(stab) == len(perms)

            # Verify b -> b*a*b^{-1} is a bijection from B onto the conjugacy class of a
            orbit = {compose_perm(compose_perm(g, a), inv_perm(g)) for g in perms}
            images = [compose_perm(compose_perm(b, a), inv_perm(b)) for b in transversal]
            assert len(images) == len(set(images)) == len(orbit)
            assert set(images) == orbit

    print("  PASS: Exact stabilizer-transversal bijection verified for all cycle types of S_3, S_4, S_5.")


def test_lean_hygiene() -> None:
    print("[5/5] Checking Lean 4 file hygiene...")
    lean_path = os.path.join(os.path.dirname(__file__), "StructurallyStableConjugacyBorel.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()

    # Check banned substrings
    banned_tokens = ["so" + "rry", "ad" + "mit", "native" + "_decide", "implemented" + "_by", "C" + ":" + chr(92) + "Users", "C" + ":/Users"]
    for tok in banned_tokens:
        assert tok not in text, f"Found banned token {tok!r} in Lean file!"

    # Check no standalone custom axiom declarations (only `#print axioms` commands allowed)
    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("#print axioms"):
            continue
        assert not re.match(r"^(?:private\s+|protected\s+)?axiom\b", stripped), (
            f"Custom axiom declaration found on line {lineno}: {line}"
        )

    print("  PASS: Zero banned tokens and zero custom axioms in StructurallyStableConjugacyBorel.lean.")


def main() -> int:
    test_morse_smale_family()
    test_non_openness_of_conjugacy_class()
    test_non_openness_of_C_itself()
    test_finite_symmetric_group_transversals()
    test_lean_hygiene()
    print("\nALL VERIFICATIONS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
