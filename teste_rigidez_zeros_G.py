"""
Teste serio de rigidez geometrica dos zeros de R(tau) e G(tau) = (1 + q^2) R(tau).

1. Verifica a identidade exata descoberta:
     r(n) = 5 * [(n^2 - n + 1) * sigma_1(n) - sigma_3(n)]
   e a representacao exata de R(q) no anel quase-modular Q[E_2, E_4, E_6]:
     R(q) = (1/48) * [ -(5/36)*(E_2^3 - 3*E_2*E_4 + 2*E_6)
                       + (5/6)*(E_2^2 - E_4) - 10*E_2 - E_4 + 11 ]
2. Encontra zeros exatos tau_k = x_k + i*y_k de G(tau) no semiplano superior
   via Newton-Raphson e compara com os zeros tilde_tau_k de G_tilde(tau) = G(tau) + Delta(tau),
   onde Delta(tau) tapa todos os gemeos acima de P_0 com o piso 5*sqrt(p)*(p-1)^2.
3. Mede a razao de deslocamento |tilde_tau_k - tau_k| / y_k e o defeito quase-modular
   sob tau -> -1/tau de R_tilde(tau) = G_tilde(tau) / (1 + q^2).
"""
import cmath
import math


def sieve_sigmas(N):
    sig1 = [0] * (N + 1)
    sig3 = [0] * (N + 1)
    is_prime = [True] * (N + 1)
    is_prime[0] = is_prime[1] = False
    for d in range(1, N + 1):
        d3 = d * d * d
        for m in range(d, N + 1, d):
            sig1[m] += d
            sig3[m] += d3
    for p in range(2, int(N**0.5) + 1):
        if is_prime[p]:
            for m in range(p * p, N + 1, p):
                is_prime[m] = False
    return sig1, sig3, is_prime


def r_direto(n):
    s = 0
    for d in range(2, n):
        if n % d == 0:
            s += d * (n * n - n + 1 - d * d)
    return 5 * s


def eval_series_and_deriv(coeffs, tau):
    q = cmath.exp(2j * math.pi * tau)
    # Avalia S(tau) = sum c[n] q^n e dS/dtau = 2*pi*i * sum n c[n] q^n
    s = 0j
    ds = 0j
    qn = 1j * 0.0
    qn = 1.0 + 0.0j
    for n in range(1, len(coeffs)):
        qn *= q
        c = coeffs[n]
        if c:
            term = c * qn
            s += term
            ds += n * term
    return s, 2j * math.pi * ds


def find_zero_newton(coeffs, tau0, max_iter=40, tol=1e-13):
    tau = tau0
    for _ in range(max_iter):
        val, dval = eval_series_and_deriv(coeffs, tau)
        if abs(val) < tol:
            return tau, abs(val), True
        if abs(dval) < 1e-30:
            return tau, abs(val), False
        step = val / dval
        tau -= step
        if tau.imag <= 1e-5 or tau.imag > 2.0:
            return tau, abs(val), False
        if abs(step) < tol:
            val, _ = eval_series_and_deriv(coeffs, tau)
            return tau, abs(val), abs(val) < 1e-8
    val, _ = eval_series_and_deriv(coeffs, tau)
    return tau, abs(val), abs(val) < 1e-8


def eval_E2_E4_E6(tau, N=600):
    q = cmath.exp(2j * math.pi * tau)
    sig1, sig3, _ = sieve_sigmas(N)
    # sig5 para E6
    sig5 = [0] * (N + 1)
    for d in range(1, N + 1):
        d5 = d**5
        for m in range(d, N + 1, d):
            sig5[m] += d5
    e2 = 1.0 + 0j
    e4 = 1.0 + 0j
    e6 = 1.0 + 0j
    qn = 1.0 + 0j
    for n in range(1, N + 1):
        qn *= q
        e2 -= 24.0 * sig1[n] * qn
        e4 += 240.0 * sig3[n] * qn
        e6 -= 504.0 * sig5[n] * qn
    return e2, e4, e6


def main():
    N = 1200
    sig1, sig3, is_prime = sieve_sigmas(N)

    print("=== 1. VERIFICACAO DA IDENTIDADE EXATA r(n) = 5*[(n^2 - n + 1)*sig1(n) - sig3(n)] ===")
    erros = 0
    for n in range(1, 501):
        r1 = r_direto(n)
        r2 = 5 * ((n * n - n + 1) * sig1[n] - sig3[n])
        if r1 != r2:
            erros += 1
    print(f"  Verificado n = 1..500: erros = {erros}")

    # Verificar a formula em Q[E2, E4, E6] em tau = 0.13 + 0.18i
    r_coeffs = [0] * (N + 1)
    for n in range(1, N + 1):
        r_coeffs[n] = 5 * ((n * n - n + 1) * sig1[n] - sig3[n])

    tau_test = 0.13 + 0.18j
    R_direct, _ = eval_series_and_deriv(r_coeffs, tau_test)
    e2, e4, e6 = eval_E2_E4_E6(tau_test, N=400)
    R_poly = (1.0 / 48.0) * (
        -(5.0 / 36.0) * (e2**3 - 3 * e2 * e4 + 2 * e6)
        + (5.0 / 6.0) * (e2**2 - e4)
        - 10.0 * e2
        - e4
        + 11.0
    )
    print(f"  Em tau = {tau_test}:")
    print(f"    R_direto = {R_direct}")
    print(f"    R_poly   = {R_poly}")
    print(f"    |diff|   = {abs(R_direct - R_poly):.3e}")

    # Construir G(q) = (1 + q^2) R(q) e G_tilde(q) tapando gemeos > P0
    g_coeffs = [0.0] * (N + 1)
    for n in range(4, N + 1):
        g_coeffs[n] = float(r_coeffs[n] + r_coeffs[n - 2])

    P0 = 20
    g_tilde = list(g_coeffs)
    n_tapped = 0
    for n in range(P0 + 1, N + 1):
        if is_prime[n] and is_prime[n - 2]:
            # Tapa o zero no piso polinomial 5*sqrt(n)*(n-1)^2
            g_tilde[n] = 5.0 * math.sqrt(n) * ((n - 1) ** 2)
            n_tapped += 1

    print(f"\n=== 2. ZEROS EXATOS DE G(tau) vs G_tilde(tau) (tapando {n_tapped} gemeos > {P0}) ===")
    # Buscar zeros de G(tau) em uma grade de sementes perto de varias cuspides e alturas
    seeds = []
    for y in [0.15, 0.08, 0.05, 0.03, 0.02, 0.015]:
        for k in range(1, 20):
            x = k / 20.0
            seeds.append(complex(x, y))

    found = []
    for s in seeds:
        z, res, ok = find_zero_newton(g_coeffs, s)
        if ok and 0.0 <= z.real <= 1.0 and 0.008 <= z.imag <= 0.3:
            # Deduplicar
            if all(abs(z - z0) > 1e-5 for z0 in found):
                found.append(z)

    found.sort(key=lambda z: -z.imag)
    print(f"  Total de zeros distintos de G(tau) encontrados: {len(found)}")
    print("  Amortecimento dos deslocamentos |tilde_tau - tau| e |tilde_tau - tau|/y:")
    print(f"  {'x_k':>10s} | {'y_k':>10s} | {'|delta_tau|':>12s} | {'|delta|/y_k':>12s} | {'exp(-2pi*P0*y)':>14s}")
    for z in found[:18]:
        zt, res_t, ok_t = find_zero_newton(g_tilde, z)
        dt = abs(zt - z) if ok_t else float("nan")
        ratio = dt / z.imag if ok_t else float("nan")
        exp_est = math.exp(-2 * math.pi * (P0 + 1) * z.imag)
        print(f"  {z.real:10.6f} | {z.imag:10.6f} | {dt:12.4e} | {ratio:12.4e} | {exp_est:14.4e}")

    print("\n=== 3. DEFEITO QUASE-MODULAR DE R_tilde(tau) = G_tilde(tau)/(1 + q^2) SOB tau -> -1/tau ===")
    # Para R(tau), conhecemos exatamente R(-1/tau) via leis de transformacao de E2, E4, E6:
    #   E2(-1/tau) = tau^2 E2(tau) + 6*tau/(pi*i)
    #   E4(-1/tau) = tau^4 E4(tau)
    #   E6(-1/tau) = tau^6 E6(tau)
    # Testamos em tau = 0.25 + i*y (perto da cuspide 1/4) e tau = i*y (eixo imaginario)
    def R_from_E(e2v, e4v, e6v):
        return (1.0 / 48.0) * (
            -(5.0 / 36.0) * (e2v**3 - 3 * e2v * e4v + 2 * e6v)
            + (5.0 / 6.0) * (e2v**2 - e4v)
            - 10.0 * e2v
            - e4v
            + 11.0
        )

    # Coeficientes de R_tilde(q) = G_tilde(q) / (1 + q^2)
    r_tilde = [0.0] * (N + 1)
    for n in range(1, N + 1):
        prev = r_tilde[n - 2] if n >= 2 else 0.0
        r_tilde[n] = g_tilde[n] - prev

    print(f"  {'y':>8s} | {'|R_mod_err(R)|':>14s} | {'|Delta(tau)|/|G|':>16s} | {'|R_tilde - R|/|R|':>18s}")
    for y in [0.10, 0.06, 0.04, 0.025, 0.015]:
        tau = 0.25 + 1j * y
        q = cmath.exp(2j * math.pi * tau)
        # Verificar exatidao da transformacao de R em tau_dual = -1/tau
        e2_t, e4_t, e6_t = eval_E2_E4_E6(tau, N=400)
        e2_inv = (tau**2) * e2_t + 6.0 * tau / (math.pi * 1j)
        e4_inv = (tau**4) * e4_t
        e6_inv = (tau**6) * e6_t
        R_inv_pred = R_from_E(e2_inv, e4_inv, e6_inv)
        R_inv_num, _ = eval_series_and_deriv(r_coeffs, -1.0 / tau)
        err_R = abs(R_inv_pred - R_inv_num)

        G_val, _ = eval_series_and_deriv(g_coeffs, tau)
        Gt_val, _ = eval_series_and_deriv(g_tilde, tau)
        rel_G = abs(Gt_val - G_val) / abs(G_val)

        # Em -1/tau:
        R_t_val, _ = eval_series_and_deriv(r_tilde, tau)
        R_val, _ = eval_series_and_deriv(r_coeffs, tau)
        rel_R = abs(R_t_val - R_val) / abs(R_val)
        print(f"  {y:8.4f} | {err_R:14.4e} | {rel_G:16.4e} | {rel_R:18.4e}")


if __name__ == "__main__":
    main()
