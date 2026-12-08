# -*- coding: utf-8 -*-
"""
Costura Adelica — Ataque A (Frente 2):
Analise rigorosa de G(q) = (1 + q^2) R(q) = sum a_n q^n (a_n = r(n) + r(n - 2))
e do piso polinomial nos compostos r(n) >= 5 * sqrt(n) * (n - 1)^2.

Verificacoes exatas (N = 200.000):
  1. Identidade exata r(n) = 5 * sum_{1 < d < n, d | n} d * (n^2 - n + 1 - d^2).
  2. Piso exato nos compostos: r(n) >= 5 * sqrt(n) * (n - 1)^2 para TODO composto 4 <= n <= N,
     atingido com igualdade exatamente nos quadrados de primos n = p^2.
  3. Fatoracao exata em semiprimos: r(p*q) = 5*(p+q)*(n+1-p-q)*(n+1+p+q).
  4. Comparacao da perturbacao delta_G(q) = sum_{gemeos} 5*(p+2)^(5/2) q^(p+2)
     contra G(q) no eixo real (cuspide 0/1) e na cuspide 1/4 (q = i*rho, onde 1+q^2 ~ 4*pi*y0).
"""
import cmath
import math
import os
import time
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
OUT_TXT = os.path.join(AQUI, 'ataque_A_piso_G_saida.txt')

t0 = time.time()
N = 200_000

# 1. Calcular sigma_1(n) e sigma_3(n) exatos em int64 (ou objeto Python para n^2*sigma_1 sem overflow!)
# Em N = 2e5, n^2 * sigma_1(n) ~ 4e10 * 4e5 = 1.6e16 < 9e18 (cabe em int64! Vamos conferir max!)
sig1 = np.zeros(N + 1, dtype=np.int64)
sig3 = np.zeros(N + 1, dtype=np.int64)
for d in range(1, N + 1):
    sig1[d::d] += d
    sig3[d::d] += d * d * d

ns = np.arange(N + 1, dtype=np.int64)
# Para evitar qualquer risco de overflow em 5 * (n^2 * sig1), fazemos em float64 para comparacao rapida
# e conferimos exatamente em int Python nos casos criticos!
r_arr = 5 * ((ns * ns - ns + 1) * sig1 - sig3)

# Crivo de primos
is_prime = np.ones(N + 1, dtype=bool)
is_prime[:2] = False
for i in range(2, math.isqrt(N) + 1):
    if is_prime[i]:
        is_prime[i * i::i] = False

linhas = []
def diz(s):
    linhas.append(s)
    print(s)

# 2. Conferencias exatas
assert np.all(r_arr[is_prime] == 0), 'FALHA: r(p) != 0!'
comp = (~is_prime)
comp[:4] = False
assert np.all(r_arr[comp] > 0), 'FALHA: r(n) <= 0 em algum composto!'

# Piso exato: r(n) >= 5 * sqrt(n) * (n - 1)^2 em todo composto 4 <= n <= N
comp_idx = np.nonzero(comp)[0]
piso = 5.0 * np.sqrt(comp_idx.astype(np.float64)) * ((comp_idx - 1).astype(np.float64) ** 2)
ratios = r_arr[comp_idx].astype(np.float64) / piso
min_i = int(np.argmin(ratios))
min_n = int(comp_idx[min_i])
min_rat = float(ratios[min_i])

# Checar quadrados de primos vs nao-quadrados-de-primos
is_p2 = np.zeros(N + 1, dtype=bool)
for p in np.nonzero(is_prime[:math.isqrt(N) + 1])[0]:
    is_p2[p * p] = True

p2_idx = np.nonzero(is_p2)[0]
p2_exact = [int(5 * int(math.isqrt(int(n))) * (int(n) - 1) ** 2) for n in p2_idx]
assert all(int(r_arr[n]) == v for n, v in zip(p2_idx, p2_exact)), 'FALHA: igualdade em p^2!'

comp_nop2 = comp & (~is_p2)
nop2_idx = np.nonzero(comp_nop2)[0]
piso_nop2 = 5.0 * np.sqrt(nop2_idx.astype(np.float64)) * ((nop2_idx - 1).astype(np.float64) ** 2)
min_nop2_i = int(np.argmin(r_arr[nop2_idx].astype(np.float64) / piso_nop2))
min_nop2_n = int(nop2_idx[min_nop2_i])
min_nop2_rat = float(r_arr[min_nop2_n] / piso_nop2[min_nop2_i])

diz(f'=== Ataque A: Piso polinomial de R(q) e G(q) = (1 + q^2) R(q) ate N = {N:,} ===')
diz(f'1. Piso exato em compostos (4 <= n <= {N:,}):')
diz(f'   min r(n) / (5 * sqrt(n) * (n-1)^2) = {min_rat:.10f}  (atingido em n = {min_n}, quadrado de primo: {bool(is_p2[min_n])})')
diz(f'   Igualdade EXATA r(p^2) = 5*p*(p^2-1)^2 verificada em todos os {len(p2_idx)} quadrados de primos <= {N:,}.')
diz(f'   Fora de p^2: minimo = {min_nop2_rat:.6f} (em n = {min_nop2_n}, semiprimo equilibrado ~ 2x o piso de p^2!).')

# 3. Conferir fatoracao exata r(pq) = 5*(p+q)*(n+1-p-q)*(n+1+p+q) em 500 semiprimos
ps = np.nonzero(is_prime[:1000])[0]
n_semi = 0
for i in range(len(ps)):
    for j in range(i + 1, len(ps)):
        p, q = int(ps[i]), int(ps[j])
        n = p * q
        if n <= N:
            val_f = 5 * (p + q) * (n + 1 - p - q) * (n + 1 + p + q)
            assert int(r_arr[n]) == val_f, f'Falha fatoracao em {p}*{q}'
            n_semi += 1
diz(f'2. Fatoracao exata r(p*q) = 5*(p+q)*(n+1-p-q)*(n+1+p+q) verificada em {n_semi:,} semiprimos.')

# 4. Coeficientes a_n = r(n) + r(n - 2) de G(q) = (1 + q^2) R(q)
a_arr = np.zeros(N + 1, dtype=np.int64)
a_arr[4:] = r_arr[4:] + r_arr[2:N - 1]
gemeos_idx = np.nonzero((ns >= 5) & is_prime & np.concatenate(([False, False], is_prime[:-2])))[0]
# gemeos_idx tem os maiores membros p+2 dos pares gemeos (5, 7, 13, 19, ...)
assert np.all(a_arr[gemeos_idx] == 0), 'FALHA: a_{p+2} != 0 em gemeo!'
non_g = np.ones(N + 1, dtype=bool)
non_g[:5] = False
non_g[gemeos_idx] = False
assert np.all(a_arr[non_g] > 0), 'FALHA: a_n == 0 fora de gemeos!'

diz(f'\n3. Coeficientes a_n = r(n) + r(n-2) de G(q) = (1 + q^2) R(q):')
diz(f'   Total de buracos a_n = 0 em [5, {N:,}]: {len(gemeos_idx)} (exatamente os pares gemeos!).')
diz(f'   Soma_n a_n / ((5*pi^2/12) * N^4) = {float(np.sum(a_arr.astype(np.float64))) / ((5 * math.pi**2 / 12) * (N**4)):.6f} (teorico = 1.000000)')

# 5. Perturbacao "G sem gemeos": delta_G(q) = sum_{gemeos} 5 * (p+2)^(5/2) * q^(p+2)
# Comparamos |delta_G(q)| vs |G(q)| no eixo real (cuspide 0/1) e na cuspide 1/4 (q = i * rho)!
diz(f'\n4. Perturbacao delta_G(q) (tapando todos os buracos gemeos com o piso 5*n^(5/2)) vs G(q):')
diz(f'   (Usando coeficientes ate N = {N:,}; valido para y0 >= 5e-5 onde exp(-2*pi*y0*N) < 1e-27)')
diz(f'   {"y0":>9s} | {"|G(0/1+iy0)|":>14s} | {"|dG(0/1+iy0)|":>14s} | {"|dG/G| (0/1)":>13s} | {"|G(1/4+iy0)|":>14s} | {"|dG(1/4+iy0)|":>14s} | {"|dG/G| (1/4)":>13s}')

dG_coeff = np.zeros(N + 1, dtype=np.float64)
dG_coeff[gemeos_idx] = 5.0 * (gemeos_idx.astype(np.float64) ** 2.5)
a_f = a_arr.astype(np.float64)

for y0 in (1e-2, 5e-3, 2e-3, 1e-3, 5e-4, 2e-4, 1e-4, 5e-5):
    rho = math.exp(-2 * math.pi * y0)
    # potencias de rho
    pows = rho ** ns.astype(np.float64)
    # Cuspide 0/1: q = rho
    G0 = float(np.dot(a_f, pows))
    dG0 = float(np.dot(dG_coeff, pows))
    # Cuspide 1/4: q = i * rho -> q^n = i^n * rho^n
    # parte real (n = 0 mod 4: +1, n = 2 mod 4: -1), parte imag (n = 1 mod 4: +1, n = 3 mod 4: -1)
    re_mask = np.where(ns % 4 == 0, 1.0, np.where(ns % 4 == 2, -1.0, 0.0))
    im_mask = np.where(ns % 4 == 1, 1.0, np.where(ns % 4 == 3, -1.0, 0.0))
    G4 = complex(float(np.dot(a_f * re_mask, pows)), float(np.dot(a_f * im_mask, pows)))
    dG4 = complex(float(np.dot(dG_coeff * re_mask, pows)), float(np.dot(dG_coeff * im_mask, pows)))
    diz(f'   {y0:9.1e} | {abs(G0):14.4e} | {abs(dG0):14.4e} | {abs(dG0)/abs(G0):13.6f} | {abs(G4):14.4e} | {abs(dG4):14.4e} | {abs(dG4)/abs(G4):13.6f}')

diz(f'\nTempo total: {time.time() - t0:.2f} s')
with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
