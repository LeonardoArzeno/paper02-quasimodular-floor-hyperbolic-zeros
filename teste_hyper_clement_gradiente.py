# -*- coding: utf-8 -*-
"""
Costura Adelica — Teste real da "Hyper-Clement com gradiente":
Testa se os operadores nao-abelianos da hyper-Clement (somas de Kloosterman S(1, d+-1; p)
e fase de Gauss/Legendre ((d^2-1)/p) nos lados do Sierpinski hiperbolico) produzem um
gradiente capaz de distinguir:
  (a) colunas do topo Sc(N) vs compostos comuns;
  (b) dentro do topo Sc(N): gemeos (PP) vs mistos (PE/EP) vs quatro letras (EE),
      tanto em profundidade C = N^(1/3) quanto em C = sqrt(N) (espelho).

Testa em N = 50.000 (todas as colunas d = 6k <= N).
"""
import math
import os
import time
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
OUT_TXT = os.path.join(AQUI, 'teste_hyper_clement_gradiente_saida.txt')

t0 = time.time()
N = 50_000
M = N + 3

# 1. Crivo SPF
spf = np.arange(M, dtype=np.int32)
for i in range(2, math.isqrt(M) + 1):
    if spf[i] == i:
        spf[i * i::i] = np.minimum(spf[i * i::i], i)

is_prime = np.zeros(M, dtype=bool)
is_prime[2:] = (spf[2:] == np.arange(2, M, dtype=np.int32))

# Colunas d = 6k <= N (com d - 1 > sqrt(N))
rN = math.isqrt(N)
ds = np.arange(6 * (rN // 6 + 1), N, 6, dtype=np.int64)
n1 = ds - 1
n2 = ds + 1

p1 = is_prime[n1]
p2 = is_prime[n2]
asp = (spf[n1].astype(np.int64) ** 3 > N) & (spf[n2].astype(np.int64) ** 3 > N)

mask_PP = asp & p1 & p2
mask_M  = asp & (p1 ^ p2)
mask_EE = asp & (~p1) & (~p2)
mask_comum = ~asp

# 2. Precomputa somas de Kloosterman S(1, r; p) e simbolo de Legendre (r/p) para primos p <= sqrt(N)
C_half = math.isqrt(N)        # ~223 (espelho)
C_third = int(round(N ** (1 / 3)))  # ~37 (topo)
primos_C = [int(p) for p in range(5, C_half + 1) if is_prime[p]]

# Acumuladores em C_third e em C_half
H_add_3 = np.zeros(len(ds), dtype=np.float64)
H_mul_3 = np.zeros(len(ds), dtype=np.float64)
G_leg_3 = np.zeros(len(ds), dtype=np.float64)

H_add_2 = np.zeros(len(ds), dtype=np.float64)
H_mul_2 = np.zeros(len(ds), dtype=np.float64)
G_leg_2 = np.zeros(len(ds), dtype=np.float64)

for p in primos_C:
    # S(1, r; p) = sum_{x=1}^{p-1} cos(2*pi*(x + r*inv(x))/p)
    xs = np.arange(1, p, dtype=np.int64)
    invs = np.array([pow(int(x), p - 2, p) for x in xs], dtype=np.int64)
    rs = np.arange(p, dtype=np.int64)
    # Matriz (p, p-1) de angulos
    ang = (2.0 * math.pi / p) * ((xs[None, :] + rs[:, None] * invs[None, :]) % p)
    Kl = np.sum(np.cos(ang), axis=1)  # S(1, r; p) exato para r = 0..p-1
    # Conferencia: S(1, 0; p) == -1
    assert abs(Kl[0] + 1.0) < 1e-10
    # Simbolo de Legendre (r / p)
    Leg = np.zeros(p, dtype=np.float64)
    for r in range(1, p):
        v = pow(r, (p - 1) // 2, p)
        Leg[r] = -1.0 if v == p - 1 else 1.0

    r1 = n1 % p
    r2 = n2 % p
    k1 = Kl[r1]
    k2 = Kl[r2]
    # Normalizacao 1/p (ou 1/sqrt(p))
    t_add = (k1 + k2) / p
    t_mul = (k1 * k2) / p
    t_leg = Leg[(r1 * r2) % p] / math.sqrt(p)

    H_add_2 += t_add
    H_mul_2 += t_mul
    G_leg_2 += t_leg
    if p <= C_third:
        H_add_3 += t_add
        H_mul_3 += t_mul
        G_leg_3 += t_leg

linhas = []
def diz(s):
    linhas.append(s)
    print(s)

diz(f'=== Teste da Hyper-Clement com gradiente (N = {N:,}, colunas d = 6k em ({rN}, {N})) ===')
diz(f'Contagens: PP={int(mask_PP.sum())}, M(PE+EP)={int(mask_M.sum())}, EE={int(mask_EE.sum())}, comum={int(mask_comum.sum())}')
diz(f'Cortes: C_third = {C_third} (topo N^(1/3)), C_half = {C_half} (espelho N^(1/2))\n')

def resumo(nome, arr):
    def st(m):
        v = arr[m]
        return f'{v.mean():+8.4f} +- {v.std()/math.sqrt(len(v)):.4f} (dp={v.std():.3f})'
    # z-score entre PP e EE, e entre PP e M
    def z2(m1, m2):
        v1, v2 = arr[m1], arr[m2]
        se = math.sqrt(v1.var() / len(v1) + v2.var() / len(v2))
        return (v1.mean() - v2.mean()) / se if se > 0 else 0.0
    diz(f'[{nome}]')
    diz(f'  comum : {st(mask_comum)}')
    diz(f'  EE    : {st(mask_EE)}')
    diz(f'  PE+EP : {st(mask_M)}')
    diz(f'  PP    : {st(mask_PP)}')
    diz(f'  z(PP vs comum) = {z2(mask_PP, mask_comum):+6.2f} | z(PP vs M) = {z2(mask_PP, mask_M):+6.2f} | z(PP vs EE) = {z2(mask_PP, mask_EE):+6.2f}\n')

resumo(f'H_add (Kloosterman aditivo) ate C = N^(1/3) = {C_third}', H_add_3)
resumo(f'H_add (Kloosterman aditivo) ate C = N^(1/2) = {C_half}', H_add_2)
resumo(f'H_mul (Kloosterman produto) ate C = N^(1/2) = {C_half}', H_mul_2)
resumo(f'G_leg (fase de Gauss ((d^2-1)/p)/sqrt(p)) ate C = N^(1/2) = {C_half}', G_leg_2)

diz(f'Tempo total: {time.time() - t0:.2f} s')
with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
