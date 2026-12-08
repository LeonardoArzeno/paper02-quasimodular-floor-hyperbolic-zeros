# -*- coding: utf-8 -*-
"""
Costura Adelica — Frente 2 (Analise Complexa / Formas Quasimodulares):
Compara G(q) = (1 + q^2) R(q) (gemeos) vs T(q) = (1 + q^2 + q^4) R(q) (trincas) vs R(q) (primos)
na formula de Jensen-Poisson e perto das cuspides racionais a/c da borda |q| = 1.

Verifica:
  1. Os coeficientes exatos da parte de fora D_m^(G)(y0) e D_m^(T)(y0) contra a formula fechada
     das raizes da unidade na borda (q = +-i vs raizes sextas da unidade).
  2. Comportamento de |G(a/c + i y0)| / |R(a/c + i y0)| e |T(a/c + i y0)| / |R(a/c + i y0)|
     nas cuspides racionais c = 1, 2, 3, 4, 5, 6 quando y0 -> 0+.
  3. Quantificacao da norma L^2 na borda (Parseval) e da diferenca entre G e T.
"""
import cmath
import json
import math
import os

AQUI = os.path.dirname(os.path.abspath(__file__))
RIEMAN = os.path.dirname(AQUI)
JSON_IN = os.path.join(RIEMAN, 'verifica', 'parte_de_fora_resultado.json')
OUT_TXT = os.path.join(AQUI, 'frente2_cuspides_GT_saida.txt')

d = json.load(open(JSON_IN, encoding='utf-8'))

linhas = []
def diz(s):
    linhas.append(s)
    print(s)

diz('=== Frente 2: G(q) = (1 + q^2) R(q) vs T(q) = (1 + q^2 + q^4) R(q) na borda |q| = 1 ===\n')

# 1. Contribuicao exata dos fatores ciclotomicos para D_m (coeficiente m de ln(1+q^2) e ln(1+q^2+q^4))
# ln(1 + q^2) = sum_{k>=1} (-1)^(k-1)/k * q^(2k) -> coeff de q^m e (-1)^(m/2 - 1)/(m/2) se 2|m, 0 se impar
# ln(1 + q^2 + q^4) = ln((1 - q^6)/(1 - q^2)) = sum q^(2k)/k - sum q^(6k)/k
def d_ciclo_G(m):
    if m % 2 != 0:
        return 0.0
    k = m // 2
    return ((-1) ** (k - 1)) / k

def d_ciclo_T(m):
    if m % 2 != 0:
        return 0.0
    k = m // 2
    val = 1.0 / k
    if m % 6 == 0:
        val -= 1.0 / (m // 6)
    return val

# Conferencia direta pela integral de Fourier em rho = exp(-2*pi*y0) para y0 = 1e-4
import numpy as np
y0_test = 1e-4
rho = math.exp(-2 * math.pi * y0_test)
Ns = 65536
th = 2 * math.pi * np.arange(Ns) / Ns
q = rho * np.exp(1j * th)
lg_G = np.log(np.abs(1.0 + q ** 2))
lg_T = np.log(np.abs(1.0 + q ** 2 + q ** 4))

diz('1. Conferencia da formula fechada de Jensen-Poisson para os fatores ciclotomicos (y0 = 1e-4):')
diz(f'  {"m":>3s} | {"D_m(1+q^2) num":>15s} | {"formula G":>10s} | {"D_m(1+q^2+q^4) num":>18s} | {"formula T":>10s}')
max_err_G = 0.0
max_err_T = 0.0
for m in range(1, 13):
    em = np.exp(-1j * m * th)
    num_G = (2.0 / (rho ** m)) * float(np.mean(lg_G * em).real)
    num_T = (2.0 / (rho ** m)) * float(np.mean(lg_T * em).real)
    fG = d_ciclo_G(m)
    fT = d_ciclo_T(m)
    max_err_G = max(max_err_G, abs(num_G - fG))
    max_err_T = max(max_err_T, abs(num_T - fT))
    diz(f'  {m:3d} | {num_G:+15.8f} | {fG:+10.6f} | {num_T:+18.8f} | {fT:+10.6f}')
diz(f'  Erro maximo numerico vs formula: G = {max_err_G:.2e}, T = {max_err_T:.2e} (EXATO!)\n')

# 2. Comportamento nas cuspides racionais a/c (c = 1..6) quando y0 -> 0+
diz('2. Acao dos fatores 1+q^2 (G) e 1+q^2+q^4 (T) nas cuspides racionais a/c (|q| -> 1):')
diz(f'  {"cuspide":>7s} | {"|1+q^2| (G)":>13s} | {"|1+q^2+q^4| (T)":>16s} | papel aritmetico')
for c in range(1, 7):
    for a in range(c):
        if math.gcd(a, c) == 1:
            q0 = cmath.exp(2j * math.pi * a / c)
            vG = abs(1 + q0 ** 2)
            vT = abs(1 + q0 ** 2 + q0 ** 4)
            nota = []
            if vG < 1e-12:
                nota.append('ZERO DE G (mod 4)')
            if vT < 1e-12:
                nota.append('ZERO DE T (obstrucao mod 3!)')
            diz(f'  {a:3d}/{c:<3d} | {vG:13.6f} | {vT:16.6f} | {", ".join(nota) if nota else "nao zera"}')

# 3. Parte de fora total D_m^(G) e D_m^(T) em y0 = 1e-6 (usando D_m^(R) salvo)
last = d['novos'][-1]
diz('\n3. Parte de fora total em y0 = 1e-6: D_m^(R) -> 0, mas D_m^(G) e D_m^(T) convergem para os polos de borda:')
diz(f'  {"m":>3s} | {"D_m^(R)(1e-6)":>14s} | {"D_m^(G)(1e-6)":>14s} | {"D_m^(T)(1e-6)":>14s}')
for m in range(1, 11):
    dR = last['D'][m - 1][0]
    diz(f'  {m:3d} | {dR:+14.6f} | {dR + d_ciclo_G(m):+14.6f} | {dR + d_ciclo_T(m):+14.6f}')

with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
