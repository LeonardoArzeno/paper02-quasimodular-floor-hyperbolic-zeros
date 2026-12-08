# -*- coding: utf-8 -*-
"""
Costura Adelica — Experimento 4:
Verifica nos dados salvos de verifica/parte_de_fora_resultado.json a assinatura espectral
de Eisenstein (equidistribuicao de horociclos, Sarnak/Zagier):

  D_m(y0) / sqrt(y0) = a(y0) + b * d(m) + erro,   com b -> -5.00 e a(y0) -> 0.

Explica analiticamente por que a previsao negativa do Claude em 28/11 falhou
e por que a parte de fora D_m(y0) decai exatamente como sqrt(y0) -> 0 para todo m >= 1.
"""
import json
import math
import os

AQUI = os.path.dirname(os.path.abspath(__file__))
RIEMAN = os.path.dirname(AQUI)
JSON_IN = os.path.join(RIEMAN, 'verifica', 'parte_de_fora_resultado.json')
OUT_TXT = os.path.join(AQUI, 'verifica_eisenstein_Dm_saida.txt')

d = json.load(open(JSON_IN, encoding='utf-8'))

def div_count(m):
    return sum(1 for k in range(1, m + 1) if m % k == 0)

ds = [div_count(m) for m in range(1, 11)]
linhas = []
def diz(s):
    linhas.append(s)
    print(s)

diz('=== Assinatura espectral de Eisenstein em D_m(y0) (m = 1..10) ===')
diz('Ajuste: D_m(y0) / sqrt(y0) = a(y0) + b(y0) * d(m),  onde d(m) = numero de divisores de m')
diz('')
diz(f'{"y0":>9s} | {"D1/sqrt(y0)":>11s} | {"a(y0)":>9s} | {"b(y0)":>9s} | {"max_res":>8s} | {"R^2":>8s}')
for row in d['novos']:
    y0 = row['y0']
    ys = [row['D'][m][0] / math.sqrt(y0) for m in range(10)]
    n = 10
    mx, my = sum(ds) / n, sum(ys) / n
    b = sum((x - mx) * (y - my) for x, y in zip(ds, ys)) / sum((x - mx) ** 2 for x in ds)
    a = my - b * mx
    res = [y - (a + b * x) for x, y in zip(ds, ys)]
    ss_res = sum(r * r for r in res)
    ss_tot = sum((y - my) ** 2 for y in ys)
    r2 = 1.0 - ss_res / ss_tot
    diz(f'{y0:9.1e} | {ys[0]:+11.4f} | {a:+9.4f} | {b:+9.4f} | {max(abs(r) for r in res):8.4f} | {r2:8.6f}')

diz('')
diz('=== Agrupamento por d(m) em y0 = 1e-6 (valores de D_m / D_1) ===')
last = d['novos'][-1]
D1 = last['D'][0][0]
for k in (1, 2, 3, 4):
    ms = [m for m in range(1, 11) if div_count(m) == k]
    vals = [last['D'][m - 1][0] / D1 for m in ms]
    diz(f'  d(m) = {k}: m = {str(ms):12s} -> D_m / D_1 = ' + ', '.join(f'{v:.4f}' for v in vals))

with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
