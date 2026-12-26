#import "layout.typ": *
#let overview(ko) = tab((1fr,auto,auto,auto,auto,auto),
  if ko [부문과 마감] else [Stratum and due date], if ko [문항 / 사건군] else [Rows / groups], if ko [선두] else [Lead], if ko [한 명] else [One], if ko [개별 둘째] else [Second], if ko [두 명 동시] else [Joint],
  [S   2025-12-07], [474 / 235], [X], [A  7.87%], [52.02%], [*AO  62.18%*],
  [S   2026-03-01], [455 / 221], [X], [A  41.94%], [71.83%], [AO  71.83%],
  [S   2026-03-29], [465 / 222], [A], [X  75.67%], [88.13%], [GX  88.13%],
  [M   2025-12-07], [76 / 48], [A], [X  38.33%], [$infinity$], [$infinity$],
  [M   2026-03-01], [47 / 31], [X], [G  57.65%], [95.36%], [AO  99.10%],
  [M   2026-03-29], [68 / 40], [X], [O  11.40%], [58.50%], [AG  70.96%])
#let roster(ko) = tab((auto,1fr,auto,auto),
  if ko [기호] else [ID], if ko [개발사와 모델명] else [Developer and recorded model], [S], [M],
  [A], [Anthropic  /  Claude-Opus-4-1-20250805], [0.161570], [*0.052109*],
  [D], [DeepSeek  /  DeepSeek-V3.1], [0.191860], [0.086419],
  [G], [Google  /  Gemini-2.5-Pro], [0.169901], [0.061885],
  [O], [OpenAI  /  GPT-5-Mini-2025-08-07], [0.167011], [0.063874],
  [X], [xAI  /  Grok-4-1-Fast-Reasoning], [*0.160714*], [0.057040])
#let gridwidth(ko) = tab((1fr,1fr,1fr,1fr),
  if ko [조건] else [Design], [10 pp], [5 pp], [2.5 pp],
  if ko [통계 대칭] else [S symmetric], [55.01 → 67.61], [52.02 → 62.18], [44.34 → 46.22],
  if ko [통계 비대칭] else [S unrestricted], [44.79 → 44.79], [41.09 → 41.09], [32.03 → 32.05],
  if ko [시장 대칭] else [M symmetric], [$infinity arrow.r infinity$], [$infinity arrow.r infinity$], [$infinity arrow.r infinity$],
  if ko [시장 비대칭] else [M unrestricted], [84.64 → 84.64], [65.26 → 65.26], [48.59 → 57.62])
#let hold(ko) = tab((1fr,auto,auto,auto),
 if ko [상대 / 선두] else [Rivals / lead], if ko [마감] else [Due], if ko [브라이어 차이] else [Brier differences], if ko [고정 규칙 차이] else [Fixed differences],
 [S   AO / X], [03-01], [+0.002604, +0.005092], [+0.000569, +0.001028],
 [S   AO / X], [03-29], [−0.004598, +0.000757], [−0.002719, +0.000476],
 [M   OX / A], [03-01], [−0.004062, −0.015737], [−0.007611, −0.010750],
 [M   OX / A], [03-29], [−0.009800, −0.012218], [−0.001389, −0.003342])
#let costs(ko) = tab((1fr,auto,auto,auto),
 if ko [대칭 구간 쌍] else [Mirrored bands], [A − X], [O − X], if ko [각 구간의 추가 비중] else [Added per band],
 [5–10%, 90–95%], [+0.002218], [−0.005808], [24.13411577%],
 [30–35%, 65–70%], [−0.010021], [+0.003032], [6.95596971%])
#let certs(ko) = tab((1fr,auto,auto,1fr,auto,auto),
 if ko [상대] else [Pair], [$q$], [$lambda$], if ko [상대] else [Pair], [$q$], [$lambda$],
 [AD], [(716487, 434213)], [95.7773%], [AG], [(0, 1)], [$infinity$],
 [AO], [(418987, 580113)], [62.1802%], [DG], [(0, 1)], [$infinity$],
 [DO], [(1, 0)], [85.9422%], [GO], [(1, 0)], [$infinity$])
#let toy(ko) = grid(columns: (0.92fr,1fr), column-gutter: 13pt,
  image("geometry.svg",width: 100%),
  [#tab((auto,1fr,1fr,1fr),
   [$y$], [$L$], [$1$], [$2$],
   [0], [11/144], [13/144], [11/144],
   [1], [161/216], [163/216], [161/216],
   [0], [37/90], [19/45], [37/90],
   [1], [65/72], [65/72], [67/72],
   [0], [107/432], [107/432], [109/432],
   [1], [53/90], [53/90], [26/45])
   #small(if ko [각 행은 한 문항이다. 왼쪽 그림은 공통 양의 배율을 생략했다. 오른쪽 위가 두 명 모두 앞서는 영역이다.] else [Each row is one question. The plot drops a common positive factor. Both rivals win in the upper-right quadrant.])])
