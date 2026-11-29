"""Render Table 2 of the minimal-prime-filters paper. Requires Pillow."""
import json
import math
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parent
record = next(r for r in json.loads((ROOT / 'catalogue.json').read_text('utf8')) if r['id'] == 'minimal-prime-filters')
rings = record['figure']['filters']
primes = sorted({p for row in rings for p in row})
# Draw at 2x. Each dark cell occupies one prime sector in one filter ring.
size, center = 2000, 1000
ink = Image.new('RGB', (size, size), 'white')
draw = ImageDraw.Draw(ink)
def box(radius):
    return (center-radius, center-radius, center+radius, center+radius)
def polar(radius, angle):
    angle = math.radians(angle)
    return center + radius*math.cos(angle), center + radius*math.sin(angle)

for i, row in enumerate(rings):
    r = 216 + i * 70
    for j, prime in enumerate(primes):
        mid = -90 + j * 360 / len(primes)
        start, stop = mid-16.7, mid+16.7
        if prime in row:
            draw.arc(box(r+26), start, stop, fill='#191919', width=48)
            draw.arc(box(r-26), start, stop, fill='#666666', width=3)
        else:
            for k in range(20):
                x,y = polar(r, start + (stop-start)*k/19)
                draw.ellipse((x-1.7,y-1.7,x+1.7,y+1.7),fill='#919191')
for j in range(len(primes)):
    mid = -90 + j * 360 / len(primes)
    draw.line([polar(775,mid),polar(793,mid)],fill='#737373',width=3)
# The link cover is intentionally type-free. Changing its aspect ratio never distorts the plate.
cover=Image.new('RGB',(1200,630),'white')
plate=ink.crop((190,190,1810,1810)).resize((566,566),Image.Resampling.LANCZOS)
cover.paste(plate,((1200-566)//2,(630-566)//2))
cover.save(ROOT/'plenum-preview-v1.jpg',quality=93,optimize=True)
try:
    font=ImageFont.truetype('consola.ttf',54)
except OSError:
    font=ImageFont.truetype('DejaVuSansMono.ttf',54)
for j,prime in enumerate(primes):
    x,y=polar(871,-90 + j * 360 / len(primes))
    draw.text((x,y),str(prime),font=font,anchor='mm',fill='#474747')
ink.resize((1000,1000),Image.Resampling.LANCZOS).save(ROOT/record['figure']['image'],'WEBP',quality=94,method=6)
