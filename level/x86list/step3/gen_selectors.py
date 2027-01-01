import random
sels = []
for idx in range(7):
    for ti in (0,1):
        for rpl in range(4):
            sels.append((idx<<3)|(ti<<2)|rpl)
for idx in (7,8):
    for ti in (0,1):
        for rpl in range(4):
            sels.append((idx<<3)|(ti<<2)|rpl)
rnd = random.Random("step3-selectors")
far = set()
while len(far) < 20:
    idx = rnd.randint(9, 8191)
    ti = rnd.randint(0,1)
    rpl = rnd.randint(0,3)
    far.add((idx<<3)|(ti<<2)|rpl)
sels += sorted(far)
sels = sorted(set(sels))
print(len(sels))
import json
json.dump(sels, open("/tmp/claude-0/s/768440520462/scratchpad/loops/selectors.json","w"))
