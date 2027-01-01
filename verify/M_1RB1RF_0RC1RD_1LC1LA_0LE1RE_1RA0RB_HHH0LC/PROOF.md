# Why `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` never halts

This text gives the argument of the proof to a reader who knows Turing machines and nothing about this project. The proof itself is in Coq.
[SKETCH.md](SKETCH.md) is the reference: it has the exact bounds, the special cases and the names of the lemmas.
"About" marks a number whose smaller terms are left out. A number in brackets, like [\[1\]](#theorems), points to the table at the end.

**The machine**

| reads | A | B | C | D | E | F |
|---|---|---|---|---|---|---|
| 0 | 1RB | 0RC | 1LC | 0LE | 1RA | none |
| 1 | 1RF | 1RD | 1LA | 1RE | 0RB | 0LC |

1RB means: write 1, go right, change to state B.

**The argument at a glance**

1. The only missing entry is state F reading 0. So the machine never halts if there is an endless sequence of tapes, each reached from the one before in at least one step. A computation leads from the blank tape to the first.
2. Most of the time the machine is a **register**: a word of digits that walks right and uses up its value blank by blank.
3. Its value less the gap in front of it stays the same. So the start decides: the register takes the next object into its word and grows, or it ends in the gap and leaves markers or a frozen word.
4. Gaps between markers store numbers, a **row**. Every visit rewrites them by one linear rule, and every fourth visit sends a register on to the next row, which is about four times as large.
5. A stock of **blocks** at the left end drives a whole tower of such rows; one round of it is a **level** k. When a number gets too large, its row sends nothing on any more.
6. At the end one large register reads everything on its right, with a price so far from every border that its exact value is not needed. It ends on the blank tape, the left end makes new blocks, and level k+1 goes the same way.

## 1. Registers
**Digits.** Read the tape to the right of the head as digits: the digit d is d blanks and then `111`. So `111` is 0, `0111` is 1 and `00111` is 2.

**Register.** A register of **size** q is the head in state C on a 1, with `00` on its left and one 0 on its right, followed by the digits

    2,  (one head digit 0 or 1, or none),  q pairs (a,b) with a in {0,1} and b in {0,1,2},  0

and a short ending, which gives its **kind**: KE has none and K1 has a single 1, directly behind the last `111`. In KV the last 0 is missing and the last digit b is written as b blanks and `11`.
Behind the register comes a **gap** of G blanks. To the left of the `00` stands a run of 1s, its **count**.

**Value and price.** The value V says about how many blanks the register can still use up. It is the sum of

- (1 + 2a - b)·4^i over the pairs, with i = q for the first pair and i = 1 for the last, and
- 4^(q+1) if the head digit is 0.

Up to a few times q, a register works in the **range** from 0 to W, with W = 4^(q+1) without a head digit and W = 2·4^(q+1) with one. A register is **fresh** if it has head digit 0 and nearly the largest value, about 8·4^q (for q = 2 it is 112).
The **price** is **Y = V - G + 2**: what the register has left for the things behind its gap.

Kind, size, head digit and this one number are all that the laws ask of a register.

**A real tape.** The whole tape after 230,199 steps; powers count repeated cells and `[1]` is the head.

```
1^156 0 11 0 1^32 0 11 0 [1] 0^8 1^6 0 1^7  0^1740  1^6 0^510 1^6 0^126 1^6 0^30 1^6 0^6 1^12 0 11
two numbers (section 3)  blanks, end word   gap     what an earlier register left: a train
                         of a dead KE
```

The groups of six 1s are **markers**. Markers with gaps that shrink by a factor of about four are a **train**; the word behind its last gap, here `1^12 0 11`, is its **end word**.

## 2. The laws
**Law 1, a round** [\[1\]](#theorems). In one round the head runs over the word and back. The register then stands three cells further right, its count is 3 larger,
and **the price has not changed**. Reason: a round changes the digits so that their sum either grows by one or falls by three. In the first case the word is one cell longer, and V and G both lose 4: the last digit b, with the weight -4, grows by one.
In the second case it is three cells shorter, and V and G stay the same. On average a round costs 3 blanks. So after N blanks its count is about N.

So the price decides at the start what will happen. If it is positive, the register reaches the end of its gap and meets the next object (law 2). If it is below about -5q, the value runs out first (law 3).
Between the two borders it depends on the digits. This stretch is tiny beside 4^q, and the proof shows each time that the price is not in it.

**Law 2, a contact** [\[2\]](#theorems). A register with a positive price Y meets an object, and behind the object is a gap of h blanks. The object becomes part of the word:

| object | register before | new size | new price |
|---|---|---|---|
| a marker `1^6` | KE, or K1 with even Y | q+1 (same kind) | 4Y - 2 - h |
| the end word `1^6 0 1^7` | KE, Y mod 4 not 3 | q+2 (kind K1) | 16Y - 14 - h |
| the end word `1^12 0 11` | KE, Y mod 4 not 3 | q+3 (kind KV) | 64Y - 46 - h |
| the end word `1^12 0 11` | K1 with a head digit, even Y | q+3 (kind KE, no head digit) | 256·4^q - 32Y + 18 - h |
| a frozen KE of any size f, which wakes and dies (law 3) | KE without a head digit | q, with a head digit | 8·4^q + 2 - 2Y - h |
| the same | KE with a head digit | q+1, without a head digit | 16·4^q + 2 - 2Y - h |

Reason: read from the right, the digits have the weights -4, 8, -16, 32, ..., each -2 times the one before. So every new digit at the low end multiplies the value by -2. A marker is two digits 0 and gives the factor 4. In the last three lines the number of new digits is odd, so the register is **reflected**: the factor is negative, a high price becomes a low one, and a head digit is used up or a new one appears.
In the last two lines the first marker of the train that the woken word leaves is already taken, so h = 6L(f-1), with L from law 3.
At a marker, a K1 with odd Y gets a price that is 24 larger than in the table. So behind a marker with an even gap its price is even.

**A worked example.** Put a register KE with the head digit 0 and the single pair (0,1) in front of 10 blanks, a marker and 40 blanks. The size is 1, so V = (1+0-1)·4 + 16 = 16.

| steps | digits | V | G | Y |
|---|---|---|---|---|
| 0 | 2, 0, (0,1), 0 | 0 + 16 = 16 | 10 | 8 |
| 135 | 2, 0, (0,2), 0 | -4 + 16 = 12 | 6 | 8 |
| 288 | 2, 1, (1,1), 0 | 8 + 0 = 8 | 2 | 8 |
| 288, read with the marker | 2, 1, (1,1), (0,2), 0 | 32 - 4 = 28 | 40 | -10 |

In the third line the register has come to the marker. The two blanks that are left and the marker are the digits 2 and 0.
So the last 0 of the word and the new 2 form the pair (0,2), and the new 0 ends the word, without a step of the machine.
Law 2 gives the same price: 4·8 - 2 - 40 = -10.

**Law 3, running out** [\[3\]](#theorems). A register whose value runs out in its gap ends there, if the gap is long enough. The head then stands where the register stood, followed by blanks, what the register leaves, and the rest of the gap.

- *Without a head digit* it stops and leaves its word: it **freezes**. If its value was at least 8q+4 at the start, which is always so here, this word depends only on q and the kind. Apart from its first 1s it is again a register, of size q-1.
- *With a head digit* it **loses a size**: it leaves its count on the left and becomes a fresh register of size q-1 in front of the rest of the gap, about -Y blanks. This goes on down to size 0 (for a KV 1): it **dies**. The head comes back from the left and turns each count that it finds there into a gap in front of six 1s.
  The result is a train of q markers with the gaps 6L(q-1), ..., 6L(1), 6L(0), where **L(i) = 1 + 4 + ... + 4^i**, and the end word `1^6 0 1^7` for KE, `1^12 0 11` for K1 and `1^3 0 1^6` for KV.

A fresh register of size q dies in about 8·(4^q + 4^(q-1) + ... + 1) blanks, or (32/3)·4^q. This is the **toll** of size q.

When a later register meets a frozen word of size q, the word **wakes**: after one round it is a fresh register of size q-1. The gap behind the word decides what happens then.

- *The gap is longer than the toll of the woken register:* it dies as above. This leaves a train of q markers: q-1 from the death, and one in front, made of the first 1s of the word. **The later register goes on** in front of this train.
- *The gap is shorter than the value of the woken register:* its price is positive, so **the woken one goes on** to the next object. The later register waits on its left until the head comes back.

Between the two lengths it first loses some sizes and then goes on.

**Law 4, a train** [\[4\]](#theorems). A register KE or K1 with a head digit and an even price Y, in front of a train of q markers, passes all its markers if **15·Y ≥ 8·4^q** (in Coq for q ≥ 7 and a register of size at most q+3). Then it meets the end word by law 2.
Reason: a marker with the gap 6L(i) = 2·4^(i+1) - 2 behind it changes Y to 4Y - 2·4^(i+1).
A border c·4^(i+1) in front of i+1 markers goes to c·4^i in front of the i that are left if 4c - 2 = c/4, so c = 8/15. The distance from the border is multiplied by 4 each time, so a price above it stays above, and one well below it soon falls under 0.

## 3. Numbers on the tape: rows
A **row** of size P stores numbers. Put X = 4^P. A number r is stored as a gap of c - 3r blanks behind a marker, with c about 32X.
A **visit** is one trip of the head into the row and back. Visits are numbered from 0, and the **date** of the row is the number of visits made so far, so visit u is made at date u.

**A small row on the real machine.** Here P = 2, X = 16 and c = 486. We start it by hand at date 1. The bar `|` is not on the tape; what stands behind it is the **slot**, and F is a frozen KE of size 8.

```
date 1   |  1^6 0^2000000
date 2   1^6 0^465             |  1^6 0^126 1^6 0^30 1^6 0^6 1^12 0 11   0^1999384
date 3   1^6 0^441             |  1^6 0^170483                           F 0^1829100
date 4   1^6 0^393 1^6 0^249   |  1^6 0^126 1^6 0^30 1^6 0^6 1^12 0 11   0^170155 F 0^1829100
```

Each visitor is a K1 of size 3 with the head digit 0 and three pairs (0,1), so V = 256. It starts 281, 289 and 305 blanks in front of the row, loses a size on the way, and comes as a fresh register of size 2 with the prices 105, 97 and 81.
In front of the bar stand numbers: 465 = c - 3·7, 441 = c - 3·15, 393 = c - 3·31 and 249 = c - 3·79.

**Law 5, a visit rewrites the numbers** [\[5\]](#theorems). The **number** r of a visitor is what its price lacks from a constant of the row: the price is 8X - 3P - 10 - r, here 112 - r. Visit u brings a number r(u,0), here 7, 15 and 31 in the visits 1, 2 and 3.
At date u the row holds ⌊u/2⌋ numbers, those of the visit before: r(u-1,0), r(u-1,1), and so on. Visit u puts in their place

    r(u,j+1) = 4·r(u,j) - 3·r(u-1,j).

Reason: a fresh register of size P and kind K1 comes to a marker with r = r(u,j), so its price is about 8X - r. Behind the marker is the gap of the old number r' = r(u-1,j).
By law 2 its new price is 4·(8X - r) - (32X - 3r') = -(4r - 3r'). This is negative, so it loses the size that it has just gained, and comes to the next marker as the same fresh register with the number 4r - 3r'.
Since the marker it has used up its value 4·(8X - r) and the last r blanks or so before it, so its count is about 32X - 3r. At the end of the visit this count becomes the new gap: r is written in the place of r'.

Call **x** the number with which the register comes to the slot: x = r(u,⌊u/2⌋). In the example x is 7, then 4·15 - 3·7 = 39, then 4·31 - 3·15 = 79.
If the numbers r(u,0) grow by a factor f with every date, all numbers are a product, up to one constant:
**a factor f for each date and a factor 4 - 3/f = (4f-3)/f for each place**.

**Law 6, what a visit does at the slot** [\[6\]](#theorems). The date alone says what stands in the slot, and the visit does one of three things, in turn:

| date | in the slot | the register | in the slot afterwards |
|---|---|---|---|
| odd | a marker and a wide gap, perhaps with a frozen word behind it | takes the marker and dies in the gap. This adds one number to the row | a train of P+1 markers in front of the rest of the gap |
| 2 mod 4 | the train, no frozen word | passes the train and freezes behind it | a marker, a wide gap and the frozen word |
| 0 mod 4 | the train and the frozen word | passes the train, wakes the word and leaves the row at its far end | a marker and a wide gap |

Date 0 is special: the row is then a single train, and its first visitor passes this train and stops. From date 12 on, the register that leaves the row is a visitor of the next row; for the dates 4 and 8 see step 2 in section 5.

*Passing the train* is called a **merge**. The register is fresh and has a price of about 8X - x, which the first marker makes even. By law 4 it passes the P+1 markers if 15·(8X - x) ≥ 8·4^(P+1) = 32X, that is **x ≤ (88/15)·X**.
Behind them it has size 2P+1 and about 4X times this price, less the border. By the last line of the table in law 2 it then is a KE of size 2P+4 without a head digit. Its value is about 128X·x + 273X².

*Waking the word.* The frozen word and the register that wakes it both have the size S = 2P+4. Let x' be the x of the merge that froze the word. That register used up its value, so it left a gap of about 128X·x' + 273X² blanks, and the new one comes to the word with the price **y = 128X·(x - x')**, about.
It is reflected and has the price 6·4^S - 2y in front of S-1 more markers. By law 4 it passes them if y ≤ (44/15)·4^S. Since 4^S = 256X², this says x - x' ≤ (88/15)·X, as for the merge. At the far end it is a K1 of size 2S+1 = 4P+9.
The next row has size P' = 4P+8. A K1 of size P'+1 that loses a size is just the fresh register that visits it. So four visits of a row make one visit of the next.
Over four dates and two places the numbers grow by f' = f⁴·((4f-3)/f)² = (f·(4f-3))². This is the factor of the next row.

*In the small row* visit 4 does this. With r = 43 it starts 317 blanks in front of the row, and x = 4·79 - 3·79 = 79. The bound (88/15)·X is 93.9, and x' was 39. The register passes the train and comes to F with V = 252,172 and G = 170,151, so y = 82,023; the formula gives 128·16·40 = 81,920.

**Law 7, too large a number** [\[7\]](#theorems). The number x grows with every date and can become too large for law 6. The proof gives each date a bound for x:

- At an even date a register merges at the slot, and the bound is (88/15)·X (law 6). This includes the dates divisible by 4, when the row makes a visit of the next one. Up to this bound the visit succeeds, and the gap that it leaves is long enough for the next date.
- At an odd date the register dies in the slot, and the bound is a little below 8·X.

The first date with x above its bound is the **cut** of the row; if the level ends for this row before that, the cut is its last date. Before the cut every x is within its bound.
The proof also uses a lower mark, the **ceiling**, about X/4. From one date to the next x grows by 50 times or more, and the toll below is at most 50 ceilings. So before the cut only the last x can be above the ceiling, and then the row is above its toll at the cut.
If the level does not end for the row at the cut, there are two cases:

- If x is at least the toll, about (32/3)·X, the register dies in front of the slot and leaves a train there. The slot is not touched any more. A later visit has larger numbers, so it dies earlier and leaves one more train.
- If x is below the toll, there is one visit of a new form, and only one, because the next x is above the toll.
  Whatever it does, it leaves one kind of list: trains, each behind a few markers and with its own gap, and at the end perhaps one or two frozen words.

**Reading a row for good** [\[8\]](#theorems). A large register that walks over a whole row takes all its markers and its slot into its word, by law 2.
The lists of law 7 do not harm it: a reader of size q meets no gap longer than 64·4^(q - q/64 - 20) there, which is tiny beside W. So its price, as a fraction of W, hardly changes.

## 4. A level
**The tape of level k.** From left to right stand the words that earlier levels have left at the left end, the blocks, the trail as runs of 1s, the head, and then

- the **root**, a row of size 8p+16, where p = 23·L(k-1) + 4,
- k-4 more rows **above** it, that is further right, each of size 4P+8 if the one before has size P (at level 3 the root is itself the contact row),
- the **contact row**, the next row of this sequence; call its size T,
- the start of one more row, and the **suffix**, which earlier levels left: a train or a frozen register. Its size is the number of its markers or pairs, up to a small constant.

**Blocks.** At the start of a level there is a row of gaps, with a frozen KE of size p+1 behind each. A fresh KE of size p wakes the first of them. By the second case of law 3 the woken one goes on: it is again a fresh KE of size p, and it wakes the next. Each waker stays on the left side as a **block**. By law 2 it is reflected, so it has p+1 pairs and no head digit.
For p = 2 and a register with the count 2 and 60 blanks in front of it:

```
1^65 00 1^3 0 1^3 0 1^3 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0   1^2 00 [1] ...
count   1     1     1     0     0     0     0     0       count and head of the new register
```

On the left side of the head a digit d is d+2 ones and a 0. So a block has a digit 1, then p+1 pairs, here (1,1), (0,0) and (0,0), and the last 0. The register that crosses is always the same, so the gap alone fixes the value of the block.
When the head comes back and finds a much wider gap in front of the block, the block is a register again: a KE of size p+1 without a head digit.

**The trail.** The blocks feed one more row, which stands between them and the root. We call it the **trail**; its size is 2p+2.

```
old words   block ... block block   1^n1 0 11 0 1^n2 0 11 0 ... 1^nj 0 11 0   [head]   slot of the trail   root   ...
```

When the head comes back to the left, 1^n1 becomes the gap in front of the first marker; the other runs are the numbers of the trail. Two blocks make one visit:

```
head is back      block   block     0^(n1-2)             1^6 0^.. 1^6 0^..   slot
block 1 freezes   block   0^..   F  0^..                 1^6 0^.. 1^6 0^..   slot
block 2 wakes F   1s      [register of size 2p+3]  0^..  1^6 0^.. 1^6 0^..   slot
```

F has the size p+1. By law 6 with S = p+1 a K1 of size 2S+1 = 2p+3 comes out, a visitor of a row of size 2p+2. The next row has the size 4·(2p+2) + 8 = 8p+16, and this is the root.
Each block has a gap about 16 times as wide as the one before. So the numbers of the trail grow by f = 16² = 256 with each visit, and those of the root by (f·(4f-3))² = (256·1021)², just below 2^36.

Four visits of the trail make one visit of the root. This is a **turn** of the level; it uses eight blocks.
By law 5 the numbers at its slot in the four visits of a turn are

    z,  1021·z,  256·1021·z,  256·1021²·z.

Put X = 4^(2p+2), the X of the trail. The first and the third visit only have to reach the marker, which needs a number below about 8X. The second and the fourth also have to pass the train, which needs at most (88/15)·X (law 6).
So if the fourth visit succeeds, all four do, and z alone decides. The first turn that fails is the **last turn** [\[9\]](#theorems).

**Before the last turn.** This is the tape of level 5 when the other rows have had all their visits. The register is on its way to visit 214 of the root, the last one; the next turn fails. The dates, the cuts and the numbers of blocks and of stored numbers are calculated from Coq's definitions; no theorem states them:

```
old words      left by earlier levels, at the left end of the used tape
blocks         221 are left of 1,957
trail          432 numbers, one for every two visits after the first four
register       of size 62,793, and a gap behind it
root           size    62,792   date 214   104 numbers up to its cut, 209
one more row   size   251,176   date  50    24 numbers up to its cut, 49
contact row    size 1,004,712   date  10     5 numbers
new row        size 4,018,856   just begun
suffix         size between 6,978,055 and 8,037,696
```

**The end of a level** [\[10\]](#theorems). A little later the last register has read all of this.

The condition **END(k)** says that the machine is at this moment of level k. It has two parts, with T' for the contact row of level k+1:

- the size of the register is between about T' and 2T', and its price is at least a small fixed fraction of W (2^-31, proved in Coq) away from 0, from W/2 and from W,
- the old words are fixed by k, and the used tape on the left is not longer than a bound.

Why W/2? No law fails there. But near W/2 the digits decide whether the head digit is 0 or 1 when the register arrives. The proof carries this digit along, so it keeps away from W/2 too.

For k = 4, 8, ... END(k) speaks of an earlier moment: this register is still a frozen word, and the rows are not read yet. END(k) says that the word, once it is woken, reads everything and arrives with this size and price.

**Theorem** [\[11\]](#theorems). *From END(k) the machine reaches END(k+1) in at least one step, for every k ≥ 3.*

Coq computes the run from the blank tape to level 3, and the laws lead from there to END(3). So the machine never halts.

**The cut of the root comes no later than the last turn** [\[12\]](#theorems). The first numbers of the trail and of the root both come from the first two blocks, by nearly fixed factors. So the root starts behind by nearly the same amount at every level: at level 5 it is about 29 bits (calculated) further below its ceiling than the trail is below its own limit, and never more than 36 (proved).
From turn to turn both grow by about 2^36. But x in the root also moves on by one place at every second date, a factor of about 4, so the root gains one bit with each date. At level 5 its cut is 209 and the last turn is at date 214.
A row with the cut C makes ⌊(C-9)/4⌋ visits of the next row, whose cut is at most this number. So the cuts fall by a factor of about 4 from row to row, and the contact row always gets ten visits.

## 5. From the end of one level to the end of the next
We start from END(k) and write n = k+1. **From here on p, T and the rows are those of level n**, unless the text says "old".

**Step 1, the end of the old level** [\[16\]](#theorems). The register freezes or dies on the blank tape, and what it leaves is the new suffix (law 3). The head runs back to the left end and makes the blocks there. The next level then starts on this tape:

```
old words   blocks   trail (runs of 1s)   [1] 0^8 1^6 0 1^7   wide gap   suffix
```

**The old words** give a register each time the head comes back to them. In this step it is in turn a K1 of size s and one of size s+1, with s = (p-3)/2. Each pair of them is a **trip**; the first is trip 0. This is the tape of level 3 at three moments. Here s = 242, p = 487, U = 16^242, and F is a frozen KE of size p+1.

```
after trip 1     old words   0^273.1U   F  gap 0  F   wide gap   suffix
after trip 119   old words   0^206.2U   F  gap 118  F  gap 117  F ... F  gap 1  F  gap 0  F   wide gap   suffix
the blocks       old words   big block   block 118   ...   block 0   [head]   train   wide gap   suffix
```

- *A trip.* At the left end stands a wide gap. The register of size s dies in it, and then a train of s+1 markers stands there. The one of size s+1 passes this train and freezes behind it, as in law 6. This is a new F. Its count becomes the next wide gap.
- *The prices.* Put N = 4^s, so U = N². Let t be the price of the register of size s+1 at the first marker of the train. Behind this marker is a gap of 8N, so the price becomes 4t - 8N. This is below 0, so the register loses the size that it has just gained, and that adds 32N: it is fresh, with the price 24N + 4t, and s markers are left.
  Behind them it freezes, and by law 6 with P = s and x = -t it leaves a wide gap of about 273N² - 128N·t blanks. The gap between two F is the difference of two wide gaps, 128N times the change of t.
- *The factor 16.* Between two trips each of the two registers takes one marker, and behind it a gap that is the count of the other. Let v be the price of the smaller one there; then its count is 8N + 3v, and that of the larger one is 32N + 3t (law 5). So the next prices are t' = 4t + 32N - (8N + 3v) and v' = 4v + 8N - (32N + 3t').
  This gives v' + 4t' = v + 4t: **the sum v + 4t never changes**. In Coq it is exactly 8N + 80a + 26 with a = L(n-2). So t' = 16t - 240a - 78. It starts with 40a + 19 at trip 0. So t - (16a + 5.2) grows by the factor 16 with each trip, and so do the gaps.
- *The last trip.* From t = (32/15)·N on the register passes all s+1 markers by law 4 and loses no size, and the trips are over. At the last trip t is about N/2 for odd n: at level 3 it is 0.52N at trip 119, and the gaps 117 and 118 are 3.9U and 62.7U wide.
  For even n it is about 2N: 2.02N at level 4. This register takes two markers before it loses a size, and then it freezes like all others.
- *Blocks.* The next register passes the whole train and comes to the first F with a positive price. It has p+2 pairs and no head digit, and by law 2 it gets one. Its word stays there as the **big block**, and the woken F crosses the other gaps, the widest first, and leaves a block at each. Behind the last one it dies.

So level n starts with one block for each gap between two F. These are 92·L(n-3) + 27 - ⌊(n-3)/2⌋, which is 119 at level 3 and 487 at level 4, and one fewer if the level before was divisible by 4 (step 7).

**Step 2, the rows are built** [\[18\]](#theorems). At the start there are no rows, only the wide gap and the suffix. The first blocks send a few registers into this gap to die. The last one leaves a single train: the root at date 0.

Every row then makes the next one in the same way. The register that leaves it decides:

| visit of the row | the register that leaves it |
|---|---|
| 4 | finds only the gap, and dies there |
| 8 | goes over what the first one has left, and leaves a single train: the next row at date 0 |
| 12, 16, 20, ... | makes the visits 0, 1, 2, ... of the next row |

When all rows are there, the next register that leaves the last one reads the suffix, and with what it leaves the contact row begins.

*The sizes fit again* [\[19\]](#theorems). The contact row of level n has the size T = 16·(old T) + 32·4^(n-3) + 40, and the suffix from step 1 has between about T and 2T. The two registers that have just read it add their own sizes, so now it has between 7T - 7p and 8T.

**Step 3, the rows get their last visits** [\[13\]](#theorems). Steps 2 and 3 are one induction in Coq, over the life of a row from its date 0 to its last date m. The claim: this row and all rows above it get all their visits,
the contact row does not change after its tenth visit, and a register from below can then read the rows up to the contact row and gets at most m·(P+4) pairs longer.

In each row law 6 applies up to the cut, and law 7 at the cut. All visits that the row makes of the next one come before its cut, and for these the claim holds in the next row. At the root the claim leads to the last turn.

**Step 4, the last turn** [\[14\]](#theorems). One of the four visits of the trail in this turn fails, because its number is too large (section 4). It leaves a list of law 7 at the slot of the trail. The blocks go on in twos, until one or two remain.
Each of these late visits brings numbers 256 = 4^4 times as large as the one before, so it dies about four places earlier. It leaves a train of 2p+3 markers there:

```
after the failed visit   old words  big block  blocks  [head]  numbers                                 list  root ...
after one late visit     old words  big block  blocks  [head]  numbers  train  old numbers             list  root ...
```

At the end only a few markers are left in front of the first train. Let h be the gap behind the first of them. All from the second one to the root is the **tail**. A later register reads it like a row, and each late visit has made it 2p+5 pairs longer.
So its reader has more than T pairs when it comes to the root.

**Step 5, who reads the tail** [\[17\]](#theorems). Each visit uses two blocks, so their number at the start decides how many are left. There are four cases and three readers:

| n mod 4 | blocks at the start | left | who reads the tail |
|---|---|---|---|
| 1 | odd, one is missing (step 7) | 1 | the big block |
| 2 | even | 2 | the starter |
| 3 | odd | 1 | the big block |
| 0 | odd | 1 | the child, a frozen word that the starter wakes |

The head finds these words from right to left: first the blocks (KE of size p+1, no head digit), then the **big block** of step 1 (KE of size p+2, head digit 0), and then the old words. They give the **starter**, a K1 of size 2p+5 with the head digit 0.
The starter is the register of size s+1 of the next level, where s is 2p+4. For odd n it comes only after the end of the level, and dies in a wide gap.

*n = 1 or 3 mod 4.* The block freezes as an F. The big block wakes it, and F dies, because the gap behind it is long (law 3, first case). Then the big block goes on over what F has left, and over the first marker:

```
head is back            old words   big block   block                            0^..   1^6 0^h   tail
the block freezes       old words   big block   0^..   F                         0^..   1^6 0^h   tail
F wakes and dies        old words   1s  [big block]   train of p+1 markers       0^..   1^6 0^h   tail
the big block goes on   old words   1s  [K1 of size 2p+6, no head digit]                          tail
```

*n = 0 mod 4.* The same happens, but now the price of the big block behind the first marker is a little below 0. So it freezes in the gap h, as a word F', and g blanks of h are left. The starter wakes F':

```
first three lines as above
the big block freezes   old words   0^..   F'                                             0^g   tail
the starter wakes F'    old words   1s  [starter]   [K1 of size 2p+4, head digit 0]       0^g   tail
```

The woken word is here two sizes smaller. Its gap g is short, so it reads the tail, and the starter waits (law 3, second case). We call the woken one the **child** and the starter its **parent**.

*n = 2 mod 4.* The two blocks make one more visit. Its number is so large that the register dies in front of the first marker. The big block finds no F and dies too, in front of this train. The starter reads both trains, the first marker and the tail:

```
head is back            old words   big block   block   block                     0^..                         1^6 0^h   tail
the last visit dies     old words   big block   0^..                             train of 2p+3 markers  0^..  1^6 0^h   tail
the big block dies      old words   0^..        train of p+2 markers   0^..      train of 2p+3 markers  0^..  1^6 0^h   tail
the starter comes       old words   1s  [starter]   0^..   train   0^..          train                  0^..  1^6 0^h   tail
```

*The three prices.* Put D = 4^(2p+6), and let N and t be those of the last trip in step 1.

| reader | range W | its price | where the price comes from |
|---|---|---|---|
| big block, behind the first marker | 4D | 2.53D at level 5; for odd n between 2.37D and 3D | (3.87 - 1.7·t/N)·D, less 0.36D for the gap behind F and less h, about 0.12D. For odd n, t/N is 1/2 |
| starter, in front of the two trains | 2D | about (22/15)·D, always between (4/3)·D and (5/3)·D | the old words make it by waking a word as in law 6, with S = p+2 and y near 0: 6·4^S less the border (8/15)·4^(S-1), times 4^(S-1) for the train, times 16 for the end word |
| child, in front of the tail | D/2 | D/2 - g; 0.46D at level 4 | it is fresh, and g is what the big block lacks. For even n, t/N is 2, so the terms in the first line nearly cancel: -0.04D at level 4, and always between -D/20 and -D/8192 |

The first line in short: the last trip leaves the wide gap V = 273N² - 128N·t. The next register meets the first F with the price 16V - V. Two reflections (factor 4) and p+3 more pairs make 60V·4^(p+3) = (4 - 1.9·t/N)·D of it, and the border of law 4 and the last gap between two F correct this to 3.87 and 1.7.

The decimal numbers are calculated from Coq's exact formulas for levels 3 to 7. Only the bounds ("always", "between") are proved, for every level.
Coq also shows for every n that the price of the reader is a fixed fraction of W away from 0, W/2 and W.

**Step 6, the way back** [\[15\]](#theorems). The register reads the tail, the root, the rows and the contact row (law 2). It has more than T pairs in front of the root and more than 2T in front of the contact row. The contact row gives 7T more: T from a train, 2T from a frozen word, and 4T from the first train of the row behind it. So it has between 9T and 20T+26 pairs.
Last it reads the suffix, which gives between 7T and 8T, and only blanks are left. So it has between 16T and about 28T pairs. This is END(n): its bounds T' and 2T' are about 16T and 32T.
Its exact price is not needed: a reading multiplies W and the distances from 0, W/2 and W by the same factor, and what comes off is small.

**Step 7, the start after a child** [\[20\]](#theorems). If n is divisible by 4, the child ends on the blank tape and leaves the new suffix. The head comes back to the parent, which has waited and now has a wide gap in front of it. It takes one more pair and dies.
Then the trips of the next level begin as usual, but the train of the parent stands close behind. The first register that should freeze as an F reads this train too and freezes behind it, as a much longer word:

```
the child has ended     old words   1s  [parent]   wide gap   suffix
the parent is dead      old words   0^..   train of 2p+6 markers   wide gap   suffix
after trip 0            old words   0^..   long frozen K1   wide gap   suffix
after trip 1            old words   0^..   F   gap   long frozen K1   wide gap   suffix
```

The last register of step 1 dies in the gap behind this F, so this gap gives no block, and the level has one block fewer.

## 6. Theorems <a id="theorems"></a>
Names are written `MODULE.THEOREM`. Each name links to its place in the proof.

| | what | theorem |
|---|---|---|
| 1 | a round; the blanks it uses; the same by value | [`register_head.round_hd`](proof/register_head.v#L50), [`start_train_cross.jump_word`](proof/start_train_cross.v#L23), [`raw_register.eats`](proof/raw_register.v#L46) |
| 2 | the 15 contacts; a marker; a frozen word (`wakes_frozen` gives both lines of the table, with and without a head digit) | [`reading_table.reads`](proof/reading_table.v#L15), [`raw_table.read_raw`](proof/raw_table.v#L242), [`visit_landing.contact`](proof/visit_landing.v#L40), [`frozen_contact_table.contact`](proof/frozen_contact_table.v#L16), [`wake_frozen.wakes_frozen`](proof/wake_frozen.v#L13), [`suffix_cross.cross_frozen`](proof/suffix_cross.v#L56) |
| 3 | losing a size; the end in a gap; what it leaves; waking | [`fall_free.lose_size`](proof/fall_free.v#L81), [`register_end.gap_end`](proof/register_end.v#L77), [`register_end.leftBy`](proof/register_end.v#L23), [`frozen_word.woken`](proof/frozen_word.v#L35), [`frozen_word.first_life`](proof/frozen_word.v#L55) |
| 4 | a register passes a train | [`reading_step.exact_train`](proof/reading_step.v#L142), [`fall_train.marks`](proof/fall_train.v#L41), [`fall_train.fall_word`](proof/fall_train.v#L51), [`fall_train.long_ample`](proof/fall_train.v#L23), [`fall_train.long_fall`](proof/fall_train.v#L64) |
| 5 | the numbers; a visit writes them | [`row_ledger.advance_marker`](proof/row_ledger.v#L23), [`row_merge.row_passes`](proof/row_merge.v#L20) |
| 6 | the slot; a merge; the price y; waking F | [`visit_step.nextSlot`](proof/visit_step.v#L69), [`slot_edge.row_next`](proof/slot_edge.v#L13), [`merge_full.full_merge`](proof/merge_full.v#L13), [`merge_fee.hit_range`](proof/merge_fee.v#L40), [`child_lives.leaves_child`](proof/child_lives.v#L61) |
| 7 | the slot at the cut; the visit of a new form and its list; why x is not at a border | [`stack_tower.to_deadline`](proof/stack_tower.v#L236), [`slot_edge.fourCalls`](proof/slot_edge.v#L47), [`stack_rows.unpaid_turn`](proof/stack_tower.v#L157), [`strip_scan.stops`](proof/stop_opening.v#L51), [`slot_clear_numbers.borders`](proof/slot_clear.v#L33) |
| 8 | reading for good | [`slot_two_words.read_list`](proof/slot_two_words.v#L120) |
| 9 | a block is a register again; the numbers of the trail and their factors; the visits of a turn, and which one fails | [`list_read.list_ends`](proof/list_read.v#L140), [`token_window.rem_exact`](proof/token_window.v#L48), [`token_window.remT_f`](proof/token_window.v#L51), [`token_formula.remT_re`](proof/token_formula.v#L30), [`trail_turn.trail_turn`](proof/trail_turn.v#L84), [`pair_three.three_pairs`](proof/pair_three.v#L114), [`pair_place.turn_contacts`](proof/token_balance.v#L62), [`stop_price.turn_cases`](proof/stop_price.v#L32) |
| 10 | the end of a level; the size of its register | [`contact_over.at_level`](proof/contact_over.v#L96), [`contact_height.endWin`](proof/contact_height.v#L58) |
| 11 | the step, the start, the conclusion | [`lin3ybc_final.next`](proof/lin3ybc_final.v#L14), [`start_run.blank_start3`](proof/start_run.v#L29), [`level_three.level3_end`](proof/level_three.v#L62), [`lin3ybc_final.never_halts`](proof/lin3ybc_final.v#L27) |
| 12 | the cuts of all rows; the cut of the root and the last turn | [`cut_table.calendar`](proof/cut_table.v#L105), [`cut_root.root_dates`](proof/cut_table.v#L15) |
| 13 | the induction over the rows | [`stack_tower.life`](proof/stack_tower.v#L424) |
| 14 | the last turn; a visit of the trail that fails | [`stop_last.last_visit`](proof/stop_last.v#L76), [`merge_short.slot_read`](proof/merge_short.v#L149) |
| 15 | back over all rows; the suffix | [`root_return.over_contact`](proof/root_return.v#L24), [`contact_over.over_suffix`](proof/contact_over.v#L66) |
| 16 | the end on blank tape; the trips and their prices; the new blocks | [`register_end.blank_end`](proof/register_end.v#L88), [`rear_enter.enter`](proof/rear_enter.v#L37), [`counter_pass.trips`](proof/counter_pass.v#L152), [`register_late.visitY_15`](proof/register_late.v#L28), [`counter_pass_even.pair_shift`](proof/counter_pass.v#L202), [`counter_visit_gap.visit_free`](proof/counter_visit_gap.v#L38), [`counter_last_visit.last_takes`](proof/counter_last_visit.v#L132), [`counter_last_visit.stop_real`](proof/counter_last_visit.v#L166), [`level_death.at_death`](proof/level_death.v#L61), [`list_read.list_push`](proof/list_read.v#L93), [`list_read.visit_loop`](proof/list_read.v#L159) |
| 17 | how many blocks are left; the big block, its price, and F'; the starter; the child | [`level_kind.left_count`](proof/level_kind.v#L91), [`level_wake.wake_join`](proof/level_wake.v#L65), [`gap_level_ratio.level_ratio`](proof/gap_level_ratio.v#L17), [`level_wake.EB_join`](proof/level_wake.v#L121), [`wake_level_count.landing_law`](proof/wake_level_end.v#L102), [`pinch_register.pinch_law`](proof/pinch_register.v#L53), [`level_kind.child_entry`](proof/level_kind.v#L101) |
| 18 | the root at date 0; from there to the last turn | [`opening_root.late_opening`](proof/opening_root.v#L67), [`visit_loose_row.loose_exit`](proof/visit_loose_row.v#L20), [`stack_tower.to_last`](proof/stack_tower.v#L455), [`stack_tower.atLast`](proof/stack_tower.v#L451) |
| 19 | the size of the suffix | [`contact_over.history`](proof/contact_over.v#L80), [`contact_height.tailWidth`](proof/contact_height.v#L55) |
| 20 | the parent dies; the first trips after it; the end of a child | [`parent_dies.parent_dies`](proof/parent_dies.v#L35), [`line_gap.start_gap`](proof/line_gap.v#L36), [`level_child_end.child_end`](proof/level_child_end.v#L52) |
