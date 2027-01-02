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

1. The only missing entry is state F reading 0. So the machine never halts if there is an endless sequence of tapes, each reached from the one before in at least one step.
2. Most of the time the machine is a **register**: a word of digits that walks right and uses up its value blank by blank.
3. Its value less the gap in front of it stays the same. So the start decides: the register takes the next object into its word and grows, or it ends in the gap and leaves markers or a frozen word.
4. Gaps between markers store numbers, a **row**. Every visit rewrites them by one linear rule, and every fourth visit sends a register on to the next row, which is about four times as large.
5. A stock of **blocks** at the left end drives a whole tower of such rows. Two blocks make one visit of the first row, the **trail**. When a number gets too large, its row sends nothing on any more.
6. One round of this is a **level** k. When the blocks are used up, one large register reads everything on its right, with a price so far from every border that its exact value is not needed. It ends on the blank tape, the left end makes new blocks, and level k+1 goes the same way.
7. The blank tape is the start of level 2. So one step, from the start of a level to the start of the next, is the whole proof.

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

For the table of contacts it suffices to know the kind, the size, whether there is a head digit and this one number.

**A real tape.** The whole tape after 230,199 steps; powers count repeated cells and `[1]` is the head.

```
1^156 0 11 0 1^32 0 11 0 [1] 0^8 1^6 0 1^7  0^1740  1^6 0^510 1^6 0^126 1^6 0^30 1^6 0^6 1^12 0 11
two numbers (section 3)  blanks, end word   gap     what an earlier register left: a train
                         of a dead KE
```

The groups of six 1s are **markers**. Markers with gaps that shrink by a factor of about four are a **train**; the word behind its last gap, here `1^12 0 11`, is its **end word**.

## 2. The laws
**Law 1, a round** [\[1\]](#theorems). In one round the head runs over the word and back. The register then stands three cells further right, its count is 3 larger,
and **the price has not changed**. A round changes the digits so that their sum either grows by one or falls by three. In the first case the word is one cell longer, and V and G both lose 4. Without a carry the last digit b, with weight −4, grows by one. A carry redistributes the digits with the same net change.
In the second case it is three cells shorter, and V and G stay the same. On average a round costs 3 blanks. So after N blanks its count is about N.

So the price decides at the start what will happen. If it is positive, the register reaches the end of its gap and meets the next object (law 2). If it is below about -5q, the value runs out first (law 3).
Between the two borders it depends on the digits. This stretch is tiny beside 4^q, and the proof shows each time that the price is not in it.

**Law 2, a contact** [\[2\]](#theorems). A register with a positive price Y meets an object, and behind the object is a gap of h blanks. The object becomes part of the word:

| object | register before | new size | new price |
|---|---|---|---|
| a marker `1^6` | KE, or K1 with even Y | q+1 (same kind) | 4Y - 2 - h |
| the end word `1^6 0 1^7` | KE, Y divisible by 4 | q+2 (kind K1) | 16Y - 14 - h |
| the end word `1^12 0 11` | KE, Y divisible by 4 | q+3 (kind KV) | 64Y - 46 - h |
| the end word `1^12 0 11` | K1 with a head digit, Y divisible by 4 | q+3 (kind KE, no head digit) | 256·4^q - 32Y + 18 - h |
| a frozen KE of any size f, which wakes and dies (law 3) | KE with b head digits (0 or 1) | q+b, with 1−b head digits | 2·(W + 2 − Y − 4^f) |

Reason: read from the right, the digits have the weights -4, 8, -16, 32, ..., each -2 times the one before. So every new digit at the low end multiplies the value by -2. A marker is two digits 0 and gives the factor 4. In the last two lines the number of new digits is odd, so the register is **reflected**: the factor is negative, a high price becomes a low one, and a head digit is used up or a new one appears.
For a frozen KE, W = (1+b)·4^(q+1) is the top of the range. The first marker of the train that the woken word leaves is already taken, so h = 6L(f−1) = 2·4^f − 2, with L from law 3.
At a marker, a K1 with odd Y gets a price that is 24 larger than in the table. So behind a marker with an even gap its price is even.
An end word is always met behind the last marker of a train. Its gap has 6 blanks, so an even Y becomes 4Y - 8 there, which is divisible by 4.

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

- *Without a head digit* it stops and leaves its word: it **freezes**. This word depends only on q and the kind. Apart from its first 1s it is again a register, of size q-1.
- *With a head digit* it **loses a size**: it leaves its count on the left and becomes a fresh register of size q-1 in front of the rest of the gap, about -Y blanks. This goes on down to size 0 (for a KV 1): it **dies**. On its way back to the left the head turns each of these counts into a gap in front of six 1s.
  The result is a train of q markers with the gaps 6L(q-1), ..., 6L(1), 6L(0), where **L(i) = 1 + 4 + ... + 4^i**, and the end word `1^6 0 1^7` for KE, `1^12 0 11` for K1 and `1^3 0 1^6` for KV.

A fresh register of size q dies in about 8·(4^q + 4^(q-1) + ... + 1) blanks, or (32/3)·4^q. This is the **toll** of size q.

When a later register meets a frozen word of size q, the word **wakes**: after one round it is a fresh register of size q-1. The gap behind the word decides what happens then.

- *The gap is longer than the toll of the woken register:* it dies as above. This leaves a train of q markers: q-1 from the death, and one in front, made of the first 1s of the word. **The later register goes on** in front of this train.
- *The gap is shorter than the value of the woken register:* its price is positive, so **the woken one goes on** to the next object. The later register waits on its left until the head comes back.

Between the two lengths it first loses some sizes and then goes on.

**Law 4, a train** [\[4\]](#theorems). A register KE or K1 with a head digit and an even price Y, in front of a train of q markers, passes all its markers if **15·Y ≥ 8·4^q**. For every q ≥ 1 and register size at least 1, it then reads the end word by law 2 if at least four blanks follow it. For KE the end word itself gives the next digits and no blanks are needed.
Reason: a marker with the gap 6L(i) = 2·4^(i+1) - 2 behind it changes Y to 4Y - 2·4^(i+1).
A border c·4^(i+1) in front of i+1 markers goes to c·4^i in front of the i that are left if 4c - 2 = c/4, so c = 8/15. The distance from the border is multiplied by 4 each time, so a price above it stays above, and one well below it soon falls under 0.

## 3. Numbers on the tape: rows
A **row** of size P stores numbers. Put X = 4^P. A number r is stored as a gap of c - 3r blanks behind a marker, with c about 32X. For the small correction write σ for eight times the sum 1+4+⋯+X less the toll of size P. Then c = 32X + 4 − 3σ.
A **visit** is one trip of the head into the row and back. Visits are numbered from 0, and the **date** of the row is the number of visits made so far, so visit u is made at date u.

**A small row on the real machine.** Here P = 2, X = 16, σ = 8 and c = 492. We start it by hand at date 1. The bar `|` is not on the tape; what stands behind it is the **slot**, and F is a frozen KE of size 8.

```
date 1   |  1^6 0^2000000
date 2   1^6 0^465             |  1^6 0^126 1^6 0^30 1^6 0^6 1^12 0 11   0^1999384
date 3   1^6 0^441             |  1^6 0^170483                           F 0^1829100
date 4   1^6 0^393 1^6 0^249   |  1^6 0^126 1^6 0^30 1^6 0^6 1^12 0 11   0^170155 F 0^1829100
```

Each visitor is a K1 of size 3 with the head digit 0 and three pairs (0,1), so V = 256. It starts 281, 289 and 305 blanks in front of the row, loses a size on the way, and comes as a fresh register of size 2 with the prices 105, 97 and 81.
The gaps in front of the bar are 465 = c − 3·9, 441 = c − 3·17, 393 = c − 3·33 and 249 = c − 3·81.

**Law 5, a visit rewrites the numbers** [\[5\]](#theorems). A visitor with **number** r arrives with the price 8X − σ − 6 − r, here 114 − r. Visit u brings a number r(u,0), here 9, 17 and 33 in the visits 1, 2 and 3.
At date u the row holds ⌊u/2⌋ numbers, those of the visit before: r(u-1,0), r(u-1,1), and so on. Visit u puts in their place

    r(u,j+1) = 4·r(u,j) - 3·r(u-1,j).

A fresh register of size P and kind K1 comes to a marker with the odd number r = r(u,j). Its price Y is odd too. Behind the marker is the gap c − 3r′ for the old number r′ = r(u−1,j).
By law 2 its new price is 4Y + 22 − (c − 3r′) = −σ − 6 − (4r − 3r′). When the register loses the size it just gained, the remaining gap has 4r − 3r′ blanks. This is the number it brings to the next marker.
The count left behind is c + 2 − 3r. On the way back the count becomes a gap of c − 3r blanks. So the visit writes r in place of r′.

The number **x** = r(u,⌊u/2⌋) is the one with which the register comes to the slot. In the example x is 9, then 4·17 − 3·9 = 41, then 4·33 − 3·17 = 81.
When the next number at the first marker is f times the previous one plus a fixed shift κ, use the **mass** (f−1)r + κ. The shift cancels in the recurrence. The mass grows by **a factor f for each date and a factor 4 − 3/f = (4f−3)/f for each place**.

**Law 6, what a visit does at the slot** [\[6\]](#theorems). The date alone says what stands in the slot, and the visit does one of three things, in turn:

| date | in the slot | the register | in the slot afterwards |
|---|---|---|---|
| odd | a marker and a wide gap, perhaps with a frozen word behind it | takes the marker and dies in the gap. This adds one number to the row | a train of P+1 markers in front of the rest of the gap |
| 2 mod 4 | the train, no frozen word | passes the train and freezes behind it | a marker, a wide gap and the frozen word |
| 0 mod 4 | the train and the frozen word | passes the train, wakes the word and leaves the row at its far end | a marker and a wide gap |

Date 0 is special: the row is then a single train, and its first visitor passes this train and stops. From date 12 on, the register that leaves the row is a visitor of the next row; for the dates 4 and 8 see step 2 in section 5.

*Passing the train* is called a **merge**. The first marker has a gap of 6L(P) behind it. It takes the odd price 8X − σ − 6 − x to the even price 24X − 4(x + σ) by law 2. By law 4 the register passes the remaining P markers if 15·(24X − 4(x + σ)) ≥ 8X, that is **x ≤ (88/15)·X − σ**.
Behind them it has size 2P+1. Its price above the border has grown by the factor 4^P = X. By the K1 rule for the end word in law 2 it then becomes a KE of size 2P+4 without a head digit. Its value is about 128X·x + 273X².

*Waking the word.* The frozen word and the register that wakes it both have the size S = 2P+4. Let x' be the x of the merge that froze the word. That register used up its value, so it left a gap of about 128X·x' + 273X² blanks, and the new one comes to the word with the price **y = 128X·(x - x')**, about.
By the last line of law 2 it is reflected and has the price 6·4^S − 2(y − 2) in front of S−1 more markers. By law 4 it passes them if y − 2 ≤ (44/15)·4^S. Since 4^S = 256X², this gives approximately x − x′ ≤ (88/15)·X. At the far end it is a K1 of size 2S+1 = 4P+9.
The next row has size P' = 4P+8. A K1 of size P'+1 that loses a size is just the fresh register that visits it. So four visits of a row make one visit of the next.
Over four dates and two places the mass grows by f' = f⁴·((4f-3)/f)² = (f·(4f-3))². This is the factor of the next row.

*In the small row* visit 4 starts 317 blanks in front of the row with r = 45. The first marker gives 4·45 − 3·33 = 81, and the second gives x = 4·81 − 3·81 = 81. The bound is about 85.9 and x′ was 41. The register passes the train and comes to F with V = 252,172 and G = 170,151, so y = 82,023. The approximation gives 128·16·40 = 81,920.

**Law 7, too large a number** [\[7\]](#theorems). The number x grows with every date and can become too large for law 6. The proof gives each date a bound for x:

- At an even date a register merges at the slot, and the bound is (88/15)·X − σ (law 6). This includes the dates divisible by 4, when the row makes a visit of the next one. Up to this bound the visit succeeds, and the gap that it leaves is long enough for the next date.
- At an odd date the register dies in the slot, and the bound is 8X − σ − 8.

The first date with x above its bound is the **cut** of the row; if the level ends for this row before that, the cut is its last date. Before the cut every x is within its bound.
From one date to the next x grows by 50 times or more. So if x is within its bound at one date, it was at most X/4 at every date before, and one date after the cut the row is above the toll below. To bound dates from below the proof estimates how long x stays at most 2X. This suffices for either kind of visit.
If the level does not end for the row at the cut, there are two cases:

- If x is at least the toll, about (32/3)·X, the register dies in front of the slot and leaves a train there. The slot is not touched any more. A later visit has larger numbers, so it dies earlier and leaves one more train.
- If x is below the toll, there is one visit of a new form, and only one, because the next x is above the toll.
  Whatever it does, it leaves one kind of list: trains, each behind a few markers and with its own gap, and at the end perhaps one or two frozen words.

**Reading a row for good** [\[8\]](#theorems). A large register that walks over a whole row takes all its markers and its slot into its word, by law 2.
The lists of law 7 do not harm it: a reader in front of a row of size P has at least size P+4 and meets no gap longer than 64·4^P up to the slot. Such gaps leave its reserve, as a fraction of W, unchanged. Only where longer gaps begin does it give up a little of this fraction, and this happens four times in a level.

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

**The trail.** The blocks feed a row of size 2p+2 that stands between them and the root. We call it the **trail**. It is the first row of the level and obeys the laws of a row. Only its visitors come from somewhere else: two blocks make one visit.

```
old words   block ... block block   1^n1 0 11 0 1^n2 0 11 0 ... 1^nj 0 11 0   [head]   slot of the trail   root   ...

head is back      block   block     0^(n1-2)             1^6 0^.. 1^6 0^..   slot
block 1 freezes   block   0^..   F  0^..                 1^6 0^.. 1^6 0^..   slot
block 2 wakes F   1s      [register of size 2p+3]  0^..  1^6 0^.. 1^6 0^..   slot
```

When the head comes back to the left, 1^n1 becomes the gap in front of the first marker; the other runs are the numbers of the trail.
F has the size p+1. By law 6 with S = p+1 a K1 of size 2S+1 = 2p+3 comes out, a visitor of a row of size 2p+2. The next row has the size 4·(2p+2) + 8 = 8p+16, and this is the root.
Each block has a gap about 16 times as wide as the one before. At each fixed marker the mass of the trail grows by f = 16² = 256 with each visit, and the mass of the root by (f·(4f-3))² = (256·1021)², just below 2^36.

**The turns of a level.** Four visits of the trail make one visit of the root. This is a **turn** of the level; it uses eight blocks.
Write z for the first mass at the slot. By law 5 the four masses there in one turn are

    z,  1021·z,  256·1021·z,  256·1021²·z.

To test a mass M, recover the number r = (M − κ)/(f−1). Put X = 4^(2p+2), the X of the trail. The first and the third visit only have to reach the marker, which needs a number below about 8X. The second and the fourth also have to pass the train, which needs at most (88/15)·X − σ (law 6).
So if the fourth visit succeeds, all four do, and z alone decides. The first block of four that fails comes just after the root’s **last turn** [\[9\]](#theorems).

**The number of visits** [\[12\]](#theorems). The **deadline** of a row is the number of visits that it gets in the level. The cut of the trail fixes the deadline of the root, the cut of the root that of the next row, and so on.
If m is the deadline of the root at level k, then 13·4^(k−3) ≤ m+3 < 14·4^(k−3). A row with the cut C makes ⌊(C-9)/4⌋ visits of the next row, whose cut is at most this number. So the cuts fall by a factor of about 4 from row to row, and the contact row always gets ten visits.

**An example.** This is the tape of level 5 when the other rows have had all their visits. The register is on its way to visit 214 of the root, the last one. The next block of four fails. The dates, the cuts and the numbers of blocks and of stored numbers are calculated from Coq's definitions; no theorem states them:

```
old words      left by earlier levels, at the left end of the used tape
blocks         221 are left of 1,957
trail          432 numbers, one for every two of its 865 visits so far
register       of size 62,793, and a gap behind it
root           size    62,792   date 214   104 numbers up to its cut, 209
one more row   size   251,176   date  50    24 numbers up to its cut, 49
contact row    size 1,004,712   date  10     5 numbers
new row        size 4,018,856   just begun
suffix         size between 6,977,966 and 7,974,818
```

**From start to start.** Level k **begins** on a tape if the machine gets from this tape to the first visit of the trail of level k, with a wide gap and a suffix on the right whose sizes lie in fixed bounds.

**Theorem** [\[11\]](#theorems). *Level 2 begins on the blank tape. If level k begins on a tape, the machine reaches from it, in at least one step, a tape on which level k+1 begins.* So the machine never halts.

The step has two halves. The first runs level k until its **last register** starts, the one that will read everything on its right. The end of level k [\[10\]](#theorems) says what is known there. Write T for the size of the contact row, put H = T − p − 13, and write H′ for this quantity at the next level.

- This register will read the whole tape, and then only blanks are behind it. It has then the size v+1 with H′ ≤ v ≤ 3H′/2, and its price less 2 is at least a small fixed fraction of W (1/1024 in Coq) away from both ends of the range.
- The old words on its left are fixed by k, and there is a bound on the used tape there.

The second half shows that level k+1 already begins on this same tape.
For the price it is enough to know how far it stays from the two ends. Measure the value less the gap from the middle of the range. A reflection changes the sign, and the distance to the nearer end is W/2 less the absolute value.

**Level 2.** Coq checks 4,255,136 iterations of an evaluator from the blank tape to the moment when the head has come back to the old words at the left end, with a gap in front of it that pays for level 2. One iteration can cover many machine steps, for example when a register crosses a run of blanks. From there level 2 starts like every later regular level.
Its trail is itself the contact row, so there are no rows between them. It gets ten visits, and its end is the one of step 5 with one block left.

## 5. From the start of one level to the start of the next
We follow level n from the start of the last register of level n−1 to the start of its own last register. **p, T and the rows are those of level n**, unless the text says "old".

**Step 1, the blocks are made** [\[16\]](#theorems). The last register of the old level reads everything and then freezes or dies on the blank tape. What it leaves is the new suffix (law 3). The head runs back to the left end and makes the blocks there. Then the tape is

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
  Behind them it freezes, and by law 6 with P = s and x = -t it leaves a wide gap of about 273N² - 128N·t blanks. The next trip uses up most of it, and the rest is the gap between two F. To leading order this is the difference of two wide gaps, 128N times the change of t.
- *The factor 16.* Between two trips each of the two registers takes one marker, and behind it a gap that is the count of the other. Let v be the price of the smaller one there; then its count is 8N + 3v, and that of the larger one is 32N + 3t (law 5). So the next prices are t' = 4t + 32N - (8N + 3v) and v' = 4v + 8N - (32N + 3t').
  This gives v' + 4t' = v + 4t: **the sum v + 4t never changes**. In Coq it is exactly 8N + 80a + 26 with a = L(n-2). So t' = 16t - 240a - 78. It starts with 40a + 19 at trip 0. So t - (16a + 5.2) grows by the factor 16 with each trip, and so does the leading part of each gap.
- *The last trip.* From t = (32/15)·N on the register passes all s+1 markers by law 4 and loses no size, and the trips are over. So the last trip is the last one with t/N below 32/15. At trip j, t is about 8·4^(n−1)·16^j. Since s is always even and a trip gives two powers of 4, t/N is 8 divided by an even power of 4 for odd n, and by an odd power for even n.
  So at the last trip t is about N/2 for odd n: at level 3 it is 0.52N at trip 119, and the gaps 117 and 118 are 3.9U and 62.7U wide. For even n it is about 2N: 2.02N at level 4. This register takes two markers before it loses a size, and then it freezes like all others.
- *Blocks.* The next register passes the whole train and comes to the first F with a positive price. It has p+2 pairs and no head digit, and by law 2 it gets one. Its word stays there as the **big block**, and the woken F crosses the other gaps, the widest first, and leaves a block at each. Behind the last one it dies.

So level n starts with one block for each gap between two F. These are 92·L(n-3) + 27 - ⌊(n-3)/2⌋, which is 119 at level 3 and 487 at level 4.

*After a child* [\[20\]](#theorems). If n−1 is divisible by 4, the last register of the old level was a child, and its parent still waits on its left (step 5). The head comes back to this parent, which now has a wide gap in front of it. It takes one more pair and dies.
Then the trips begin as usual, but the train of the parent stands close behind. The first register that should freeze as an F reads this train too and freezes behind it, as a much longer word:

```
the child has ended     old words   1s  [parent]   wide gap   suffix
the parent is dead      old words   0^..   train of 2p+6 markers   wide gap   suffix        (p of the old level)
after trip 0            old words   0^..   long frozen K1   wide gap   suffix
after trip 1            old words   0^..   F   gap   long frozen K1   wide gap   suffix
```

The last register of this step dies in the gap behind this F, so this gap gives no block, and the level has one block fewer: 1,957 at level 5.

**Step 2, the rows are built** [\[18\]](#theorems). At first there are no rows, only the wide gap and the suffix. The first six blocks send registers into this gap to die (at level 2 the last of them already reads the suffix). From then on two blocks make one visit of the trail.

Every row makes the next one in the same way. The register that leaves it decides:

| visit of the row | the register that leaves it |
|---|---|
| 4 | finds only the gap, and dies there |
| 8 | goes over what the first one has left, and leaves a single train: the next row at date 0 |
| 12, 16, 20, ... | makes the visits 0, 1, 2, ... of the next row |

The trail is ahead of this table by two visits, and by four after a child.
When all rows are there, the next register that leaves the last one reads the suffix, and with what it leaves the contact row begins.

*The sizes fit again* [\[19\]](#theorems). The contact row of level n has size T = 16·(old T) + 32·4^(n−3) + 40. With H = T − p − 13, the end of the old level supplies H ≤ v ≤ 3H/2. The suffix starts as what this last register left, with its size v+1. The two registers that have just read it add their own sizes, so now it has between 7H and 8H.

**Step 3, one induction carries every row to its last visit** [\[13\]](#theorems). It goes over the rows, the trail included, and starts each time a row is opened. Whoever stands below a row brings it its visitors: the blocks for the trail, and the row before it for every other row.

- The row makes its first visits and opens the next row. By the induction the next row, and all rows behind it, take all the visits that this row will send.
- Law 6 applies up to the cut of the row, and law 7 at the cut. After that it sends nothing on, and each later visit dies in it and leaves one more train, up to its deadline.
- Then a register from below can read the row and all rows behind it up to the contact row, which has not changed since its tenth visit.

At the contact row there is nothing more to open. For the trail the deadline is the end of the blocks. So this one statement leads from the first visit of the trail to its last.
The length of what is left is known well. A row of size P that has reached date m and has sent h visitors on holds about (m−4h)·(P+3) cells. The next row has the size 4P+8 and got just these h visits, so the terms with h cancel, row after row. What remains is about m·(P+3) for the first row that is read, and a multiple of T for the contact row.

**Step 4, the last visit of the trail** [\[14\]](#theorems). One of the four visits after the root’s last turn fails, because its number is too large (section 4). This is the cut of the trail, and it leaves a list of law 7 at its slot. Each later visit dies in front of this list and leaves one more train of 2p+3 markers. At any fixed marker its mass is 256 = 4^4 times the previous mass, so each visit dies about four places earlier than the one before.

```
after the failed visit   old words  big block  blocks  [head]  numbers                                list  root ...
after one late visit     old words  big block  blocks  [head]  numbers  train  old numbers             list  root ...
```

This goes on until one block is left or none. Let the last visit use the blocks i and i+1, and let it pass c markers before it dies. Then

    2n + 4i + 11 + 2c = p.

Reason: count in powers of two. Each level gives the number that the register brings a factor of about 4, each block a factor of 16 and each marker passed about 4 again. The bound 8X stands at p on this scale, and at marker c the number is above it for the first time.
The number of blocks is known from step 1, so n mod 4 decides everything else:

| n mod 4 | blocks at the start | passed markers c | blocks left | who comes next | name in the proof |
|---|---|---|---|---|---|
| 3 | odd | 3 | 1 | the big block | fold |
| 0 | odd | 2 | 1 | the child, and then level n+1 starts after a child | child |
| 1 | odd, one is missing | 3 | 1 | the big block | fold, or line |
| 2 | even | 0 | 0 | the starter | pinch |

At level 2 the same equation holds with c = 4 and one block left.

**Step 5, the last register comes back** [\[17\]](#theorems). The head finds the words on its left from right to left: first the block that is left (KE of size p+1, no head digit), then the **big block** of step 1 (KE of size p+2, head digit 0), and then the old words. They give the **starter**, a K1 of size 2p+5 with the head digit 0.
The starter is the register of size s+1 of the next level, where s is 2p+4. Let h be the gap behind the first marker, and call all from the second marker to the root the **tail**.

*One block left.* The block freezes as an F. The big block wakes it, and F dies, because the gap behind it is long (law 3, first case). Then the big block goes on over what F has left, and over the first marker. Everything now depends on its price there.

```
head is back            old words   big block   block                            0^..   1^6 0^h   tail
the block freezes       old words   big block   0^..   F                         0^..   1^6 0^h   tail
F wakes and dies        old words   1s  [big block]   train of p+1 markers       0^..   1^6 0^h   tail

n odd, or n = 2: the price is positive, and the big block is the last register
it goes on              old words   1s  [K1 of size 2p+6, no head digit]                          tail

n = 0 mod 4: the price is a little below 0
the big block freezes   old words   0^..   F'                                             0^g   tail
the starter wakes F'    old words   1s  [starter]   [K1 of size 2p+4, head digit 0]       0^g   tail
```

In the second case the woken word is two sizes smaller. Its gap g is short, so it is the last register, and the starter waits (law 3, second case). We call the woken one the **child** and the starter its **parent**.
At an odd level the starter comes only after the end of the level, and dies in a wide gap.

*No block left*, n = 2 mod 4. The last visit has died in front of the first marker. The big block finds no F and dies too, in front of this train. The starter is the last register. It reads both trains, the first marker and the tail:

```
head is back            old words   big block   0^..                             train of 2p+3 markers  0^..  1^6 0^h   tail
the big block dies      old words   0^..        train of p+2 markers   0^..      train of 2p+3 markers  0^..  1^6 0^h   tail
the starter comes       old words   1s  [starter]   0^..   train   0^..          train                  0^..  1^6 0^h   tail
```

*The three prices.* Put D = 4^(2p+6), and let N and t be those of the last trip in step 1.

| last register | range W | its price | where the price comes from |
|---|---|---|---|
| big block, behind the first marker | 4D | 2.53D at level 5; for odd n between 2.37D and 3.19D | (3.87 - 1.7·t/N)·D, less 0.36D for the gap behind F and less h, about 0.12D. For odd n, t/N is 1/2 |
| starter, in front of the two trains | 2D | about (22/15)·D, always between (4/3)·D and (5/3)·D | the old words make it by waking a word as in law 6, with S = p+2 and y near 0: 6·4^S less the border (8/15)·4^(S-1), times 4^(S-1) for the train, times 16 for the end word |
| child, in front of the tail | D/2 | D/2 - g; 0.46D at level 4 | it is fresh, and g is what the big block lacks. For even n, t/N is 2, so the terms in the first line nearly cancel: -0.04D at level 4, and always between -D/20 and -D/4096 |

The first line in short: the last trip leaves the wide gap V = 273N² - 128N·t. The next register meets the first F with the price 16V - V. Two reflections (factor 4) and p+3 more pairs make 60V·4^(p+3) = (4 - 1.9·t/N)·D of it, and the border of law 4 and the last gap between two F correct this to 3.87 and 1.7.
For even n this is a near tie. For large n the price is below 0 only because 5²·17·29·1021 = 12,583,825 is larger than 3·4^11 = 12,582,912. So no rough estimate can decide the sign; Coq uses the exact formulas.

The decimal numbers are calculated from Coq's exact formulas for levels 3 to 7. Only the bounds ("always", "between") are proved, for every level.

**Step 6, one reading takes what is left** [\[15\]](#theorems). In all cases a register now stands in front of at most three markers of the trail (four at level 2), its price well inside the range. It reads them, the list of the trail, the root, the rows, the contact row and the suffix, and reaches the blank tape (laws 2 and 8).
Its price is known only by its distance from both ends of the range. Each reading scales W and this distance by the same factor, before a small adjustment for the word and the gap, so this is enough.
Its size grows by one for each marker or pair that it reads. It has the size T well before the end of the trail’s list, so the later rows do not harm it. Behind the contact row it has between 9T+4p+32 and 12T+6p+55 pairs, and the suffix adds 7H to 8H. This puts v between H′ and 3H′/2, as the end of level n requires.

This is the end of level n, and level n+1 begins with step 1.

## 6. Theorems <a id="theorems"></a>
Each name links to its place in the [proof file](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v).

| | what | theorem |
|---|---|---|
| 1 | a round; many rounds; the same by value | [`round_hd`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L824), [`descend`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L841), [`eats`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L1414) |
| 2 | the 11 contacts, a marker and a frozen word with either head count | [`reads`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L1672), [`read_raw`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L1998), [`marker_contact`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2350), [`contact`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L1688), [`wakes_frozen`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2731), [`cross_left`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L4453) |
| 3 | losing a size; the end in a gap; what it leaves; waking | [`backoff`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L1528), [`gap_end`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2495), [`leftBy`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2455), [`stopped_impact`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2691), [`word_impact`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2715) |
| 4 | a register passes a train | [`exact_train`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2080), [`train_read`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2095), [`fall_word`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2145), [`long_fall`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2169) |
| 5 | the numbers; a visit writes them | [`advance_marker`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3741), [`row_passes`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3905) |
| 6 | the slot; a merge; the price y; waking F | [`nextSlot`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3766), [`slot_next`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3989), [`merges_at`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2912), [`token_line`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2877), [`leaves_child`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2797) |
| 7 | the slot at the cut; the visit of a new form and its list; why x is not at a border | [`to_deadline`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7195), [`ordinary`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L4763), [`slot_turn`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L5712), [`fall_turns`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L5548), [`borders`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3324) |
| 8 | reading for good | [`leads_app`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L5182), [`paid_slot`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L5333), [`whole_list`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L5645) |
| 9 | a block is a register again; the numbers of the trail and their factors; the visits of a turn, and which one fails | [`list_ends`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3528), [`first_mass`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3637), [`firstK_next`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3645), [`trail_price`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6763), [`trail_scale`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6775), [`trail_service`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6844), [`parent_service`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L5098), [`visit_budget`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6852), [`trail_window`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6865), [`life`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7270) |
| 10 | the end of a level; the size of its register | [`at_level`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7871), [`endWin`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7124) |
| 11 | the step, the start, the conclusion | [`begins`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7122), [`next_level`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L8286), [`restart`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L8119), [`blank_start`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L8216), [`first_level`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L8260), [`nonhalt`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L8292) |
| 12 | the cuts and deadlines of all rows | [`calendar`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7253), [`trail_window`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6865), [`life`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7270) |
| 13 | the induction over the rows, the trail included | [`life`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7270) |
| 14 | the last turn; a visit of the trail that fails; the late visits; the last one | [`trail_window`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6865), [`life`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7270), [`slot_read`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7878), [`to_deadline`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7195), [`last_visit`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L4638) |
| 15 | the one reading of what is left | [`over_contact`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7917), [`read_level`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7809), [`over_rows`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7845) |
| 16 | the end on blank tape; the trips and their prices; the new blocks | [`blank_end`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L2514), [`restart`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L8119), [`trips`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L5929), [`visitY_15`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L1078), [`last_turns`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6243), [`level_balance`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6174), [`visit_free`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6180), [`last_row`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6652), [`stop_real`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6670), [`at_death`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L6715), [`list_push`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3517), [`visit_loop`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L3551) |
| 17 | how many blocks are left; the big block, its price, and F'; the starter; the child | [`trail_ends`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L4624), [`route_of`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7757), [`fold`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7741), [`wake_join`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7566), [`level_ratio`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7513), [`EB_join`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7617), [`landing_law`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7382), [`pinch_law`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7410), [`child_entry`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7676) |
| 18 | a row is opened; the trail is opened; the first register in the gap | [`opened`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L4682), [`registerAt`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7035), [`loose_exit`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L4883) |
| 19 | the size of the suffix | [`window`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7146), [`tailWidth`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7118) |
| 20 | the parent dies; the first trips after it; the end of a child | [`parent_dies`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L7965), [`start_gap`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L8009), [`restart`](../M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v#L8119) |
