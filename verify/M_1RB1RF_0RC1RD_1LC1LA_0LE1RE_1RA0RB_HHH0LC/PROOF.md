# Why `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` never halts

This text gives the argument of the proof to a reader who knows Turing machines and nothing about this project. The proof itself is in Coq.
[SKETCH.md](SKETCH.md) is the reference: it has the exact bounds, the special cases and the names of the lemmas.
"About" marks a number whose smaller terms are left out. A number in brackets, like [\[1\]](#theorems), points to the table of theorems at the end.

**The idea.** The only missing entry is state F reading 0. We describe an endless sequence of tapes and show that the machine, started on the blank tape,
reaches the first of them and gets from each one to the next in at least one step. A run that has halted has no next step. So this run never halts.
The machine builds a stack of number stores on the tape, turns round and starts a larger stack; one round of this is a **level**. The sequence has one tape for each level 4, 5, 6, ...
The tapes grow quickly, but one description with the level k as a parameter fits them all.

## 1. Registers
Most of the time the machine drives a counter that walks to the right.

**Digits.** Read the tape to the right of the head as digits: the digit d is d blanks and then `111`. So `111` is 0, `0111` is 1 and `00111` is 2.

**Register.** A register of **size** q is the head in state C on a 1, with `00` on its left and one 0 on its right, followed by the digits

    2,  (one head digit 0 or 1, or none),  q pairs (a,b) with a in {0,1} and b in {0,1,2},  0

and a short tail. The tail gives its **kind**: KE has no tail and K1 has a single 1. In KV the last 0 is missing and the last digit b is written as b blanks and `11`.
Behind the register comes a **gap** of G blanks. To the left of the `00` stands a run of 1s, its **count**.

**Value.** The value V says about how many blanks the register can still use up. It is the sum of

- (1 + 2a - b)·4^i over the pairs, with i = q for the first pair and i = 1 for the last, and
- 4^(q+1) if the head digit is 0. (A head digit 1 adds nothing.)

The **range** of a register is the interval in which it works: from 0 to R, with R = 4^(q+1) without a head digit and R = 2·4^(q+1) with one.

A register is **fresh** if it has head digit 0 and nearly the largest value, about 8·4^q.

**A real tape.** This is the whole tape after 230,199 steps. Powers count repeated cells and `[1]` is the head.

```
1^156 0 11 0 1^32 0 11 0 [1] 0^8 1^6 0 1^7  0^1740  1^6 0^510 1^6 0^126 1^6 0^30 1^6 0^6 1^12 0 11
left side                what a register    gap     what an earlier register left: a train
                         has just left
```

The groups of six 1s are **markers**. Markers with gaps that shrink by a factor of about four are a **train**, and the last word, here `1^12 0 11`, is its **end word**.
On the right of the gap stands the train of a register that has died earlier (law 3). Law 4 says when a later register gets past it. The head stands where a second register has just died.

## 2. The laws
**Law 1, a round** [\[1\]](#theorems). In one round the head runs over the word and back. The register then stands three cells further right, its count is 3 larger,
and **I = V - G has not changed**. Reason: a round changes the digits so that their sum either grows by one or falls by three. In the first case the word is one cell longer, and V and G both lose 4.
In the second case it is three cells shorter, and V and G stay the same. On average a round costs 3 blanks.

We call I the **price** left for what stands behind the gap. If I ≥ 0, the register reaches the end of its gap and meets the next object. If I < 0, its value runs out first and law 3 says what happens. For the smallest registers the border between the two cases is off by a few units.

**Law 2, a contact** [\[2\]](#theorems). A register with I ≥ 0 meets an object, and behind the object is a gap of h blanks. The object becomes part of the word:

| object | register before | new size | new price |
|---|---|---|---|
| a marker `1^6` | KE, or K1 with even I | q+1 (same kind) | 4I + 4 - h |
| the end word `1^6 0 1^7` | KE, I mod 4 not 1 | q+2 (kind K1) | 16I + 16 - h |
| the end word `1^12 0 11` | KE, I mod 4 not 1 | q+3 (kind KV) | 64I + 80 - h |

Reason: `111111` is two digits 0, so the word gets one more pair at its low end and the value is multiplied by 4.
In all there are 17 such lines, by kind, object and I mod 4. For a KE with I mod 4 = 1 there is no line at these two end words, and the proof never needs one. In four of them the register is **reflected**: a head digit appears if there was none, or it is used up,
and the new price is (4^m·(R - I) + const)/2 - h instead of 4^m·I + const - h, where R is the end of the old range.
Law 6 needs this for a register K1 with even I at the end word `1^12 0 11`: there m = 3, and it becomes KE.
Some lines ask for a little more than I ≥ 0, or for a gap h of up to about 50q blanks. These amounts are tiny beside 4^q.

**A worked example of laws 1 and 2.** Put a register KE with the head digit 0 and the single pair (0,1) in front of 10 blanks, a marker and 40 blanks. The size is 1, so V = (1+0-1)·4 + 16 = 16.

| steps | digits | V | G | I |
|---|---|---|---|---|
| 0 | 2, 0, (0,1), 0 | 0 + 16 = 16 | 10 | 6 |
| 135 | 2, 0, (0,2), 0 | -4 + 16 = 12 | 6 | 6 |
| 288 | 2, 1, (1,1), 0 | 8 + 0 = 8 | 2 | 6 |
| 288, read with the marker | 2, 1, (1,1), (0,2), 0 | 32 - 4 = 28 | 40 | -12 |

In the third line the register has come to the marker. The two blanks that are left and the marker are `00111 111`, the digits 2 and 0.
So the last 0 of the word and the new 2 form the pair (0,2), and the new 0 ends the word. The machine makes no step for this: the same tape is read with one more pair.
Law 2 gives the same price: 4·6 + 4 - 40 = -12. As -12 < 0, the value 28 is used up before the end of the 40 blanks. A register of size 1 goes on in the last 12 of them (law 3).
With 20 blanks instead of 40 the price would be 8, and the register of size 2 would get across.

**Law 3, running out** [\[3\]](#theorems). What happens to a register with I < 0 depends on its head digit.

- *Without a head digit* it stops, and its word stays on the tape. This is a **frozen** register. Apart from its first 1s the word is again a register, of size q-1 and one round before it is fresh.
  When a later register meets it, it **wakes**, takes this round and dies as in the next case. So it leaves the same train as a register of size q that dies, at some contacts one marker shorter, and the later register goes on in front of this train.
- *With a head digit* it leaves its count on the left and becomes a fresh register of size q-1, which starts in the rest of the gap.
  If the rest is short, this register or a still smaller one reaches the next object (law 2). If the rest is long enough for all sizes down to 0 (for KV down to 1), the register **dies**. This is the same for all three kinds; only the end word below differs.
  Later the head comes back from the left and turns each count that it finds there into a gap in front of six 1s.
  After a death the result is a train of q markers with the gaps 6L(q-1), ..., 6L(1), 6L(0), where **L(n) = 1 + 4 + ... + 4^n**, and an end word:
  `1^6 0 1^7` for KE, `1^12 0 11` for K1 and `1^3 0 1^6` for KV.

So there are six words that a register can leave behind, three trains and three frozen words, and one definition lists them all.
A fresh register of size q dies in a gap of about 8·(4^q + 4^(q-1) + ... + 1), or (32/3)·4^q blanks. This amount is the **toll** of size q.

**Law 4, a train** [\[4\]](#theorems). A register KE or K1 with a head digit and an even price I, in front of a train of q markers, passes the whole train if 15·I ≥ 8·4^q, up to a few units. Its digits do not matter otherwise.
Behind the train it needs a few blanks, at most linear in its size, until it is in regular form again. Its value and the gap fall by the same amount there, so the price, which is all that counts later, is known exactly.
The proof asks for q ≥ 11 and a size of at most q+3.
Reason: by law 2 a marker with the gap 6L(n) behind it changes I to 4I + 4 - 6L(n) = 4I + 6 - 2·4^(n+1).
We look for a border c·4^(n+1) in front of n+1 markers that goes to c·4^n in front of the n markers that are left. This needs 4c - 2 = c/4, so c = 8/15. The distance from the border is multiplied by 4 each time.
So a price above the border stays above it, and one well below it soon falls under 0. All later bounds with a 15 in them come from this one number.

## 3. Numbers on the tape: rows
A **row** of size P stores numbers. Put X = 4^P. A number r is stored as a gap of c - 3r blanks behind a marker, with c about 32X. The last place of the row is its **slot**.
A **visit** is one trip of the head into the row and back, and the **date** of the row is the number of visits so far.
At date u the row holds ⌊u/2⌋ numbers, r(u,0), r(u,1), and so on.

**Law 5, a visit rewrites the numbers** [\[5\]](#theorems). The head brings a number r(u,0). At the next place the number is

    r(u,j+1) = 4·r(u,j) - 3·r(u-1,j).

Reason: a fresh register of size P and kind K1, with value about 8X, stands r = r(u,j) blanks in front of a marker, so its price is about 8X - r.
Behind the marker it has size P+1, still a head digit, and value about 4(8X - r) = 32X - 4r (law 2). It uses this up in the gap 32X - 3r', where r' = r(u-1,j) is the old number.
Then it is fresh again, of size P (law 3), and 4r - 3r' blanks are left in front of the next marker.
By law 1 its count is about the number of blanks that it has used, r + (32X - 4r) = 32X - 3r. When the head comes back at the end of the visit, this count becomes the new gap: r is written in the place of r'.

So if the numbers that come in grow by a factor f with every date, all numbers of the row are a product, up to one constant:
**a factor f for each date and a factor 4 - 3/f = (4f-3)/f for each place**. The number that decides about visit u is the one at the last place, ⌊u/2⌋. Call it x.

**Law 6, what a visit does at the slot** [\[6\]](#theorems). The slot is empty at odd dates and holds a train at even dates.

- *Visit at an odd date:* the register takes the marker in front of the slot, so it has size P+1, and dies. It leaves a train of P+1 markers in the slot.
- *Visit at an even date:* the fresh register stands x blanks in front of this train, with a price of about 8X - x. By law 4 it passes if 15·(8X - x) ≥ 32X, that is **x ≤ (88/15)·X**.
  This is a **merge**. The slot is empty again, and behind it stands a register KE of size 2P+4 without a head digit. Its value is about 128X·x + 273X²:
  the P+1 markers multiply the price by 4^(P+1) = 4X, and at the end word `1^12 0 11` it is reflected and multiplied by 64/2.

Two merges together make one visit of the *next* row, so four visits of a row make one visit of the next. The register of the first merge freezes. Write s = 2P+4 for its size.
The register of the second merge reaches the frozen word with a price Y and wakes it. With the first marker of the woken train it is reflected: it gets a head digit instead of one more pair, so its size stays s,
and its price is 4·(4·4^s - Y)/2 less the gap of about 2·4^s, that is 6·4^s - 2Y, in front of the s-1 markers that are left.
By law 4 it passes them if 15·(6·4^s - 2Y) ≥ 8·4^(s-1), that is Y ≤ (44/15)·4^s. It has then taken the frozen word into its own and has size 4P+9.
The next row has size P' = 4P+8, so this is just the size P'+1 with which a register visits it.
Over four dates and two places the numbers grow by f' = f⁴·((4f-3)/f)² = (f·(4f-3))². This is the factor of the next row.

**Law 7, too large a number** [\[7\]](#theorems). The proof fixes a **ceiling**, about X/4. While x is below it, every contact of a visit succeeds and the gaps are long enough for everything. At a date divisible by 4, where law 6 passes a visit on, x may be larger, up to (88/15)·X: the visit still succeeds, and the gap that comes back is long enough for the next dates. The first date with x above the bound of its date is the **cut** of the row, or its last date in this level if that comes first. If the visit before the cut was passed on with x above the ceiling, then x is past the toll at the cut.

- If x is at least the toll of size P, the register dies in the x blanks in front of the slot. The slot is not touched, and this stays so at all later dates.
- If x is between the ceiling and the toll, about (32/3)·X, one more visit has to be followed on the tape. It goes as in law 6 while x is at most about 8X at an odd date, or (88/15)·X at an even one.
  Above that the register loses sizes on the way (law 3), in front of the slot or between the markers of its train. Then it either still passes the rest of the train and freezes behind it, with fewer pairs than in law 6,
  or it dies in a gap: that of the empty slot, or one in front of or inside the train. What is left of the train then stays behind its own. Later registers can read all these forms of the slot.
  It happens at most once, because one date later x is far above the toll.

*A special case, computed on the plain machine for sizes 3 to 6 and not proved in Coq:* if x is exactly 2L(K)+3 below the toll, for some K from 2 to P, the visit leaves another tape:
some markers, the piece `1^3 0 1^3 0 1^3 0^14` and a frozen register of kind K1 and size K. The smallest case is size 3 with K = 2 and the shortfall 45.
The proof reads only the tapes that it has described, so it follows the last digits of x, which exclude these values. For the first row above the root (section 4) the residue modulo 16 is not enough for this; modulo 1024 it is.
Whether this care is needed is open: in runs for sizes 3 and 4, registers that read such a row later came out with the same kind and size as at the neighbouring values of x.

**Reading a row for good** [\[8\]](#theorems). A large register that walks over a whole row takes all its markers and its slot into its word, by law 2. Afterwards the row is gone and the register is longer.
If the row has had m visits, the proof allows m·(P+4) more pairs for this. The length matters because the gap has to pay for it.

## 4. A level
**The tape of level k.** From left to right stand the words that earlier levels have left at the left end, the blocks, runs of 1s, the head, and then

- the **root**, a row of size 8p+16, where p = 23·L(k-1) + 4,
- k-4 more rows **above** it, that is further right, each of size 4P+8 if the one before has size P,
- the **contact row**, the next row of this sequence; call its size T,
- the start of one more row, and the **suffix**, which earlier levels left: a train or a frozen register. Its size is the number of its markers or pairs, up to a small constant.

**Blocks.** A block is the word that a register left behind when the head went on to the right in a new register (step 4), with a run of 1s. The proof does not follow the digits of this word. The head picks the blocks up again from the right, eight in each **turn**.
A turn makes one visit of the root. The blocks for about three more turns are used up at the start of the level.
The blocks work like one more row below the root, of size 2p+2. The gap at each block is about 16 times as wide as at the one before, and the blocks are used in pairs, so this row has the factor f = 16² = 256. So the root has the factor (256·1021)², just below 2^36.
In each turn six contacts have to succeed, three in each half of the turn; a contact can use up more than one block. The first turn in which the numbers no longer guarantee this is the **last turn** [\[9\]](#theorems).

**The tenth visit** [\[10\]](#theorems). This is the moment at which we compare the levels: *the contact row has just had its tenth visit.* The tape of level 5 at this moment, from left to right, with numbers from the definitions in Coq:

```
old words      left by earlier levels, at the left end of the used tape
blocks         293 are left of 1,957
runs of 1s     415, the way that the register has come
register       of size 62,793, and a gap behind it
root           size    62,792   date 205   102 numbers
one more row   size   251,176   date  49    24 numbers
contact row    size 1,004,712   date  10     5 numbers
new row        size 4,018,856   just begun
suffix         size between 6,978,055 and 8,037,696
```

The condition TENTH(k) says that the machine is at this moment of level k. It says nothing about how the machine got there:

- everything from the left end to the last row before the contact row is fixed by k. If a row is at date u, the row before it is at date 4u+9,
  because it needs nine visits before it passes one on to the next row, and four for each visit that it passes on,
- the five numbers of the contact row and its slot lie within fixed bounds,
- the size of the suffix lies between 7T - 7p and 8T.

**Theorem** [\[11\]](#theorems). *From TENTH(k) the machine reaches TENTH(k+1) in at least one step, for every k ≥ 4.*

Coq computes the run from the blank tape to the start of level 3. The laws lead from there to TENTH(4). With the theorem, the machine never halts.

**The cut of the root comes no later than the last turn** [\[12\]](#theorems). At the start of level 5, x in the root is 7,718 bits below its ceiling, and the number in the blocks is 7,684 bits below the size at which a turn is no longer guaranteed.
The root gains 36 bits with each date and 2 more with every second date, when the last place moves on: 37 on average. The blocks gain only 36.
So the root makes up its 34 bits in about 34 dates, and the cut C comes no later than the last turn: at level 5 the cut is 209 and the last turn is 214. At level 4 both are 50.
A row with the cut C makes (C-9)/4 visits of the next row, rounded down, and the cut of the next row is at most this number.
At level 5 the second row gets 50 visits and has the cut 49. At every level an estimate of the numbers gives C + 3 < 55·4^(k-4), and this bound is divided by 4 from row to row.
So the last row before the contact row has a cut below 52. A second estimate keeps its number x below the ceiling up to date 48, so the cut is 49, 50 or 51, and (C-9)/4 gives ten visits of the contact row in each case.

## 5. From one tenth visit to the next
**Step 1, the rows get their last visits** [\[13\]](#theorems). This is an induction from the contact row down to the root. The claim for a row whose last date is m: this row and all rows above it can be given their remaining visits,
the contact row does not change, and a register from below can then read them all and gets at most m·(P+4) - 10·(T+4) pairs longer.
For the contact row there is nothing to do, since it has its ten visits. For the row below, the visits of the next row are covered by the claim. Up to the cut law 6 applies, and at the cut law 7.
At the cut the next row gets no visit any more: the calls all come before it.
The lengths add up because one visit of the next row is allowed (4P+8)+4 = 4·(P+3) pairs, less than the 4·(P+4) of the four visits that it stands for.

**Step 2, the last turn** [\[14\]](#theorems). One of the six contacts of the last turn fails, or else the first one after it: the register does not get across in the regular way. This does not end its walk. The proof follows each case, and in each a register then passes the blocks that are left,
two at a time and with no further visit of the root, until the same one or two remain. Each of these passes still writes a word in front of the root, and the last register has to read all these words.
Then, except in the last case of step 5, a register stands at the root, with a size between 2p+6 and 6p+26.

**Step 3, the way back** [\[15\]](#theorems). The register reads the root, the rows and the contact row (law 2). Behind the contact row it has between 9T and 20T+26 pairs.
Its exact value is not needed: if V is a fixed fraction of R away from 0 and from R, then the same is true behind the next object.
In ten places this simple rule is not enough and the proof keeps more exact values; section 5 of SKETCH.md lists them.

**Step 4, the end of the tape** [\[16\]](#theorems). The register reads the suffix as well, ends on the blank tape and so leaves a new suffix (law 3).
The head runs back to the left end of the used tape. There a short piece of tape is itself a row of markers. A register of size p+1 and one of size p walk over it in turn. Each meets the markers that come from the other, and behind each marker it uses up the longer word and is fresh again, as in law 5.
Let A and B be the lengths of their two gaps, each less the amount that the fresh register uses in it. Then 4A + B stays the same, and A becomes 16A plus a constant with each round trip.
So each trip leaves a gap on the right that is about 16 times as wide as the one before.
Then a fresh register of size p walks over these gaps, the widest first. Behind each gap stands an old word. There the register leaves its own word as a block, and the old word becomes a fresh register, again of size p. These are the blocks of the next level.
Behind the last one it dies in the wide gap in front of the suffix, and the next level begins.

**Step 5, four kinds of level** [\[17\]](#theorems). A level starts with 92·L(k-3) + 27 - ⌊(k-3)/2⌋ blocks, or one fewer behind a child.
After step 2 one is left, or two in a pinch. The kinds need no law of their own: the last register crosses the last gap in front of the root, or it dies or freezes there by law 3. Which of these happens depends on k mod 4.

- For k = 1 and 3 mod 4 (called **line** and **fold**) it crosses the gap.
- For k = 2 mod 4 (**pinch**) it uses the last two blocks, has a head digit and dies. A new register comes from the left end, reads its train and goes on in its place.
- For k = 0 mod 4 it has no head digit and freezes. The new register from the left end wakes it. The woken one, the **child**, does steps 3 and 4, while the other one, its **parent**, waits.
  Then the parent dies in the gap that is left. So the next level starts in another way: the first of its blocks is missing, and a frozen register stands in front of the suffix.
  With one block fewer that level, a line, ends without a child, and the pinch after it starts as usual.

**Step 6, the next level builds its rows** [\[18\]](#theorems). The head first uses up several pairs of blocks. The register from the first pair dies in the gap in front of the suffix. Then a word that was saved on the left side becomes a register again and dies there too, and more registers follow from the next pairs.
The last of these deaths leaves the first number for the root. This counts as the first visit of the root.
After four visits of a row a register passes the last row and runs into the gap behind it. It dies there, and its train is the start of the next row.
From date 9 on a row passes on every fourth visit, as in law 6.
When all rows are there, the next such register gets as far as the suffix and reads it, and what it leaves includes the contact row.
At the third visit of the contact row a second register reads the suffix, and the row behind the contact row begins. Seven more visits make ten.
All this is paid from the gap. A register of size e that runs into the gap takes at most 64·4^e blanks, and the gap is far larger at the start.

**Step 7, the sizes fit again** [\[19\]](#theorems). The contact row of the next level has the size T' = 16T + 32·4^(k-2) + 40. Its suffix is made of three parts:
the suffix from step 4, between about T' and 1.75·T'; the first register that reads it, about 2T'; and the second, about 4T'.
The sum lies between 7T' - 7p' and 8T', where p' is the p of level k+1. This was the last part of TENTH(k+1).

## 6. Theorems <a id="theorems"></a>
Names are written `MODULE.THEOREM`; each links to its place in the proof. They can change from version to version. No other part of this text uses them.

| | what | theorem |
|---|---|---|
| 1 | a round; the blanks that rounds use | [`lin3k_phi.reg_step`](proof/lin3k_phi.v#L455), [`lin3r19_jump.used_psi`](proof/e9_to_e16_pi.v#L29) |
| 2 | the 17 lines; contacts with a frozen register | [`lin3e126_read.reads`](proof/e126_to_e402_gate.v#L24), [`lin3e126_read.read_run`](proof/e126_to_e402_gate.v#L165), [`lin3e131_frzt1.contact`](proof/lin3e131_frzt1.v#L16), [`lin3h80_wake.cross_frozen`](proof/e242_to_f44_endv.v#L78) |
| 3 | freezing, dying, waking; the six words | [`lin3e136_frz.freeze`](proof/e136_to_e608_balance.v#L241), [`lin3e12_fall.dies`](proof/e12_to_e12_place.v#L102), [`lin3e51_blife.first_life`](proof/e17_to_e54_endl.v#L64), [`lin3e136_frz.leftBy`](proof/e136_to_e608_balance.v#L221) |
| 4 | a register passes a train | [`one_fall.step`](proof/one_fall.v#L111), [`one_fall.fall`](proof/one_fall.v#L228), [`one_fall.long_fall`](proof/one_fall.v#L353) |
| 5 | the numbers; a visit writes them | [`lin3e530_ledger.advance_tagged`](proof/e516_to_e581_gate.v#L49), [`lin3e675_drop.rowTurn`](proof/e318_to_i23_rows.v#L272) |
| 6 | a merge; waking the frozen register | [`full_merge.full_merge`](proof/full_merge.v#L16), [`lin3e16_lives.child_lives`](proof/lin3e16_lives.v#L104) |
| 7 | the slot at the cut; the last call; the one visit of a new form | [`lin3xy2_rows.choose`](proof/xy2_to_xz1_pass.v#L382), [`lin3xv7_slot.last_call`](proof/xb1_to_xy3_scan.v#L28), [`lin3zg_free.unpaid_turn`](proof/xy2_to_xz1_pass.v#L189) |
| 8 | reading a row for good | [`lin3xy0_link.read_row`](proof/e764_to_ya6_gone.v#L190) |
| 9 | the blocks as a row: factor 256, and law 5; the contacts of a turn, and which one fails | [`lin3e94_reg.remT_f`](proof/lin3e94_reg.v#L19), [`lin3e94_reg.remT_re`](proof/lin3e94_reg.v#L25), [`lin3e369_cycle.three_pairs`](proof/e227_to_e373_lift.v#L231), [`lin3e787_stop.turn_cases`](proof/e20_to_xh4_ser.v#L38) |
| 10 | the tenth visit | [`lin3e623_top.tenth`](proof/e573_to_e601_four.v#L166), [`lin3ybc_final.at_level`](proof/lin3ybc_final.v#L16) |
| 11 | the step, the start, the conclusion | [`lin3ybc_final.next`](proof/lin3ybc_final.v#L17), [`lin3z08_st.blank_start3`](proof/lin3z08_st.v#L18), [`lin3zl3_root.level4_ten`](proof/zl3_start_to_rear.v#L172), [`lin3ybc_final.never_halts`](proof/lin3ybc_final.v#L31) |
| 12 | the cuts of all rows; the cut of the root and the last turn | [`lin3xw7_top.calendar`](proof/exv_to_exv_dates.v#L124), [`lin3xw9_base.root_dates`](proof/exv_to_exv_dates.v#L17) |
| 13 | the induction over the rows | [`lin3xz1_pass.tower`](proof/xy2_to_xz1_pass.v#L567) |
| 14 | the last turn | [`lin3ya5_stops.last_visit`](proof/v20_to_ya5_stops.v#L660) |
| 15 | back over all rows; the contact row | [`lin3root_stop.over_contact`](proof/xv5_to_yb1_mroot.v#L34), [`lin3zh8_top.past`](proof/f80_to_zh8_top.v#L22) |
| 16 | the end on blank tape; the start of the next level; the new blocks | [`lin3e136_fs.blank_end`](proof/e52_to_e52_e2.v#L57), [`lin3v11_rear.enter`](proof/v06_to_x47_face.v#L56), [`lin3e96_ind.at_death`](proof/e74_to_e96_ind.v#L124), [`lin3e451_pairs.visit_loop`](proof/e21_to_e196_balance.v#L213) |
| 17 | how many blocks are left; the end of a child | [`lin3i05_law.left_count`](proof/e122_to_i44_rear.v#L233), [`lin3xy6_step.child_end`](proof/xy6_size_to_step.v#L47) |
| 18 | from the start of a level to the tenth visit | [`lin3e623_top.ten_visits`](proof/e573_to_e601_four.v#L319) |
| 19 | the size of the suffix | [`lin3f49_tail.history`](proof/e623_to_w03_size.v#L129), [`lin3f49_tail.tailWidth`](proof/e623_to_w03_size.v#L124) |

The worked example, the three ways to end in law 3, the lines of law 2 and the border of law 4 were also run on the plain machine for small sizes.
