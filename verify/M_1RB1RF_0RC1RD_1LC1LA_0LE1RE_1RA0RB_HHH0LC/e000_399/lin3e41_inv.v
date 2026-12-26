From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e35_kap lin3e36_resK lin3e38_cyc lin3e38_inv lin3e15_inst.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section L2T.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Hypothesis HL1 : L1C ka.
Variables (h2 : nat) (c2 kap2 lo2 M2 : Z) (ent : bool) (k02 : nat) (D02 : Z).
Hypothesis HL2 : L2C ka h2 c2 kap2 lo2 M2 ent k02 D02.
Variables kc0 jc kk : nat.
Variable dsU : list ldat.
Definition d2T : ldat := mkLd ucfz (Pnx (PK ka)) h2 c2 lam2 kap2 lo2 M2 ent k02 D02 kc0 jc kk.
End L2T.
