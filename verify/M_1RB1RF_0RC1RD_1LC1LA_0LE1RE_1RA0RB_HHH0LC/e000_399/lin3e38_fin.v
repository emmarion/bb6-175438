From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e12_unit2 lin3e20_zone lin3e27_geo lin3e34_tr lin3e35_kap lin3e38_sz lin3e38_lvk lin3e38_k2 lin3e38_win.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition D02K (ka : nat) : Z := 12 * Z.of_nat (Pnx (PK ka)) + 16.
Definition M2K (ka : nat) : Z := (4 ^ Z.of_nat (Pnx (PK ka)) - (12 * Z.of_nat (Pnx (PK ka)) + 16)) / 4.
Definition lo2K (ka : nat) : Z := Z.of_N (RloN2 (Pnx (PK ka))).
Theorem lvk2_K ka : (3 <= ka)%nat ->
  LvK (Pnx (PK ka)) (ka + 5) (c2K ka) lam2 (kap2K ka) (lo2K ka) (M2K ka) false (ka + 5) (D02K ka).
Proof.
  intro Hk. exact (LvK_R (Pnx (PK ka)) (regP2 ka Hk) (ka + 5) (c2K ka) lam2 (kap2K ka) false (ka + 5) ltac:(unfold lam2; lia)
                     (wok2_K ka Hk) (mwin2_K ka Hk)).
Qed.
