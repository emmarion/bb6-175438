(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e38_to_e239_charge d0_to_e18_cycle e39_to_e311_floor e108_to_xv8_fall.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e40_reg.
Import lin3e104_cst lin3e40_lvg lin3e108_end.
Theorem LvG_R n h c lam : SzOK n -> 2 <= lam -> window n h c ->
  LvG n h c lam (9 * Z.of_nat n + 111) ((4 ^ Z.of_nat n - (12 * Z.of_nat n + 16)) / 4).
Proof.
  intros Sz Hlam W. pose proof (proj1 Sz) as HR. pose proof (proj1 (wide_bounds n HR)) as A.
  split; [exact Sz|]. split; [exact Hlam|]. split; [lia|]. split; [|lia].
  intros r C B. apply (LandOb_W n h c (9 * Z.of_nat n + 111) HR W ltac:(lia) r C). lia.
Qed.
End lin3e40_reg.

Module lin3e38_fin.
Import lin3e20_zone lin3e35_kap.
Definition D02K (ka : nat) : Z := 12 * Z.of_nat (Pnx (PK ka)) + 16.
Definition M2K (ka : nat) : Z := (4 ^ Z.of_nat (Pnx (PK ka)) - (12 * Z.of_nat (Pnx (PK ka)) + 16)) / 4.
Definition lo2K (ka : nat) : Z := 9 * Z.of_nat (Pnx (PK ka)) + 111.
End lin3e38_fin.
