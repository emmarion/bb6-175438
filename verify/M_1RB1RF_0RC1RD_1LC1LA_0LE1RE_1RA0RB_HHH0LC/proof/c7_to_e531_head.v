(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e37_to_e127_toti r2_to_r6_sym.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e38_win.
Import lin3e20_zone lin3e35_kap lin3e37_winc lin3e38_sz lin3e38_k2.
Local Open Scope Z_scope.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P2 := Pnx (PK ka).
Let HR2 : RegSz P2. Proof. exact (regP2 ka Hk). Qed.
Lemma P2_u : 3 * Z.of_nat P2 = 184 * 4 ^ Z.of_nat ka - 40.
Proof. pose proof (P_u ka Hk) as E. unfold P2, Pnx. lia. Qed.
Lemma P2_ka : (4 * ka + 30 <= P2)%nat.
Proof. pose proof (P_ka ka Hk). unfold P2, Pnx. lia. Qed.
End K.
End lin3e38_win.
