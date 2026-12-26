From L3 Require lin3e41_fin lin3e41_tow lin3e503_direct lin3e525_tick lin3ex6u_c_h22_four lin3h17_limit lin3h20_admt lin3h22_values lin3x03_pay lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h17_limit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e503_direct lin3e41_fin lin3e525_tick lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due lin3e257_exit.exitR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e237_amount.budget3 lin3e504_age.aged.
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem origin_fourth ka : (9<=ka<=ka)%nat ->
 let d:=d3K ka 0 0 0 in
 let x2:=@amountAt true ka 2 in let x3:=@amountAt true ka 3 in let x4:=@amountAt true ka 4 in
 budgeted d x4 [x3;4*x3-3*x2] /\
 lastPaid (dP d) x4 [x3;4*x3-3*x2]=4*(4*x4-3*x3)-3*(4*x3-3*x2) /\
 merge_test (dP d) (dD0 d) (4*(4*x4-3*x3)-3*(4*x3-3*x2)).
Proof.
 intro K.
 assert (S2:(lin3x15_pay.anyDate ka 2)%nat) by (exact I).
 exact (@lin3ex6u_c_h22_four.fourth_tests true ka ltac:(lia) S2 (lin3h17_limit.origin_small ka 48 ltac:(lia) ltac:(lia))
   (lin3h20_admt.origin_digit ka ltac:(lia))).
Qed.
