From L3 Require lin3b1_jump lin3e17_law lin3e21_chk lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e36_resK lin3e77_real.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e21_chk lin3e35_kap lin3e36_res lin3e36_resK lin3e21_res lin3e21_pass lin3e77_real lin3e17_law.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque lin3e56_memo.lp P0K lin3e65_const.aL.
Unset Lia Cache.
Unset Nia Cache.
Lemma gap_upper ka nn : (3<=ka)%nat -> fitsK ka nn ->
 Z.of_N (gapEnd ka nn 4)<=32*4^Z.of_nat (P0K ka)+10.
Proof.
 intros Hk Hfit. pose proof (resB_ok ka nn Hk Hfit) as HB.
 destruct (resB_parts _ _ _ _ _ _ _ _ HB) as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & _).
 destruct (res_pass _ _ _ _ _ (kcK ka) HP HC HG0 Hdiv Hmax Hlt Hwin nn (le_n _)) as (_ & _ & R & _).
 set (p:=P0K ka) in *.
 pose proof (lin3e17_law.LpN_Z (S p)) as A. pose proof (lin3e17_law.LpN_Z p) as B.
 rewrite LpN_eq,!Nat2Z.inj_succ in A. rewrite !Z.pow_succ_r in A by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in B by lia.
 rewrite <-N_nat_Z,<-gapEnd_nat. unfold nk,lin3e21_pass.s0N.
 fold p. clear - A B R. lia.
Qed.
