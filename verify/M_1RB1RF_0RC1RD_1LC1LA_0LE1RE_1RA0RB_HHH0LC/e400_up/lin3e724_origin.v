From L3 Require lin3e20_zone lin3e223_place lin3e257_div lin3e259_index lin3e271_full lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_link lin3e42_fast lin3e504_hist lin3e530_ledger lin3e548_cut lin3e549_bounds lin3e549_four lin3e549_second lin3e722_price lin3e724_tok.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e42_fast lin3e223_place lin3e257_div lin3e271_full lin3e722_price.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e39_link lin3e259_index lin3e504_hist lin3e530_ledger lin3e548_cut lin3e549_four lin3e549_bounds lin3e549_second lin3e724_tok.
Local Open Scope nat_scope.
Local Opaque lam2 kap2K due lin3e505_pay.exitPay token train_cost.
Lemma preceding k C v j :
 7<=k -> lin3e548_cut.firstOver k C -> 2<=v -> v<C -> j=markerAt 2 v ->
 earlyPrice (upperP k) (passAt lam2 (kap2K k) (due k 0) v j).
Proof.
 intros K F L U ->. unfold passAt. rewrite starting_at by lia.
 exact (earlier k C v K F L U).
Qed.
Local Transparent lam2.
Lemma lam2_min : (2<=lam2)%Z.
Proof. unfold lam2;lia. Qed.
Local Opaque lam2.
Theorem return_price k C u :
 7<=k -> lin3e548_cut.firstOver k C -> 4*u+7<C ->
 richToken (upperP k) (normalGap k u).
Proof.
 intros K F V. set (q:=4*u+3). set (j:=2*u+1).
 destruct (cycle_payments lam2 (kap2K k) (due k 0) lam2_min
   q j ltac:(unfold q,j;lia)) as (_ & B & D & X & _).
 set (v:=passAt lam2 (kap2K k) (due k 0) q j) in *.
 change (richToken (upperP k)
   (token (upperP k) (rdG lam2 (kap2K k) v)
     (train_cost (upperP k) (rbG lam2 (kap2K k) v) (rcG lam2 (kap2K k) v))-2)).
 rewrite <-B,<-D,<-X. apply returned_band.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=0);unfold q,j;lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=1);unfold q,j;lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=0);unfold q,j;lia.
Qed.
