From L3 Require lin3e109_cst lin3e109_num lin3e136_gap lin3e35_cst lin3e83_law lin3e89_tokj lin3s7_blk.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e82_word lin3e93_sweep lin3e107_cfold lin3e112_cls lin3e112_join lin3e121_ind lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3f77_gap lin3e35_kap lin3e36_res.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition hBound (ka:nat) : Z :=
 2^(4*Z.of_nat (P0K ka)+9)+3*2^(Z.of_nat (P0K ka)+3)+64*4^Z.of_nat ka+19.
Lemma hOf_upper ka nn : lin3e109_cst.hOf ka nn<=hBound ka.
Proof.
 unfold lin3e109_cst.hOf,hBound.
 pose proof (lin3e109_num.tokJ2_bounds ka (i0K ka+(nn-2)) ltac:(unfold i0K;lia)) as H. cbv zeta in H.
 destruct H as [_ H].
 pose proof (lin3e89_tokj.Bq_pos ka) as B.
 assert (Y:0<=1479*lin3e83_law.cqK ka*16^Z.of_nat (i0K ka+(nn-2))).
 { unfold lin3e83_law.cqK,lin3e83_law.uK.
   pose proof (Z.pow_nonneg 4 (Z.of_nat ka) ltac:(lia)).
   pose proof (Z.pow_nonneg 16 (Z.of_nat (i0K ka+(nn-2))) ltac:(lia)). nia. }
 unfold lin3e83_law.uK in H.
 set (Yy:=1479*lin3e83_law.cqK ka*16^Z.of_nat (i0K ka+(nn-2))) in *.
 set (b:=lin3e83_law.Bq ka) in *.
 set (a1:=2^(4*Z.of_nat (P0K ka)+9)) in *. set (a2:=2^(Z.of_nat (P0K ka)+3)) in *.
 set (a3:=4^Z.of_nat ka) in *. set (tk:=lin3e83_law.tokJ ka (i0K ka+(nn-2)) 2) in *.
 assert (YB:Yy<=Yy*b) by (clear - Y B;nia).
 clearbody Yy b a1 a2 a3 tk. clear - H YB Y. lia.
Qed.
Theorem entryK_upper m : Nat.even m=false ->
 entryK m<=hBound (S m+2)+29*Z.of_nat (qE m)+60.
Proof.
 intro Em. unfold entryK.
 set (u:=lin3e91_chain.Fb1R m).
 destruct (eb_seq m u Em) as (Q1 & _ & _ & Q4 & _ & _ & Q7 & _). cbv zeta in Q1,Q4,Q7.
 pose proof (costL_pos m u Em) as Cp.
 pose proof (hOf_upper (S m+2) (nnE m)) as Hu.
 pose proof (lin3e112_cls.SW_le (qE m)) as Sw.
 assert (Cl:(clS (scE m u) (WcE m)<=9*qE m+20)%nat).
 { cbn [clS]. rewrite lin3e136_gap.cl_P by (discriminate || reflexivity).
   pose proof (lin3e35_cst.cellsW_le (WcE m)) as Cw. rewrite lin3s7_blk.blkN_length in *. cbn [lin3e82_word.hc].
   assert (T:(tlen (kT K1)<=8)%nat) by (cbn;lia). clear - Cw T. lia. }
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (qE m)) ltac:(lia) ltac:(lia)) as Dp.
 clear - Q1 Q4 Q7 Cp Hu Sw Cl Dp. lia.
Qed.
