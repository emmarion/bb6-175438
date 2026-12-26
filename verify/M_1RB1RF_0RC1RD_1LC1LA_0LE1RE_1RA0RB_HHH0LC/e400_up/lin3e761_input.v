From L3 Require lin3e23_seq lin3e29_chain lin3e56_memo lin3e63_step lin3e65_lock lin3e65_tp lin3e69_seq lin3e69_stop lin3e71_step lin3e76_odd lin3e95_odd.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e23_seq lin3e29_chain lin3e56_memo lin3e63_step lin3e65_tp lin3e65_lock lin3e69_seq lin3e71_step lin3e69_stop lin3e76_odd lin3e95_odd.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque lp lin3e35_kap.P0K lin3e65_const.aL.
Unset Lia Cache.
Unset Nia Cache.
Lemma input_bounds m l fb : (1<=m)%nat -> Nat.odd m=true -> RealL m l ->
 let p:=lp l in let k:=lin3e63_step.kOf l in
 let G:=Z.to_N (cUA (lc l)+zA p (lc l) (lgA l) (lgB l) k) in
 let g:=FbQ p (lc l) (KfL p) (m+2) (lgA l) (lgB l) 0 fb k in
 Z.of_N G<=32*4^Z.of_nat p /\ Z.of_N g<=65536*16^Z.of_nat p+4.
Proof.
 intros H O R p k G g.
 destruct (wJ_odd m l H O R fb) as (r & M & _ & _ & _ & _ & Y).
 fold p k G g in Y.
 pose proof R as (_ & HN & HL & _).
 pose proof (y_odd m l H HN HL O) as B.
 pose proof (kOf_ge2 m l H HN HL) as K.
 unfold lin3e65_tp.GsL in B. fold p k in B,K. replace (S (Nat.pred k)) with k in B by lia. fold G in B.
 assert (T:0<=TsZ p (KfL p) G).
 { pose proof (lev_am m l H HN HL).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (S p)) ltac:(lia)).
   pose proof (Z.pow_nonneg 16 (Z.of_nat k) ltac:(lia)). lia. }
 split.
 - destruct (EvF_lv m l H HN HL) as [E _].
   pose proof (lev_L4 m l H HN HL) as L. pose proof (lev_am m l H HN HL).
   fold p in E,L. unfold TsZ in T. rewrite E,L in T.
   rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in T by lia. lia.
 - unfold YsZ in Y.
   pose proof (EvES15 p (TsZ p (KfL p) G+2)) as E.
   assert (U:0<=1920*4^Z.of_nat p*(TsZ p (KfL p) G+2)).
   { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia]. }
   pose proof (Z.pow_nonneg 16 (Z.of_nat p) ltac:(lia)). clear - Y E U H0. lia.
Qed.
