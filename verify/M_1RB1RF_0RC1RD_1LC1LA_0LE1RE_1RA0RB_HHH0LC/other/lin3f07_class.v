From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e50_btrain lin3e53_link.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3d38_level0 lin3e17_val lin3e25_body.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3c3_marker lin3e84_seq lin3e96_ind lin3b1_jump lin3e91_chain lin3e107_cfold lin3e112_cls lin3e112_join lin3e91_irr lin3e121_irr lin3e121_ind lin3e51_blife lin3e60_c0 lin3e23_body lin3e51_wakef lin3f07_parent lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tailX (q g:nat) (rr:side) : side :=
 retS (lin3e51_blife.dstk (q-1)) (rs [T0] ([S1] *> [S0]^^g *> rr)).
Lemma tailX_train q g rr : 1<=q ->
 mk6 *> [S0]^^0 *> tailX q g rr=
 trainR (map N.to_nat (lin3e17_val.dtsN q)) (lin3e50_btrain.Db *> [S0]^^g *> rr).
Proof.
 intro Hq. unfold tailX. rewrite lin3e60_c0.dts_dtsN. replace q with (S (q-1)) at 2 by lia.
 exact (lin3e60_c0.tail_train (q-1) _).
Qed.
Lemma Fin_tailX q g rr : lin3e25_body.Fin rr -> lin3e25_body.Fin (tailX q g rr).
Proof.
 intro F. apply lin3e53_link.Fin_retS. rewrite rs_flat. apply lin3e25_body.Fin_app.
 apply (lin3e25_body.Fin_app [S1]). apply lin3e25_body.Fin_pow. exact F.
Qed.
Theorem pinch_irr_tail n a q g rr :
 IrrL n a (FarE 1 q g) -> lin3e25_body.Fin rr ->
 exists gd:nat,Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n a) (dtsN q) /\
 lin3d38_level0.Barr0 (retS (map N.to_nat (pinchK n))
   ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^0 *> tailX q g rr)) -[tm]->+
 DthAt (S n) (Z.to_N (Fb1I (S (S n)) (seqL (S n)) (Fb0of n a) (dtsN q))) true gd
   (lin3e51_wakef.fzB (PbS n q) ([S1] *> [S0]^^(N.to_nat (Z.to_N (Z.of_nat g-costS n a q))) *> rr)).
Proof.
 intros HI HF. destruct HI as (Hc & Hq4 & Hsz & HF4 & Hmod & Hcost).
 pose proof (pinch_seq n a 0 (tailX q g rr) Hc (Fin_tailX q g rr HF)) as R0.
 rewrite (tailX_train q g rr ltac:(lia)) in R0 at 2.
 assert (Hcost':(costS n a q<=Z.of_N (N.of_nat g))%Z) by (rewrite nat_N_Z;exact Hcost).
 assert (Eg':Z.to_nat (Z.of_N (N.of_nat g)-costS n a q)=N.to_nat (Z.to_N (Z.of_nat g-costS n a q)))
   by (rewrite nat_N_Z;lia).
 destruct (Nat.even n) eqn:En.
 - assert (Ho:Nat.odd (S n)=true) by (rewrite Nat.odd_succ;exact En).
   destruct (irrL_seq_even (S n) (Fb0of n a) q (N.of_nat g) _ Ho HF4 Hmod Hq4 Hsz Hcost' HF) as (gd & Eg & R).
   rewrite Nat2N.id,Eg' in R. unfold Fb0of in R. pose proof (progress_trans _ _ _ _ R0 R) as RR.
   exists gd. split;[exact Eg|].
   rewrite (DthAt_Ei (S n) _ gd _ (evS_f n En)). unfold DthE,Fb0of. exact RR.
 - assert (He:Nat.even (S n)=true) by exact (evS_t n En).
   destruct (irrL_seq_odd (S n) (Fb0of n a) q (N.of_nat g) _ He HF4 Hmod Hq4 Hsz Hcost' HF) as (gd & Eg & R).
   rewrite Nat2N.id,Eg' in R. unfold Fb0of in R. pose proof (progress_trans _ _ _ _ R0 R) as RR.
   exists gd. split;[exact Eg|].
   rewrite (DthAt_Oi (S n) _ gd _ He). unfold DthO,Fb0of. exact RR.
Qed.
Definition ggR m Fb (len:nat) (st:sst) : Z :=
 (Z.of_nat (2+clS (scE m Fb) (WcE m)+GE m Fb+len)+endGap st-3+kEB m Fb
  -21-8*Z.of_nat (Lp (qE m))-4*Z.of_nat (qE m))%Z.
