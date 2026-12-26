From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d28_dd lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e772_res lin3e774_tail lin3e767_cross lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e35_kap lin3e772_index lin3e40_w4 lin3e38_lvl lin3e775_drop lin3e525_tick lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_room lin3e775_child lin3e777_clock lin3e777_path lin3e777_bill.
Local Open Scope Z_scope.
Definition switchBand p x := 15*chargeAt p x<=472*scale p.
Lemma instant_drop p x : ~firstBand p x ->
 priceSeek p x=(p,lowStart p x,KR p-3*x+6).
Proof.
 intro B. unfold firstBand in B.
 assert (E:(lowStart p x <? 0)=true).
 { apply Z.ltb_lt. unfold lowStart. pose proof (scale_pos p). lia. }
 unfold priceSeek. destruct p;[reflexivity|]. cbn [seek]. rewrite E. reflexivity.
Qed.
Lemma short_seed k x :
 let P:=PL k 3 in let h:=(k+9)%nat in let Y:=lowStart P x+scale (S P) in
 (3<=k)%nat -> x mod mZ h=c4h k -> ~firstBand P x -> switchBand P x ->
 shiftable P h Y P /\ 15*Y<8*scale P /\ 8*scale P<=15*(Y+scale (S P)) /\ Y<scale (S P).
Proof.
 intros P h Y K R Lo Hi.
 unfold firstBand in Lo. unfold switchBand in Hi.
 pose proof (P4_ka k K) as J. fold P in J.
 pose proof (scale_pos P).
 assert (Y1:Y=28*scale P-chargeAt P x) by (unfold Y,lowStart;rewrite scaleS;lia).
 assert (Y2:Y+scale (S P)=32*scale P-chargeAt P x) by (rewrite scaleS;lia).
 split;[|rewrite scaleS;lia].
 split;[unfold h;lia|].
 pose proof (seed_shift k x 28 K R) as F. cbv zeta in F. fold P h in F. rewrite <-Y1 in F.
 split;[exact (proj1 F)|]. split;[exact (proj2 F)|].
 rewrite Y2. apply (proj2 (seed_shift k x 32 K R)). fold P. lia.
Qed.
Theorem switch_child k x a b :
 let P:=PL k 3 in let h:=(k+9)%nat in let G:=(sixGap P-8)%N in
 (3<=k)%nat -> x mod mZ h=c4h k -> overPrice P x -> switchBand P x ->
 contactData P x G a b ->
 let '(n,T,v):=priceSeek P x in
 stopped P h (lowStart P x) n T v /\ shorter P a b G n T v.
Proof.
 intros P h G K R High Band C.
 destruct (Z_le_dec (15*chargeAt P x) (412*scale P)) as [Low|High2].
 - exact (price_child k x a b K R High Low C).
 - pose proof (price_drop k x a b K R High C) as Z. cbv zeta in Z. fold P h G in Z.
   rewrite (instant_drop _ _ High2) in Z |- *.
   destruct Z as [Stop Run]. split;[exact Stop|].
   unfold shorter. unfold stopped in Stop. cbv zeta in Stop.
   replace (P+(P-P))%nat with P in * by lia.
   set (T:=lowStart P x) in *.
   set (v:=KR P-3*x+6) in *.
   destruct Stop as (L & _ & _ & _ & _ & _ & D & A).
   destruct (child_top P ltac:(unfold h in L;lia)) as (Ok & Len & _ & Id & _).
   pose proof (third_digit k x K R) as (d & z & _ & _ & _ & M). fold P h in M.
   assert (Size:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
   { apply N2Z.inj_le. rewrite p4_NZ. unfold marginSize,scale in M. lia. }
   set (g0:=Z.to_N (reserve P T)) in *.
   assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord P))+Z.of_N g0= -T-2*Z.of_nat P-6).
   { change (cellsW (childWord P)) with (kapG 3 P). unfold g0. rewrite Z2N.id by lia.
     unfold reserve. lia. }
   destruct (short_seed k x K R High2 Band) as (Good & Def & Slope & U).
   fold P h T in Good,Def,Slope,U.
   assert (J:through h P P (childWord P) g0).
   { refine (run_short P h _ P Good P O P (childWord P) g0 _ ltac:(lia) ltac:(lia) Ok Len Id
       ltac:(unfold g0;lia) _ _).
     - rewrite A. exact (first_clock _ _ Def).
     - rewrite A. exact Slope.
     - rewrite A. exact U. }
   destruct (finish_switch P h P P T _ (childWord P) g0 2 v ltac:(unfold h in *;lia)
     Size ltac:(unfold h in L;lia) ltac:(lia) ltac:(unfold g0;lia) A J B)
     as (i & m & Cost & Path).
   exists i,m. split;[exact Cost|]. intros g l rr U0.
   eapply evstep_progress_trans;[exact (Run l (Dd *> [S0]^^(N.to_nat g) *> rr))|].
   unfold freshAt. replace (Z.to_nat (reserve P T)) with (N.to_nat g0) by (unfold g0;lia).
   exact (Path g l rr U0).
Qed.
