From BusyCoq Require TM.
From L3 Require lin3e757_bound.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e82_word lin3e96_ind lin3e36_res lin3e112_join lin3e137_cnt lin3e130_ind lin3e63_step lin3e109_cst lin3e72_ind lin3e206_single lin3e608_fold lin3e331_read lin3e92_inv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e108_l1s lin3e37_lean lin3e79_pop lin3e368_origin lin3e451_pairs lin3e478_moves lin3e705_end lin3e330_five lin3e706_join lin3e706_shape lin3e706_single lin3e710_plan lin3e332_append lin3e758_meter.
Import ListNotations.
From L3 Require Import lin3e395_join lin3e395_band lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition metFold m b t g R dst :=
 let G:=Z.to_N (lin3e109_cst.hOf (S m+2) (nnL m) mod 4) in
 exists X n, Rep (sEA m b) X G /\
 dst=counted m (sEA m b) X G n (incoming m t g R) /\
 meter (initial_width m b) (sEA m b) X G n.
Theorem met_singleton_fold m Fb0 n Gx R cf :
 Nat.even m=true -> expOK (i0K (S m+2)+(nnL m-2)) (n+1) ->
 single m Fb0 n Gx [] R cf ->
 exists dst,cf -[tm]->+ dst /\ metFold m Fb0 n Gx R dst.
Proof.
 intros Em E (Hn1 & HI).
 set (m0:=S m). set (l:=seqL m). set (ka:=(m0+2)%nat).
 set (nn:=(lin3e63_step.kOf l-i0K ka-1)%nat).
 destruct (measured_join m Fb0 n Gx [] R cf Em Hn1 HI) as (X & n1 & A0 & A1 & A2 & Eq & A3).
 fold m0 l ka nn in A1,A2,A3.
 assert (J:nnL m=nn) by (unfold nnL;rewrite Em;reflexivity).
 fold m0 ka in E. rewrite J in E.
 rewrite (lead_ok ka nn n Gx R ltac:(unfold ka;lia) E) in A3.
 set (h:=lin3e109_cst.hOf ka nn) in *.
 assert (Hm4 : 0 <= h mod 4 < 4) by (apply Z.mod_pos_bound; lia).
 assert (HR : Rep (sEA m Fb0) X (Z.to_N (h mod 4))).
 { unfold Rep, sEA. fold m0 l ka nn. cbv zeta. fold h. split; [intro E0; subst X; discriminate A1|]. split; [exact A1|].
   split; [reflexivity|]. unfold Eh. cbn [hv]. lia. }
 eexists. split;[exact A3|].
 unfold metFold,incoming. rewrite J. fold m0 ka h.
 exists X,(N.to_nat n1). split;[exact HR|]. split.
 2: { apply meter_start;[exact HR|]. unfold lin3e757_bound.span.
      rewrite (measured_width m Fb0 X n1 (h mod 4) A1 (proj1 Hm4) Eq). lia. }
 unfold counted,sEA. cbn [cfgS]. fold m0 l ka nn h.
 rewrite (endE1 X _ _ _ _ A0 A1),N2Nat.id.
 replace (N.to_nat (Z.to_N (h mod 4))) with (Z.to_nat (h mod 4)) by lia. reflexivity.
Qed.
Local Open Scope nat_scope.
Theorem met_keep_single n Fb h a t c g R :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCount m=1 ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 lastWith n (Lres m Fb) h a t g R c ->
 exists dst,c -[tm]->+ dst /\ metFold m Fb 3 (L6K k) (rearRuns n h a t g R) dst.
Proof.
 intros m k E One I N Start.
 unfold lastWith in Start. fold m k in Start.
 pose proof (terminal_index n h a I N) as Z.
 pose proof (final_exp m) as Exp. cbv zeta in Exp.
 fold m in Z. unfold endIndex in Z,Exp. rewrite One in Z,Exp.
 replace (nnL m+1-1) with (nnL m) in Z,Exp by lia.
 fold k m in Start. rewrite Z,One in Start.
 unfold residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 pose proof (retain_single m Fb (tailSeed m+1) (trlG k g (finalPlan n h))
   (rearRuns n h a t g R) c E ltac:(lia) Start) as H.
 destruct (met_singleton_fold m Fb (tailSeed m+1) _ _ _ E Exp H) as (dst & Run & End).
 assert (P:finalPlan n h<>[]).
 { intro J. apply (f_equal (@length _)) in J. unfold finalPlan in J. rewrite plan_length in J. discriminate. }
 rewrite (reset_G k g _ P) in End. unfold tailSeed in End. rewrite E,One in End.
 exists dst. exact (conj Run End).
Qed.
