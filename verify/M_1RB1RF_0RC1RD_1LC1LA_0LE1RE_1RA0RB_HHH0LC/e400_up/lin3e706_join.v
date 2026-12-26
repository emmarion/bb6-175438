From BusyCoq Require TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e82_word lin3e96_ind lin3e9_inv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e130_ind lin3e63_step lin3e112_join lin3e36_res lin3e109_cst lin3e72_ind lin3e206_single lin3e608_fold lin3e331_read lin3e92_inv lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition incoming m t g R rr :=
 let k:=(S m+2)%nat in
 trailR (lin3e331_read.lead k (nnL m) t g) (den R rr).
Definition atFold m b t g R dst :=
 let G:=Z.to_N (lin3e109_cst.hOf (S m+2) (nnL m) mod 4) in
 exists X n, Rep (sEA m b) X G /\
 dst=counted m (sEA m b) X G n (incoming m t g R).
Theorem singleton_fold m Fb0 n Gx R cf :
 Nat.even m=true -> expOK (i0K (S m+2)+(nnL m-2)) (n+1) ->
 single m Fb0 n Gx [] R cf ->
 exists dst,cf -[tm]->+ dst /\ atFold m Fb0 n Gx R dst.
Proof.
 intros Em E (Hn1 & HI).
 set (m0:=S m). set (l:=seqL m). set (ka:=(m0+2)%nat).
 set (nn:=(lin3e63_step.kOf l-i0K ka-1)%nat).
 destruct (EA_join m Fb0 n Gx [] R cf Em Hn1 HI) as (X & n1 & A0 & A1 & A2 & A3).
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
 unfold atFold,incoming. rewrite J. fold m0 ka h.
 exists X,(N.to_nat n1). split;[exact HR|].
 unfold counted,sEA. cbn [cfgS]. fold m0 l ka nn h.
 rewrite (endE1 X _ _ _ _ A0 A1),N2Nat.id.
 replace (N.to_nat (Z.to_N (h mod 4))) with (Z.to_nat (h mod 4)) by lia. reflexivity.
Qed.
