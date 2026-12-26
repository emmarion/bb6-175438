From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3d24_leftend lin3e108_l1s lin3e111_item lin3e130_cy lin3e221_full lin3e452_place lin3e453_join lin3e455_front lin3e456_branch lin3e456_more lin3e457_open lin3e458_defs lin3e459_join lin3e459_msg lin3e459_word lin3e83_law lin3e84_seq lin3e91_chain lin3r_round lin3r_rules.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3e84_seq lin3e91_chain.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3d24_leftend lin3e453_join lin3e452_place lin3e108_l1s lin3e455_front lin3e83_law lin3e111_item lin3e456_more lin3e456_branch lin3e457_open lin3e458_defs lin3e459_join lin3e459_word lin3e221_full lin3e459_msg lin3e130_cy.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque Fb1R lin3e456_fit.residue tokJ lin3e196_train.sweptC lin3e196_train.dead lin3e455_op.lastA lin3e453_spec.last_side lin3e196_train.budget emitted6 frontGap.
Lemma first_two6 c Rt :
 c0 -[tm]->+ c ->
 TailZero 3 (Fb1R 3) 7839 4 frontGap (runsL 6 emitted6 Rt) c ->
 exists g, (3*Z.of_nat g=14-tokJ 6 7844 2)%Z /\ reaches6 input6 (at_row6 Rt) (paid6 g).
Proof.
 intros Pre End.
 destruct (sweep_zero 3 (Fb1R 3) 7839 4 frontGap (runsL 6 emitted6 Rt) c eq_refl End)
   as (g & D & W & G & n & Rep0 & B & Go).
 destruct (first_unit (Fb1R 3) g D) as (s & F & Step). rewrite branch6 in F.
 destruct (Step W G Rep0 (ls 0inf (map N.to_nat (pinchK 3) ++ lin3d24_leftend.KA)) n
   (remaining_side 6 7842 4 frontGap (runsL 6 emitted6 Rt))) as (V & H & k & Rep1 & Run & Eq).
 exists g. split;[exact D|]. exists s,V,H,k. unfold paid6,input6,left6,at_row6. split;[exact F|]. split;[exact Rep1|]. split.
 - rewrite Eq,Nat2Z.inj_add,B. reflexivity.
 - exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Pre Go) Run).
Qed.
Definition total6 g its := (paid_tags6 g its + Z.of_nat (ilen [XO old_obj6]))%Z.
Lemma cross_word6 Rt R total :
 frozenM 6 6974 1742 place6 (den R 0inf)=den Rt 0inf ->
 reaches6 after3 (den Rt 0inf) total ->
 reaches6 after_word (den R 0inf) (total+Z.of_nat (ilen [XO old_obj6])).
Proof.
 intros E H.
 assert (D:den Rt 0inf=itemsV [XO old_obj6] (den R 0inf)).
 { rewrite <-E. unfold old_obj6. exact (old_word 6 6972 1741 place6 R). }
 rewrite D in H. exact (consume _ _ _ _ _ _ pass_word H).
Qed.
Local Opaque place6 paid6 old_obj6.
