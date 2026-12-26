From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d24_leftend.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e111_item lin3e123_tg lin3e123_chk lin3e9_inv lin3e108_l1s lin3e457_open lin3e458_defs lin3e458_shape lin3e452_place lin3e130_cy lin3e107_cfold lin3e459_render lin3e459_msg lin3e196_train lin3e455_op lin3e91_chain lin3e84_seq lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition left6 := ls 0inf (map N.to_nat (pinchK 3) ++ lin3d24_leftend.KA).
Definition paid6 g := (budget 3 (Fb1R 3)+Z.of_nat (olen1 (dead 3 (Fb1R 3)))+
 Z.of_nat (olen1 (lastA 6 g)))%Z.
Definition reaches6 (t:cst) (r:side) (total:Z) :=
 exists s W G n, fitsT s (toT t) /\ Rep s W G /\
 Z.of_nat (n+clS s W+N.to_nat G)=total /\
 c0 -[tm]->+ cfgS s W left6 n ([S0]^^(N.to_nat G) *> r).
Lemma consume t t' obj len r total :
 (forall s, fitsT s (toT t) -> exists dst, fitsT dst (toT t') /\ StepOKC s obj len dst) ->
 reaches6 t (obj r) total -> reaches6 t' r (total+Z.of_nat len).
Proof.
 intros Law (s & W & G & n & F & Rep0 & B & H).
 destruct (Law s F) as (dst & F1 & Run).
 destruct (Run W G Rep0 left6 n r) as (V & K & p & Rep1 & Walk & Eq).
 exists dst,V,K,p. split;[exact F1|]. split;[exact Rep1|]. split.
 - rewrite Eq,Nat2Z.inj_add,B. reflexivity.
 - exact (progress_evstep_trans _ _ _ _ H Walk).
Qed.
Definition at_row6 Rt := remaining_side 6 7842 4 frontGap (runsL 6 emitted6 Rt).
Definition paid_items6 g its := (paid6 g+Z.of_nat (ilen its))%Z.
Definition paid_tags6 g its := (paid_items6 g its+Z.of_nat (ilen last_markers))%Z.
Local Opaque entryGap pending6 output6 frontGap emitted6.
Theorem run434 Rt (total:Z) :
 reaches6 input6 (at_row6 Rt) total ->
 exists its, at_row6 Rt=itemsV its (trailR (pending6 entryGap) (den Rt 0inf)) /\
 reaches6 output6 (trailR (pending6 entryGap) (den Rt 0inf)) (total+Z.of_nat (ilen its)) /\
 reaches6 after3 (den Rt 0inf) (total+Z.of_nat (ilen its)+Z.of_nat (ilen last_markers)).
Proof.
 intros (s & W & G & n & F & Rep0 & B & H).
 destruct (pass434 s Rt F) as (its & dst & Fits & Eq & Step).
 unfold at_row6 in H. rewrite Eq in H.
 destruct (Step W G Rep0 left6 n (trailR (pending6 entryGap) (den Rt 0inf))) as (V & K & p & Rep1 & Walk & E).
 exists its. split;[exact Eq|].
 assert (D:reaches6 output6 (trailR (pending6 entryGap) (den Rt 0inf)) (total+Z.of_nat (ilen its))).
 { exists dst,V,K,p. split;[exact Fits|]. split;[exact Rep1|]. split.
   - rewrite E,Nat2Z.inj_add,B. reflexivity.
   - exact (progress_evstep_trans _ _ _ _ H Walk). }
 split;[exact D|]. exact (consume _ _ _ _ _ _ pass3 D).
Qed.
