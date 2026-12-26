From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e228_loop lin3e224_margin lin3e221_loop lin3e224_class lin3e221_next lin3e236_turns lin3e137_cnt lin3e368_origin lin3e35_kap lin3e36_res lin3e372_entry lin3e368_opening lin3e374_dates lin3e375_size lin3e259_block lin3e237_amount lin3e238_guard lin3e238_cross lin3e240_size lin3e240_guard.
Import ListNotations.
From L3 Require Import lin3e377_budget lin3e243_guard lin3e83_law lin3e35_hcr.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma second_guards n :
 let ka:=level n in let irr:=branch n in let k:=pairsB irr 2 4 in
 let i:=indexB irr 2 4 in let t:=waitB irr 2 4 in
 initialTests n ->
 16*2+2*(ka+7)+2+6+8*t<=4*i /\
 2*(k+32)<=cntA (S n) irr /\ window ka i t 21.
Proof.
 intros ka irr k i t ((E & _) & _). fold ka in E.
 assert (K:4<=ka) by (unfold ka,level;lia).
 assert (P:(1959<=Z.of_nat (P0K ka))%Z).
 { pose proof (PZ ka ltac:(lia)).
   pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
   pose proof (Z.pow_le_mono_r 4 4 (Z.of_nat ka) ltac:(lia) ltac:(lia)) as L.
   change (256<=4^Z.of_nat ka)%Z in L. lia. }
 assert (J:2*(k+32)<=cntA (S n) irr).
 { destruct (kL_form (S n)) as (q & b & Q & M & B & C). unfold k,pairsB,pairsAt,lin3e368_origin.origin,cntA.
   destruct irr, (Nat.even (S n));lia. }
 unfold window,largeExp,lin3e224_margin.margin,smallIndex,lin3e83_law.pK in *.
 unfold i,t,indexB,waitB,indexAt,waitingAt,pairsAt,atIndex,atWait,lin3e368_origin.origin in *.
 fold irr in E. destruct irr;lia.
Qed.
Lemma reentry_scale n :
 let ka:=level n in let q:=even4 ka in let p:=middleSize n in
 scales4 q p.
Proof.
 intros ka q p. unfold p,middleSize. destruct (branch n).
 - exact (fourth_scale n).
 - exact (scale_regular ka).
Qed.
Lemma shift_one n rs y :
 let ka:=level n in let irr:=branch n in let i:=indexB irr 2 4 in let t:=waitB irr 2 4 in
 initialTests n -> length rs=2 -> ready4 ka i t rs y ->
 allows3 ka (lam3*budget3 ka (last rs 0%Z)+kap3K ka)%Z.
Proof.
 intros ka irr i t Test L Ready.
 pose proof (second_guards n Test) as (E & _ & W).
 exact (shift_guard ka i t rs y 21 1 ltac:(unfold ka,level;lia)
    ltac:(intro N0;rewrite N0 in L;discriminate) (proj1 (proj1 Ready)) W
    ltac:(rewrite L;lia) ltac:(change (16*2+2*(ka+7)+2+6+8*t<=4*i) in E;rewrite L;lia)).
Qed.
