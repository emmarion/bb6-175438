From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e224_margin lin3e221_loop lin3e224_class lin3e221_next lin3e137_cnt lin3e368_origin lin3e35_kap lin3e36_res lin3e372_entry lin3e368_opening lin3e374_dates lin3e259_block.
Import ListNotations.
From L3 Require Import lin3e83_law lin3e35_hcr.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma date_four_guards n :
 let ka:=level n in let irr:=branch n in let k:=pairsB irr 2 4 in
 let i:=indexB irr 2 4 in let t:=waitB irr 2 4 in
 initialTests n ->
 16*2+2*(ka+7)+2+6+8*t<=4*i /\
 2*(k+28)<=cntA (S n) irr /\ window ka i t 16.
Proof.
 intros ka irr k i t ((E & _) & _). fold ka in E.
 assert (K:4<=ka) by (unfold ka,level;lia).
 assert (P:(1959<=Z.of_nat (P0K ka))%Z).
 { pose proof (PZ ka ltac:(lia)).
   pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
   pose proof (Z.pow_le_mono_r 4 4 (Z.of_nat ka) ltac:(lia) ltac:(lia)) as L.
   change (256<=4^Z.of_nat ka)%Z in L. lia. }
 assert (J:2*(k+28)<=cntA (S n) irr).
 { destruct (kL_form (S n)) as (q & b & Q & M & B & C). unfold k,pairsB,pairsAt,lin3e368_origin.origin,cntA.
   destruct irr, (Nat.even (S n));lia. }
 unfold window,largeExp,lin3e224_margin.margin,smallIndex,lin3e83_law.pK in *.
 unfold i,t,indexB,waitB,indexAt,waitingAt,pairsAt,atIndex,atWait,lin3e368_origin.origin in *.
 fold irr in E. destruct irr;lia.
Qed.
