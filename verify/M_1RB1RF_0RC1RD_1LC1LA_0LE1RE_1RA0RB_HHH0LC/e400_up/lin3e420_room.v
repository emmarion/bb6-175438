From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e224_margin lin3e221_loop lin3e224_class lin3e221_next lin3e229_window lin3e368_origin lin3e35_kap lin3e36_res lin3e372_entry lin3e368_opening lin3e374_dates lin3e259_block lin3e83_law lin3e35_hcr lin3e245_window.
Import ListNotations.
From L3 Require Import lin3e283_test lin3e267_law lin3e272_lift lin3e420_clock lin3e390_bits lin3e289_lower lin3e288_profile lin3e392_lift lin3e419_tune lin3e288_table.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma four_window n :
 let ka:=level n in let irr:=branch n in
 2<=n -> initialTests n ->
 window ka (indexB irr 24 144) (waitB irr 24 144) 238.
Proof.
 intros ka irr N ((E & _) & _). fold ka in E.
 assert (K:6<=ka) by (unfold ka,level;lia).
 assert (P:(20000<=Z.of_nat (P0K ka))%Z).
 { pose proof (PZ ka ltac:(lia)).
   pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
   pose proof (Z.pow_le_mono_r 4 6 (Z.of_nat ka) ltac:(lia) ltac:(lia)) as L.
   change (4096<=4^Z.of_nat ka)%Z in L. lia. }
 unfold window,largeExp,lin3e224_margin.margin,smallIndex,lin3e83_law.pK in *.
 unfold indexB,waitB,indexAt,waitingAt,pairsAt,atIndex,atWait,lin3e368_origin.origin in *.
 fold irr in E. destruct irr;lia.
Qed.
Lemma four_clock :
 synced 3 fourMode 144 191 /\
 covers 0 3 fourMode 144 191 8200%Z /\ covers 0 3 fourMode 144 192 8200%Z.
Proof. vm_compute. repeat split;try lia;try discriminate. Qed.
Lemma call335 d f g e a :
 appendRow [d;f;g;e] a fourMode (144+191)<>[].
Proof. discriminate. Qed.
Lemma four_uniform ka w :
 3<=ka -> lifts ka 3 -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 uniform 3 (payTable ka w).
Proof.
 intros K L M Gate. apply (standard_uniform ka 3 3 w 3 K L M).
 intros [|i] B;[exact (fourth_gates ka w K Gate)|lia].
Qed.
