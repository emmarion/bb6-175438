From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e224_margin lin3e221_loop lin3e224_class lin3e221_next lin3e368_origin lin3e35_kap lin3e36_res lin3e372_entry lin3e368_opening lin3e374_dates lin3e259_block lin3e83_law lin3e35_hcr.
Import ListNotations.
From L3 Require Import lin3e283_test lin3e420_clock lin3e390_bits lin3e289_lower.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bare_window n :
 let ka:=level n in let irr:=branch n in
 2<=n -> initialTests n ->
 window ka (indexB irr 24 336) (waitB irr 24 336) 350.
Proof.
 intros ka irr N ((E & _) & _). fold ka in E.
 assert (K:6<=ka) by (unfold ka,level;lia).
 assert (P:(30000<=Z.of_nat (P0K ka))%Z).
 { pose proof (PZ ka ltac:(lia)).
   pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
   pose proof (Z.pow_le_mono_r 4 6 (Z.of_nat ka) ltac:(lia) ltac:(lia)) as L.
   change (4096<=4^Z.of_nat ka)%Z in L. lia. }
 unfold window,largeExp,lin3e224_margin.margin,smallIndex,lin3e83_law.pK in *.
 unfold indexB,waitB,indexAt,waitingAt,pairsAt,atIndex,atWait,lin3e368_origin.origin in *.
 fold irr in E. destruct irr;lia.
Qed.
Lemma bare_clock :
 synced 3 fourMode 336 255 /\
 covers 0 3 fourMode 336 255 12200%Z /\ covers 0 3 fourMode 336 256 12200%Z.
Proof. vm_compute. repeat split;try lia;try discriminate. Qed.
Lemma call591 d f g e a :
 appendRow [d;f;g;e] a fourMode (336+255)<>[].
Proof. discriminate. Qed.
