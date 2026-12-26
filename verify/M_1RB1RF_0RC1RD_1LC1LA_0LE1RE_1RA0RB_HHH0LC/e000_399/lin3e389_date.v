From L3 Require lin3e221_loop lin3e221_next lin3e224_class lin3e224_margin lin3e228_loop lin3e259_block lin3e263_age lin3e283_age lin3e35_hcr lin3e35_kap lin3e368_opening lin3e368_origin lin3e36_res lin3e372_entry lin3e374_dates lin3e83_law.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e224_margin lin3e221_loop lin3e224_class lin3e221_next lin3e368_origin lin3e35_kap lin3e36_res lin3e372_entry lin3e368_opening lin3e374_dates lin3e263_age lin3e283_age lin3e259_block lin3e83_law lin3e35_hcr.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition highMode := Stamp (established 8 2 0) 1 3.
Lemma long_window n :
 let ka:=level n in let irr:=branch n in
 1<=n -> initialTests n -> window ka (indexB irr 8 48) (waitB irr 8 48) 105.
Proof.
 intros ka irr N ((E & _) & _). fold ka in E.
 assert (K:5<=ka) by (unfold ka,level;lia).
 assert (P:(7847<=Z.of_nat (P0K ka))%Z).
 { pose proof (PZ ka ltac:(lia)).
   pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
   pose proof (Z.pow_le_mono_r 4 5 (Z.of_nat ka) ltac:(lia) ltac:(lia)) as L.
   change (1024<=4^Z.of_nat ka)%Z in L. lia. }
 unfold window,largeExp,lin3e224_margin.margin,smallIndex,lin3e83_law.pK in *.
 unfold indexB,waitB,indexAt,waitingAt,pairsAt,atIndex,atWait,lin3e368_origin.origin in *.
 fold irr in E. destruct irr;lia.
Qed.
Local Opaque lin3e255_run.path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned lin3e227_relay.balanceAt.
