From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e221_loop lin3e261_birth lin3e41_tow lin3e42_fast lin3e536_flow lin3e537_cross lin3e549_bounds lin3e565_seed lin3e584_plan lin3e612_all lin3e614_seed lin3e617_lift lin3e617_path lin3e617_restart lin3e91_chain.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e549_bounds.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e41_tow lin3e261_birth lin3e536_flow lin3e614_seed lin3e612_all lin3e584_plan lin3e91_chain lin3b2_rle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e614_lift.resumeAt lin3e578_head.rootCall lin3e525_bridge.freeAt lin3e555_age.ageBase lin3e223_place.upperP lin3e540_touch.atDate.
From L3 Require Import lin3e617_path lin3e617_restart lin3e617_lift lin3e565_seed lin3e537_cross lin3e42_fast.
Local Open Scope nat_scope.
Lemma third_clock ds : length ds=3 ->
 forall j,clockAt ds j=189+64*j /\ callDate (clockAt ds j)=767+256*j.
Proof.
 destruct ds as [|a [|b [|c [|d ds]]]];cbn [length];try discriminate.
 intros _ j. cbn [clockAt]. unfold thirdDate,callDate. lia.
Qed.
Definition active n bare q rho dst :=
 let k:=level n in let e:=altitude k 1 in
 exists ds C g u R,length ds=3 /\ due ds 1 /\
   RegA (dP C) /\ loneAdmission C (g 0) /\ seedRoom C u /\ ~narrowSeed (dP C) u /\
   snd (exitRear bare q e rho)=den R 0inf /\
   pending n (Fb1R (S n)) R ds (dP C) g 1 (merged (dP C) (g 0) u) dst.
Theorem merge_active n bare q rho dst :
 paidMerge n bare q rho dst -> active n bare q rho dst.
Proof.
 intros (s & R & (ds & C & g & u & L & E & D & Reg & Adm & Seed & W & T) & Root & Exit & F).
 exists ds,C,g,u,R.
 split;[exact L|]. split;[exact D|]. split;[exact Reg|]. split;[exact Adm|].
 split;[exact Seed|]. split;[exact W|]. split;[exact Exit|].
 exists s. rewrite E. exact (conj Root (conj T F)).
Qed.
