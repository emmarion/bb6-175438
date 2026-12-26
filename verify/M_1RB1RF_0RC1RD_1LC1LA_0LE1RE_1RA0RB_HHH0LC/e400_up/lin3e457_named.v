From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e36_res lin3e36_resK lin3e92_inv lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e220_choice lin3e137_cnt lin3e368_origin lin3e451_pairs.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition joinGap ka i t := N.of_nat (countM ka i (2+t)+3).
Theorem named_pairs n irr l k a t c nn i ms u r g Rt :
 let ka:=level n in
 fitsK ka nn -> 4<=a -> a+2*u<=nn+1 -> length ms=u ->
 firstIndex irr k=i0K ka+a -> cntA (S n) irr=2*k+2*u+r -> i=i0K ka+(a-2) ->
 expOK i (t+1) -> (forall Gx, (L6K ka<=Gx)%N -> trlOK ka i t Gx ms) ->
 (L6K ka<=g)%N -> TrL ka a t g [] Rt (restAt ka irr (cntA (S n) irr) k l) c ->
 exists dst,c -[tm]->* dst /\
 TrL ka (a+2*u) (trlN t ms) (trlG ka g ms) (trlO ka i t g [] ms) Rt (residual ka (a+2*u) r l) dst.
Proof.
 intros ka F B U Len X Y I E Ok Pay Start.
 assert (K:3<=ka) by (unfold ka,level;lia).
 unfold restAt in Start. fold ka in Start. rewrite X,Y in Start.
 replace (2*k+2*u+r-2*k) with (2*u+r) in Start by lia.
 rewrite (pair_suffix ka l u a r K),<-Len in Start. rewrite <-Len in U |- *.
 pose proof (trl_era ka nn K F ms a t g [] Rt (residual ka (a+2*length ms) r l) c B U) as P.
 cbv zeta in P. rewrite <-I in P.
 destruct (P E (Ok g Pay) Start) as (dst & Run & End).
 exists dst. exact (conj Run End).
Qed.
