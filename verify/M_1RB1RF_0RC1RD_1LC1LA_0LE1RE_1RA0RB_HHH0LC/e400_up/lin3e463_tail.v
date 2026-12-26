From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e221_full lin3e36_res lin3e36_resK lin3e92_inv lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e220_choice lin3e449_law lin3e223_place lin3e137_cnt lin3e450_trail lin3e368_origin lin3e451_pairs lin3e457_named lin3e460_action lin3e463_second lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem record_tail (Saved:list run -> Prop) n irr l A Q k i t c nn a ms u r :
 let ka:=level n in
 fitsK ka nn -> 4<=a<=nn -> i=i0K ka+(a-2) -> 1<=t ->
 valOKh ka i (2+t) -> wide_band ka i (2+t) ->
 a+2*u<=nn+1 -> length ms=u -> firstIndex irr k=i0K ka+a ->
 cntA (S n) irr=2*k+2*u+r -> expOK i (t+1) ->
 (forall Gx, (L6K ka<=Gx)%N -> trlOK ka i t Gx ms) ->
 recorded Saved n irr l A Q k i t c ->
 let g:=joinGap ka i t in
 let w:=chosen ka irr A Q in
 exists dst Rt R, Saved R /\ frozenM ka i t w (den R 0inf)=den Rt 0inf /\
 (p4 (upperP ka)<=Z.of_nat (residueM ka i (2+t) w))%Z /\
 c -[tm]->+ dst /\ TrL ka (a+2*u) (trlN t ms) (trlG ka g ms)
    (trlO ka i t g [] ms) Rt (residual ka (a+2*u) r l) dst.
Proof.
 intros ka F B I T V W U Len X Y Exp Ok (D & E & _ & R & Old & Pay & ->) g w.
 set (L:=restAt ka irr (cntA (S n) irr) k l).
 destruct (wide_truncated ka nn a i t w L R ltac:(unfold ka,level;lia) F B I T V E W D Pay)
   as (G & Bound & Rt & Eq & Path & End).
 destruct (named_pairs n irr l k a t _ nn i ms u r g Rt F (proj1 B) U Len X Y I Exp Ok G End)
   as (dst & Run & Last).
 exists dst,Rt,R. split;[exact Old|]. exact (conj Eq (conj Bound (conj (progress_evstep_trans _ _ _ _ Path Run) Last))).
Qed.
